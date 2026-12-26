-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Proofs.MetricGraph
public import StrongTitsCAT0.Proofs.Regular
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Tactic.Linarith

/-!
# From the visual hitting measure to the boundary laws

The walk enters only through its support `S`. Identifying that set with the support
of the visual hitting measure is part of the external input. The same measure
supplies all the almost-everywhere statements, including those on pairs.
-/

@[expose] public section
namespace StrongTitsCAT0

open MeasureTheory

namespace RawLaws

variable {H Y : Type*} [Group H] [MetricSpace Y] [MulAction H Y]
  {o : Y} {S : Set (GeodesicRay o)} (L : RawLaws H o S)

private lemma angle_comm (x y : GeodesicRay o) : titsAngle x y = titsAngle y x := by
  unfold titsAngle
  congr 2
  exact congrArg iSup (funext fun t => by rw [dist_comm])

/-- Pointwise limits preserve the ray equations. Properness bounds each evaluation
in a compact ball, and equicontinuity passes compactness to the cone topology. -/
private lemma compact_rays [ProperSpace Y] : IsCompact (Set.univ : Set (GeodesicRay o)) := by
  have hi : Topology.IsInducing (@GeodesicRay.toContinuousMap Y _ o) := ⟨rfl⟩
  rw [hi.isCompact_iff, Set.image_univ]
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · rw [← Set.range_comp]
    change IsCompact (Set.range (@GeodesicRay.toFun Y _ o))
    refine (isCompact_univ_pi (fun t : NNReal => isCompact_closedBall o (t : ℝ))).of_isClosed_subset
      ?_ ?_
    · have hrange : Set.range (@GeodesicRay.toFun Y _ o) =
          {f : NNReal → Y | f 0 = o} ∩ ⋂ s : NNReal, ⋂ t : NNReal,
            {f | dist (f s) (f t) = |(s : ℝ) - (t : ℝ)|} := by
        ext f
        simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x.map_zero', x.dist_eq⟩
        · exact fun h => ⟨⟨f, h.1, h.2⟩, rfl⟩
      rw [hrange]
      exact (isClosed_eq (continuous_apply 0) continuous_const).inter
        (isClosed_iInter fun s => isClosed_iInter fun t =>
          isClosed_eq ((continuous_apply s).dist (continuous_apply t)) continuous_const)
    · rintro _ ⟨x, rfl⟩ t _
      exact Metric.mem_closedBall.mpr (ray_dist_base x t).le
  · apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ 1
    rintro ⟨_, x, rfl⟩
    apply LipschitzWith.of_dist_le_mul
    intro s t
    change dist (x s) (x t) ≤ (↑(1 : NNReal) : ℝ) * dist s t
    rw [x.dist_eq, NNReal.coe_one, one_mul, NNReal.dist_eq]

private lemma ae_mem_S [ProperSpace Y] : ∀ᵐ z ∂L.ν, z ∈ S := by
  have : SecondCountableTopology (GeodesicRay o) :=
    TopologicalSpace.secondCountableTopology_induced _ _ (@GeodesicRay.toContinuousMap Y _ o)
  exact Filter.mem_of_superset Measure.support_mem_ae L.support.subset

private lemma ae_pair {P : GeodesicRay o → Prop} (h : ∀ᵐ x ∂L.ν, P x) :
    ∀ᵐ p ∂L.ν.prod L.ν, P p.1 ∧ P p.2 :=
  (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

/-- Every neighborhood of a support pair contains a positive-measure rectangle. -/
private lemma prod_support : S ×ˢ S ⊆ (L.ν.prod L.ν).support := by
  have := L.prob
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  obtain ⟨V, hV, W, hW, hsub⟩ := mem_nhds_prod_iff.mp hU
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.prod_prod, CanonicallyOrderedAdd.mul_pos]
  exact ⟨(Measure.mem_support_iff_forall x).mp (L.support.symm.subset hx) V hV,
    (Measure.mem_support_iff_forall y).mp (L.support.symm.subset hy) W hW⟩

private lemma dense_pairs [ProperSpace Y] {P : GeodesicRay o × GeodesicRay o → Prop}
    (h : ∀ᵐ p ∂L.ν.prod L.ν, P p) :
    S ×ˢ S ⊆ closure {p | p.1 ∈ S ∧ p.2 ∈ S ∧ P p} := by
  refine L.prod_support.trans (Measure.support_subset_of_isClosed isClosed_closure ?_)
  exact ((L.ae_pair L.ae_mem_S).and h).mono fun _ hp =>
    subset_closure ⟨hp.1.1, hp.1.2, hp.2⟩

private lemma ae_common (D : Set (GeodesicRay o)) (hD : D ⊆ L.M) (hc : D.Countable) :
    ∀ᵐ z ∂L.ν, ∀ x ∈ D, titsAngle x z = L.thetaM :=
  (ae_ball_iff hc).mpr fun x hx => L.ae_const x (hD hx)

private lemma thetaM_le : L.thetaM ≤ Real.pi := by
  have := L.prob
  obtain ⟨x, hx⟩ := L.M_nonempty
  obtain ⟨z, hz⟩ := (L.ae_const x hx).exists
  rw [← hz, titsAngle]
  exact (mul_le_mul_of_nonneg_left (Real.arcsin_le_pi_div_two _) zero_le_two).trans
    (by linarith)

/-- For the equatorial case of [STA26, Lemma 3.4(2)], the central interval is a
singleton. Choose one `q ∈ M` in advance and apply Lemma 3.4(1) in both coordinates. -/
private lemma ae_central (hfree : ¬ ContainsFreeSubgroup2 H) :
    ∀ᵐ p ∂L.ν.prod L.ν, ∀ r ∈ Set.Icc (Real.pi - L.thetaM) L.thetaM,
      ∃ q ∈ L.M, titsAngle p.1 q = r ∧ titsAngle q p.2 = Real.pi - r := by
  rcases L.thetaM_ge.eq_or_lt with he | hgt
  · obtain ⟨q, hq⟩ := L.M_nonempty
    refine (L.ae_pair (L.ae_const q hq)).mono ?_
    rintro p ⟨hp, hp'⟩ r ⟨hr₁, hr₂⟩
    refine ⟨q, hq, ?_, ?_⟩
    · rw [angle_comm, hp]
      linarith
    · linarith
  · exact L.ae_realized_M hfree hgt

private lemma dense_realized [ProperSpace Y] {K : Set (GeodesicRay o)} {I : Set ℝ}
    (h : ∀ᵐ p ∂L.ν.prod L.ν, ∀ r ∈ I,
      ∃ q ∈ K, titsAngle p.1 q = r ∧ titsAngle q p.2 = Real.pi - r) :
    ∀ r ∈ I, S ×ˢ S ⊆ closure {p : GeodesicRay o × GeodesicRay o |
      p.1 ∈ S ∧ p.2 ∈ S ∧ ∃ q ∈ K, titsAngle p.1 q ≤ r ∧ titsAngle q p.2 ≤ Real.pi - r} := by
  intro r hr
  apply L.dense_pairs
  refine h.mono fun p hp => ?_
  obtain ⟨q, hq, h₁, h₂⟩ := hp r hr
  exact ⟨q, hq, h₁.le, h₂.le⟩

variable [ProperSpace Y]

/-- Boundary data with the specified support and the original `M` and `thetaM`. -/
def toBoundaryLaws : BoundaryLaws (H := H) o where
  S := S
  M := L.M
  S_nonempty := L.M_nonempty.mono L.M_sub_S
  M_nonempty := L.M_nonempty
  M_sub_S := L.M_sub_S
  S_compact := by
    rw [← L.support]
    exact compact_rays.of_isClosed_subset Measure.isClosed_support (Set.subset_univ _)
  M_compact := L.M_compact
  S_inv := L.S_inv
  M_inv := L.M_inv
  thetaM := L.thetaM
  thetaM_ge := L.thetaM_ge
  thetaM_le := by exact L.thetaM_le
  dense_antipodal_in_S := by exact L.dense_pairs L.ae_antipodal
  exists_common_thetaM := by
    intro a b c ha hb hc
    have := L.prob
    obtain ⟨z, hz, h₁, h₂, h₃⟩ :=
      (L.ae_mem_S.and ((L.ae_const a ha).and ((L.ae_const b hb).and (L.ae_const c hc)))).exists
    exact ⟨z, hz, (angle_comm z a).trans h₁, (angle_comm z b).trans h₂,
      (angle_comm z c).trans h₃⟩
  dense_thetaM_in_S := by
    intro x hx
    refine L.support.symm.subset.trans (Measure.support_subset_of_isClosed isClosed_closure ?_)
    exact (L.ae_mem_S.and (L.ae_const x hx)).mono fun z hz =>
      subset_closure ⟨hz.1, (angle_comm z x).trans hz.2⟩
  dense_realized_angles := by
    intro hfree
    exact ⟨L.dense_realized (L.ae_central hfree), L.dense_realized (L.ae_realized_S hfree)⟩

/-- Every countable subset of this `M` admits a common angle witness in this `S`. -/
theorem exists_common_thetaM_countable (D : Set (GeodesicRay o)) (hD : D ⊆ L.toBoundaryLaws.M)
    (hc : D.Countable) :
    ∃ z ∈ L.toBoundaryLaws.S, ∀ x ∈ D, titsAngle x z = L.toBoundaryLaws.thetaM := by
  have := L.prob
  exact (L.ae_mem_S.and (L.ae_common D hD hc)).exists

/-- Package the boundary laws and the countable intersection conclusion together. -/
theorem exists_boundaryLaws :
    ∃ B : BoundaryLaws (H := H) o, B.S = S ∧ B.M = L.M ∧ B.thetaM = L.thetaM ∧
      ∀ D : Set (GeodesicRay o), D ⊆ B.M → D.Countable →
        ∃ z ∈ B.S, ∀ x ∈ D, titsAngle x z = B.thetaM :=
  ⟨L.toBoundaryLaws, rfl, rfl, rfl, L.exists_common_thetaM_countable⟩

/-- Lemma 2.1(2), almost-everywhere assertion. Angular antipodality is
part of the walk input. The upper bound in the component is proved. -/
theorem ae_component_distance {C : Type*} [MetricSpace C] [MulAction H C]
    (E : MetricGraphBoundaryInput (H := H) (C := C) o) (heq : E.S = S)
    (hno : ¬ ContainsFreeSubgroup2 H) :
    ∀ᵐ p ∂L.ν.prod L.ν, ∃ x y : C, E.embed x = p.1 ∧ E.embed y = p.2 ∧ dist x y = Real.pi := by
  have := L.prob
  have sub := lemma_2_1_sub_component E hno
  filter_upwards [L.ae_pair L.ae_mem_S, L.ae_antipodal] with p hpair hπ
  have h₁ : p.1 ∈ E.S := heq.symm.subset hpair.1
  have h₂ : p.2 ∈ E.S := heq.symm.subset hpair.2
  obtain ⟨x, hx⟩ := sub h₁
  obtain ⟨y, hy⟩ := sub h₂
  rw [← hx, ← hy] at hπ
  exact ⟨x, y, hx, hy, le_antisymm
    ((lemma_2_1 E hno).1 x y (hx.symm ▸ h₁) (hy.symm ▸ h₂))
    (hπ.symm.trans_le (E.angle_le_tits x y))⟩

end RawLaws

/-- On an antipodal pair, both inequalities of Lemma 2.1(1) are equalities. -/
theorem exact_angles {H Y C : Type*} [Group H] [MetricSpace Y] [ProperSpace Y]
    [MulAction H Y] [MetricSpace C] [MulAction H C] {o : Y} (hY : IsCAT0 Y)
    (E : MetricGraphBoundaryInput (H := H) (C := C) o) (hno : ¬ ContainsFreeSubgroup2 H)
    {x y : GeodesicRay o} (hx : x ∈ E.S) (hy : y ∈ E.S) (hπ : titsAngle x y = Real.pi) :
    (∀ r ∈ Set.Icc (Real.pi - E.thetaM) E.thetaM,
      ∃ q ∈ E.M, titsAngle x q = r ∧ titsAngle q y = Real.pi - r) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) Real.pi,
      ∃ q ∈ E.S, titsAngle x q = r ∧ titsAngle q y = Real.pi - r) := by
  have hr := lemma_2_1_realized E hno
  constructor
  · intro r h
    obtain ⟨q, hq, h₁, h₂⟩ := hr.1 x hx y hy r h
    have := CarrierPeriod.Angular.triangle hY x q y
    exact ⟨q, hq, by linarith, by linarith⟩
  · intro r h
    obtain ⟨q, hq, h₁, h₂⟩ := hr.2 x hx y hy r h
    have := CarrierPeriod.Angular.triangle hY x q y
    exact ⟨q, hq, by linarith, by linarith⟩

end StrongTitsCAT0
