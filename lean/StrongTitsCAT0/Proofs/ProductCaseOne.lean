-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Defs
public import StrongTitsCAT0.Proofs.FactorBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Case 1 of the product induction (Theorem 3.1)

The only geometric dimension estimate needed here detects a nondegenerate short
Tits arc in the transverse space of a Euclidean product. Its zero-dimensional
Euclidean specialization also handles flat rank one. The dynamics inputs concern
individual proper CAT(0) spaces and allow nondiscrete, nonfaithful actions.
-/

@[expose] public section

namespace StrongTitsCAT0

universe u

namespace ProductCaseOne

section Walk

variable {H Y Z : Type*} [Group H] [MetricSpace Y] [MetricSpace Z]
  [MulAction H Y] [MulAction H Z]

/-- An equivariant isometric embedding preserves each path displacement, hence
the finite sum for every walk length, with exactly the same path weights. -/
lemma walkExpectedDist_map (μ : FinSuppProb H) (f : Z → Y) (hf : Isometry f)
    (heq : ∀ g : H, ∀ z, f (g • z) = g • f z) (o : Z) (n : ℕ) :
    walkExpectedDist μ (f o) n = walkExpectedDist μ o n := by
  unfold walkExpectedDist
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← heq, hf.dist_eq]

/-- In particular, positive drift pulls back to an invariant isometric subspace. -/
lemma hasPositiveDrift_map_iff (μ : FinSuppProb H) (f : Z → Y) (hf : Isometry f)
    (heq : ∀ g : H, ∀ z, f (g • z) = g • f z) (o : Z) :
    HasPositiveDrift H Y μ (f o) ↔ HasPositiveDrift H Z μ o := by
  unfold HasPositiveDrift
  simp only [walkExpectedDist_map μ f hf heq]

/-- A change of basepoint costs at most twice the basepoint distance at each time. -/
lemma walkExpectedDist_le_add (μ : FinSuppProb H) (hiso : ∀ g : H, Isometry (fun y : Y => g • y))
    (x y : Y) (n : ℕ) :
    walkExpectedDist μ x n ≤ walkExpectedDist μ y n + 2 * dist x y := by
  have hsum : ∑ a : μ.supp, μ.weight a.1 = 1 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach μ.supp μ.weight]
    exact μ.sum_eq_one
  have hmass : ∑ v : Fin n → μ.supp, pathWeight μ v = 1 := by
    unfold pathWeight
    rw [← Fintype.prod_sum (fun (_ : Fin n) (a : μ.supp) => μ.weight a.1)]
    simp only [hsum, Finset.prod_const_one]
  have hdist (g : H) : dist x (g • x) ≤ dist y (g • y) + 2 * dist x y := by
    have h : dist (g • y) (g • x) = dist x y := ((hiso g).dist_eq y x).trans (dist_comm y x)
    linarith [dist_triangle4 x y (g • y) (g • x)]
  unfold walkExpectedDist
  calc
    _ ≤ ∑ v : Fin n → μ.supp, pathWeight μ v *
        (dist y (walkProd (fun j => (v j).1) • y) + 2 * dist x y) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hdist _)
        (Finset.prod_nonneg fun j _ => μ.nonneg (v j).1)
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmass, one_mul]

/-- Move the drift hypothesis to the basepoint used by a building atlas. -/
lemma hasPositiveDrift_change_basepoint {μ : FinSuppProb H}
    (hiso : ∀ g : H, Isometry (fun y : Y => g • y)) {x : Y} (y : Y)
    (hpos : HasPositiveDrift H Y μ x) : HasPositiveDrift H Y μ y := by
  obtain ⟨ℓ, hℓ, hlim⟩ := hpos
  refine ⟨ℓ, hℓ, ?_⟩
  have hsmall := tendsto_const_div_atTop_nhds_zero_nat (2 * dist x y)
  have hlo := hlim.sub hsmall
  have hhi := hlim.add hsmall
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
  · intro n
    dsimp only
    rw [← sub_div]
    exact div_le_div_of_nonneg_right
      (sub_le_iff_le_add.mpr (walkExpectedDist_le_add μ hiso x y n)) (Nat.cast_nonneg n)
  · intro n
    dsimp only
    rw [← add_div, dist_comm x y]
    exact div_le_div_of_nonneg_right (walkExpectedDist_le_add μ hiso y x n) (Nat.cast_nonneg n)

end Walk

/-- Geodesic existence and triangle comparison descend to a closed convex subtype. -/
lemma isCAT0_subtype {Y : Type*} [MetricSpace Y] (hY : IsCAT0 Y) {W : Set Y}
    (hW : IsClosedConvex W) : IsCAT0 W := by
  constructor
  · intro x y
    obtain ⟨γ, hγ⟩ := hY.1 x y
    let σ (t : ℝ) : W :=
      if ht : t ∈ Set.Icc (0 : ℝ) 1 then ⟨γ t, hW.2 x x.2 y y.2 γ hγ t ht⟩ else x
    have hσ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (σ t).1 = γ t := by
      simp only [σ, dite_eq_left ht]
    refine ⟨σ, Subtype.ext ((hσ 0 (Set.left_mem_Icc.mpr zero_le_one)).trans hγ.1),
      Subtype.ext ((hσ 1 (Set.right_mem_Icc.mpr zero_le_one)).trans hγ.2.1), ?_⟩
    intro s hs t ht
    change dist (σ s).1 (σ t).1 = |s - t| * dist x.1 y.1
    rw [hσ s hs, hσ t ht, hγ.2.2 s hs t ht]
  · have liftSeg {x y : W} {γ : ℝ → W} (h : IsGeodesicSegment x y γ) :
        IsGeodesicSegment x.1 y.1 (fun t => (γ t).1) :=
      ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2.1, h.2.2⟩
    intro x y z γ η hγ hη
    exact hY.2 x y z _ _ (liftSeg hγ) (liftSeg hη)

/-- Distinct directions based at o are antipodal. -/
def PiDiscrete {Z : Type*} [MetricSpace Z] (o : Z) : Prop :=
  ∀ ξ η : GeodesicRay o, ξ ≠ η → titsAngle ξ η = Real.pi

/-- Distinct rays differ at some positive time. The corresponding chord
gives a strictly positive lower bound for the supremum defining the angle. -/
lemma angle_pos_of_ne {Z : Type*} [MetricSpace Z] {o : Z} {ξ η : GeodesicRay o}
    (hne : ξ ≠ η) : 0 < titsAngle ξ η := by
  obtain ⟨t, ht⟩ : ∃ t : NNReal, ξ t ≠ η t := by
    by_contra! h
    exact hne (GeodesicRay.ext (funext h))
  have ht0 : (0 : ℝ) < t := by
    refine lt_of_le_of_ne t.2 fun he => ?_
    have hz : t = 0 := Subtype.ext he.symm
    exact ht (hz ▸ ξ.map_zero'.trans η.map_zero'.symm : ξ t = η t)
  let ratio (s : Set.Ioi (0 : ℝ)) :=
    dist (ξ ⟨s.1, s.2.le⟩) (η ⟨s.1, s.2.le⟩) / (2 * s.1)
  have hb : BddAbove (Set.range ratio) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    have hbase (ρ : GeodesicRay o) : dist (ρ ⟨s.1, s.2.le⟩) o = s.1 := by
      have h := ρ.dist_eq ⟨s.1, s.2.le⟩ 0
      rw [ρ.map_zero', NNReal.coe_zero, sub_zero] at h
      exact h.trans (abs_of_pos s.2)
    apply (div_le_one (mul_pos zero_lt_two s.2)).mpr
    refine (dist_triangle_right _ _ o).trans ?_
    rw [hbase, hbase, two_mul]
  apply mul_pos zero_lt_two
  apply Real.arcsin_pos.mpr
  exact lt_of_lt_of_le (div_pos (dist_pos.mpr ht) (mul_pos zero_lt_two ht0))
    (le_ciSup hb ⟨t, ht0⟩)

end ProductCaseOne

namespace ProductCaseOneInputs

open ProductCaseOne

/-- At the dimension bound there is no room for even a short transverse arc. -/
lemma piDiscrete_of_join
    {Y Z : Type} [MetricSpace Y] [ProperSpace Y] [MetricSpace Z] [ProperSpace Z]
    {d r : ℕ} (hY : IsCAT0 Y)
    (hc : ∃ K : Set Y, IsCompact K ∧ ∀ y : Y, ∃ φ : Y ≃ᵢ Y, ∃ x ∈ K, φ x = y)
    (hrank : HasFlatRankLE Y (d + 1)) (hZ : IsCAT0 Z)
    (hunb : ¬ Bornology.IsBounded (Set.univ : Set Z))
    (P : EuclideanSpace ℝ (Fin r) → Z → Y)
    (hP : ∀ u v x y, dist (P u x) (P v y) ^ 2 = dist u v ^ 2 + dist x y ^ 2)
    (heq : r = d) (o : Z) : PiDiscrete o := by
  intro ξ η hne
  have hle : titsAngle ξ η ≤ Real.pi := by
    unfold titsAngle
    exact (mul_le_mul_of_nonneg_left (Real.arcsin_le_pi_div_two _) zero_le_two).trans
      (by linarith)
  refine hle.eq_or_lt.resolve_right fun hlt => ?_
  have hb := FactorBounds.kleiner_join_arc hY hc hrank hZ hunb P hP ξ η ⟨angle_pos_of_ne hne, hlt⟩
  exact Nat.not_succ_le_self d (heq ▸ hb)

/-- The rank-one consequence of [Kle99, Thm. C], using the trivial Euclidean factor. -/
lemma piDiscrete_of_rank_one
    {Y : Type} [MetricSpace Y] [ProperSpace Y] (hY : IsCAT0 Y)
    (hc : ∃ K : Set Y, IsCompact K ∧ ∀ y : Y, ∃ φ : Y ≃ᵢ Y, ∃ x ∈ K, φ x = y)
    (hrank : HasFlatRankLE Y 1) (hunb : ¬ Bornology.IsBounded (Set.univ : Set Y))
    (o : Y) : PiDiscrete o := by
  refine piDiscrete_of_join (d := 0) (r := 0) hY hc hrank hY hunb
    (fun _ x => x) ?_ rfl o
  intro a b x y
  simp [Subsingleton.elim a b]

/-- With positive drift and no free subgroup, [STA26] realizes π/2, which
cannot occur between equal rays or between distinct antipodal directions. -/
lemma free_of_piDiscrete (hIn : ProductCaseOneInputs.{u}) {H : Type u} [Group H]
    {Y : Type} [MetricSpace Y] [ProperSpace Y] [MulAction H Y] {μ : FinSuppProb H}
    {o : Y} (hfg : Group.FG H) (hna : ¬ IsAmenableGroup H) (hY : IsCAT0 Y)
    (hiso : ∀ h : H, Isometry (fun y : Y => h • y)) (hsym : μ.IsSymmetric)
    (hgen : μ.IsGenerating) (hpos : HasPositiveDrift H Y μ o) (hd : PiDiscrete o) :
    ContainsFreeSubgroup2 H := by
  by_contra hno
  obtain ⟨ξ, η, hθ⟩ := hIn.sta26_full_angle_range μ o hfg hna hY hiso hsym hgen hpos hno
    (Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  by_cases he : ξ = η
  · subst η
    have hz : titsAngle ξ ξ = 0 := by simp [titsAngle]
    linarith [Real.pi_pos]
  · linarith [hd ξ η he, Real.pi_pos]

/-- Case 1 in the factor-state formulation. In the last branch we restrict
the walk to W itself without assuming cocompactness on W. -/
theorem sta26_case1 (hIn : ProductCaseOneInputs.{u})
    {Γ : Type u} {X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] {S : ProductSplittingData Γ X}
    (hact : IsGeometricAction Γ X) (st : FactorSubspaceState S) (μ : FinSuppProb st.H) (i : Fin S.k) :
    let _ := S.instMetric i
    let _ : MulAction st.H (S.X_i i) :=
      { smul := fun h x => (S.act_i i).smul h.1 x
        one_smul := fun x => (S.act_i i).one_smul x
        mul_smul := fun a b x => (S.act_i i).mul_smul a.1 b.1 x }
    μ.IsSymmetric → μ.IsGenerating →
    st.unb i = true → HasPositiveDrift st.H (S.X_i i) μ (st.w₀ i) →
    (HasFlatRankLE (S.X_i i) 1 ∨
     IsThickSphericalBuilding (GeodesicRay (S.o_i i)) titsAngle ∨
     st.r i = S.d_i i) →
    ContainsFreeSubgroup2 st.H := by
  intro metric act hsym hgen hunb hpos htype
  let instProper := S.instProper i
  have hiso (g : st.H) : Isometry (fun x : S.X_i i => g • x) := S.act_i_isom i g.1
  rcases htype with hrank | hbuilding | heq
  · exact hIn.free_of_piDiscrete st.hfg st.hnonam (S.cat0_i i) hiso hsym hgen hpos
      (piDiscrete_of_rank_one (S.cat0_i i) (S.factor_cocompact hact i) hrank
        (S.unbounded_i i) (st.w₀ i))
  · exact hIn.mcf26_building μ (S.o_i i) st.hfg st.hnonam (S.cat0_i i) hiso hsym hgen
      (hasPositiveDrift_change_basepoint hiso (S.o_i i) hpos) hbuilding
  · have hW := st.W_closedConvex i
    let properW : ProperSpace (st.W i) := ProperSpace.of_isClosed hW.1
    have hcat := isCAT0_subtype (S.cat0_i i) hW
    have hu : ¬ Bornology.IsBounded (st.W i) := by simpa [hunb] using st.unb_spec i
    have huW : ¬ Bornology.IsBounded (Set.univ : Set (st.W i)) := by
      intro hb
      apply hu
      simpa using (isometry_subtype_coe (s := st.W i)).lipschitzWith.isBounded_image hb
    let o : st.W i := ⟨st.w₀ i, st.w₀_mem i⟩
    -- (I1) gives the product metric needed to suspend any short arc in ∂W.
    have hd : PiDiscrete o := piDiscrete_of_join (S.cat0_i i) (S.factor_cocompact hact i)
      (S.d_i_spec i) hcat huW (st.P_embed i) (st.P_dist_sq i) heq o
    let actW : MulAction st.H (st.W i) :=
      { smul := fun g w => ⟨g • w.1, st.W_inv i g w.1 w.2⟩
        one_smul := fun w => Subtype.ext (one_smul st.H w.1)
        mul_smul := fun a b w => Subtype.ext (mul_smul a b w.1) }
    have hisoW (g : st.H) : Isometry (fun w : st.W i => g • w) :=
      isometry_iff_dist_eq.mpr fun x y => (hiso g).dist_eq x.1 y.1
    have hposW : HasPositiveDrift st.H (st.W i) μ o :=
      (hasPositiveDrift_map_iff μ (Subtype.val : st.W i → S.X_i i)
        isometry_subtype_coe (fun _ _ => rfl) o).mp hpos
    exact hIn.free_of_piDiscrete st.hfg st.hnonam hcat hisoW hsym hgen hposW hd

end ProductCaseOneInputs

end StrongTitsCAT0
