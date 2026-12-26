-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Proofs.Transverse
public import StrongTitsCAT0.Proofs.MetricGraph
public import StrongTitsCAT0.Proofs.RankTwo
public import StrongTitsCAT0.Proofs.CarrierLimits
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Basic

/-!
# The annulus argument of Lemma 5.1(2)

Use a topological product on the parameter space. Its ordinary product
metric need not be the metric inherited from the cone.
-/

@[expose] public section
namespace StrongTitsCAT0
open Filter Topology
namespace Transverse

variable {X : Type*} [MetricSpace X] {W : Set X} [ProperSpace W]
local notation "I" => Set.Icc (0 : ℝ) 1

omit [ProperSpace W] in
/-- A compact angular family of distinct rays sweeps out a topological
product in the asymptotic cone between radii one and two. -/
theorem annulus {o : W} (hW : IsCAT0 W) (geo : RankTwo.BoundaryGeometry W)
    {ω : Ultrafilter ℕ} (hω : (ω : Filter ℕ) ≤ atTop)
    {r : ℕ → ℝ} {Z : Type*} [MetricSpace Z] {cls : (ℕ → W) → Z}
    (hc : IsAsymptoticCone W ω r (fun _ => o) Z cls)
    {K : Type*} [MetricSpace K] [CompactSpace K] (γ : K → GeodesicRay o)
    (hinj : Function.Injective γ)
    (hγ : ∀ x : K, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y, dist x y < δ → titsAngle (γ x) (γ y) < ε) :
    ∃ A : Set Z, IsCompact A ∧ Nonempty ((I × K) ≃ₜ A) := by
  obtain ⟨F, hrad, hzero, hang⟩ := ray_map hW o hω hc
  let R (s : I) := 1 + s.val
  have hR (s : I) : 0 < R s := add_pos_of_pos_of_nonneg zero_lt_one s.property.1
  let f := fun p : I × K => F (R p.1) (γ p.2)
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun q => tendsto_iff_dist_tendsto_zero.mpr ?_
    have ht : Tendsto (fun p : I × K => titsAngle (γ q.2) (γ p.2)) (𝓝 q) (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      obtain ⟨δ, hδ, hu⟩ := hγ q.2 ε hε
      filter_upwards [Metric.ball_mem_nhds q hδ] with p hp
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (titsAngle_nonneg _ _)]
      exact hu _ (by rw [dist_comm]; exact lt_of_le_of_lt (le_max_right _ _) hp)
    have hr : Continuous (fun p : I × K => R p.1) := by unfold R; fun_prop
    have hl := ((hr.tendsto q).sub_const (R q.1)).abs.add
      (((Real.continuous_sin.tendsto _).comp (ht.div_const 2)).const_mul (2 * R q.1))
    simp only [sub_self, abs_zero, zero_div, Real.sin_zero, mul_zero, add_zero] at hl
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hl
    rw [dist_comm]
    apply (dist_triangle (f q) (F (R q.1) (γ p.2)) (f p)).trans
    unfold f
    rw [hang _ (hR _), hrad _ _ (hR _).le (hR _).le, abs_sub_comm, add_comm]
    exact le_rfl
  have radius (p : I × K) : dist (f p) (cls (fun _ => o)) = R p.1 := by
    unfold f
    rw [← hzero (γ p.2), hrad _ _ (hR _).le le_rfl, sub_zero, abs_of_pos (hR _)]
  have hfi : Function.Injective f := by
    intro p q hpq
    have hr : R p.1 = R q.1 := by rw [← radius p, ← radius q, hpq]
    refine Prod.ext (Subtype.ext (add_left_cancel hr)) (hinj ?_)
    by_contra hne
    obtain ⟨hp, hπ, _⟩ := geo.angular o (γ p.2) (γ q.2)
    have hs := Real.sin_pos_of_pos_of_lt_pi (half_pos (hp hne))
      ((half_lt_self (hp hne)).trans_le hπ)
    have hd := dist_eq_zero.mpr hpq
    unfold f at hd
    rw [hr, hang _ (hR _)] at hd
    exact (mul_pos (mul_pos zero_lt_two (hR q.1)) hs).ne' hd
  exact ⟨Set.range f, isCompact_range hcont, ⟨(hcont.isClosedEmbedding hfi).isEmbedding.toHomeomorph⟩⟩

/-- Compact-subset dimension ≤ 2 in a single fixed-basepoint cone suffices
for the angular dimension bound. -/
theorem carrier_boundary_dimension {Γ : Type*} [Group Γ] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] {ha : IsGeometricAction Γ X} (hIn : CarrierExternalInputs Γ X ha W)
    (hW : IsCAT0 W) (geo : RankTwo.BoundaryGeometry W)
    (hd : HasAsymptoticConeCompactDimLE W 2) (o : W) : RankTwo.DimOneLE o := by
  intro K _ _ γ hi hγ
  by_cases hk : Nonempty K
  · let r := fun n : ℕ => (n : ℝ) + 1
    have hr : ∀ n, 0 < r n := fun n => by unfold r; positivity
    have ht : Tendsto r atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    obtain ⟨Z, m, cls, hc⟩ := exists_cone W o (hyperfilter ℕ) hr ht
    obtain ⟨A, hA, ⟨e⟩⟩ := annulus hW geo Nat.hyperfilter_le_atTop hc γ hi hγ
    have hdim := hd (hyperfilter ℕ) (fun _ hs => hs.notMem_hyperfilter) r (fun _ => o) Z cls hc A hA
    exact hIn.hurewicz_prod 1 2 K (by decide) (hasCoveringDimLE_of_homeomorph
      (e.symm.trans (cube_one_homeomorph.symm.prodCongr (Homeomorph.refl K))) hdim)
  · intro m U _ _
    exact ⟨0, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      fun x => (hk ⟨x⟩).elim, fun j => Fin.elim0 j, fun x => (hk ⟨x⟩).elim⟩

end Transverse
end StrongTitsCAT0
