-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Proofs.Busemann
public import StrongTitsCAT0.Proofs.Orbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Axis restriction to an invariant carrier -/

@[expose] public section
namespace StrongTitsCAT0
namespace CarrierPeriod

noncomputable def nearestProj {X : Type*} [MetricSpace X] [ProperSpace X]
    {C : Set X} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) (x : X) : X :=
  Classical.choose (exists_nearest_point_in_closed x C hC_closed hC_ne)

lemma nearestProj_mem {X : Type*} [MetricSpace X] [ProperSpace X]
    {C : Set X} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) (x : X) :
    nearestProj hC_closed hC_ne x ∈ C :=
  (Classical.choose_spec (exists_nearest_point_in_closed x C hC_closed hC_ne)).1

lemma nearestProj_le {X : Type*} [MetricSpace X] [ProperSpace X]
    {C : Set X} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) (x : X)
    {y : X} (hy : y ∈ C) :
    dist x (nearestProj hC_closed hC_ne x) ≤ dist x y :=
  (Classical.choose_spec (exists_nearest_point_in_closed x C hC_closed hC_ne)).2 y hy

lemma dist_nearestProj_eq_infDist {X : Type*} [MetricSpace X] [ProperSpace X]
    {C : Set X} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) (x : X) :
    dist x (nearestProj hC_closed hC_ne x) = Metric.infDist x C := by
  apply le_antisymm
  · exact (Metric.le_infDist hC_ne).mpr fun y hy => nearestProj_le hC_closed hC_ne x hy
  · exact Metric.infDist_le_dist_of_mem (nearestProj_mem hC_closed hC_ne x)

/-- Nearest-point projection onto a nonempty closed convex subset of a proper CAT(0) space is
`1`-Lipschitz (`[BH99, Prop. II.2.4(4)]`). -/
lemma nearestProj_lipschitz {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) {C : Set X} (hC_conv : IsClosedConvex C) (hC_ne : C.Nonempty)
    (x y : X) :
    dist (nearestProj hC_conv.1 hC_ne x) (nearestProj hC_conv.1 hC_ne y) ≤ dist x y := by
  set p := nearestProj hC_conv.1 hC_ne x
  set q := nearestProj hC_conv.1 hC_ne y
  have hp : p ∈ C := nearestProj_mem hC_conv.1 hC_ne x
  have hq : q ∈ C := nearestProj_mem hC_conv.1 hC_ne y
  have hp_min : ∀ z ∈ C, dist x p ≤ dist x z := fun z hz => nearestProj_le hC_conv.1 hC_ne x hz
  have hq_min : ∀ z ∈ C, dist y q ≤ dist y z := fun z hz => nearestProj_le hC_conv.1 hC_ne y hz
  have hobt1 : dist x p ^ 2 + dist p q ^ 2 ≤ dist x q ^ 2 :=
    nearest_proj_sq_add_le hcat hC_conv hp hp_min hq
  have hobt2 : dist y q ^ 2 + dist q p ^ 2 ≤ dist y p ^ 2 :=
    nearest_proj_sq_add_le hcat hC_conv hq hq_min hp
  rw [dist_comm q p] at hobt2
  obtain ⟨m, hm⟩ := exists_midpoint_cn hcat x q
  have hmp := hm p
  have hmy := hm y
  have htri : dist y p ≤ dist m p + dist m y := by
    have := dist_triangle y m p
    rw [dist_comm y m] at this
    linarith
  have hsq_tri : dist y p ^ 2 ≤ 2 * dist m p ^ 2 + 2 * dist m y ^ 2 := by
    have h1 : dist y p ^ 2 ≤ (dist m p + dist m y) ^ 2 := by
      nlinarith [dist_nonneg (x := y) (y := p), dist_nonneg (x := m) (y := p),
        dist_nonneg (x := m) (y := y)]
    nlinarith [sq_nonneg (dist m p - dist m y)]
  rw [dist_comm q p] at hmp
  rw [dist_comm q y] at hmy
  have hquad : dist x q ^ 2 + dist y p ^ 2 ≤
      dist x p ^ 2 + dist y q ^ 2 + dist p q ^ 2 + dist x y ^ 2 := by
    linarith
  have hsq_le : dist p q ^ 2 ≤ dist x y ^ 2 := by linarith
  nlinarith [dist_nonneg (x := p) (y := q), dist_nonneg (x := x) (y := y)]


end CarrierPeriod
open CarrierPeriod

variable {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [MulAction Γ X]

/-- The given subgroup acts on the carrier by restriction. -/
@[instance_reducible] def carrierAction (W : Set X) (H : Subgroup Γ)
    (inv : ∀ h : H, ∀ x ∈ W, h.val • x ∈ W) : MulAction H W where
  smul h x := ⟨h.val • x.val, inv h _ x.property⟩
  one_smul x := Subtype.ext (one_smul Γ x.val)
  mul_smul h k x := Subtype.ext (mul_smul h.val k.val x.val)

omit [MetricSpace X] [ProperSpace X] in
private theorem axis_powers {g : Γ} {c : ℝ → X} {τ : ℝ}
    (htr : ∀ t, g • c t = c (t + τ)) (n : ℕ) (s : ℝ) :
    (g ^ n) • c s = c (s + n * τ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, ih, htr, Nat.cast_succ]; congr 1; ring

omit [ProperSpace X] in
/-- The displacement on a translation axis is minimal, by iteration. -/
private theorem shift_le_displacement (ha : IsGeometricAction Γ X)
    {g : Γ} {c : ℝ → X} {τ : ℝ} (hc : IsGeodesicLine c) (hτ : 0 ≤ τ)
    (htr : ∀ t, g • c t = c (t + τ)) (y : X) : τ ≤ dist y (g • y) := by
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * dist y (c 0) / (τ - dist y (g • y)))
  have hsmall := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn
  have hupper (k : ℕ) : dist y ((g ^ k) • y) ≤ k * dist y (g • y) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_smul, Nat.cast_succ, add_mul, one_mul]
      apply (dist_triangle _ (g ^ k • y) _).trans
      rw [(ha.2.1 (g ^ k)).dist_eq]
      exact add_le_add_left ih _
  have hdist := dist_triangle (c 0) y ((g ^ n) • c 0)
  have hend := dist_triangle y ((g ^ n) • y) ((g ^ n) • c 0)
  rw [(ha.2.1 (g ^ n)).dist_eq] at hend
  rw [axis_powers htr, zero_add, hc, zero_sub, abs_neg,
    abs_of_nonneg (by positivity), dist_comm (c 0) y] at hdist
  rw [axis_powers htr, zero_add] at hend
  nlinarith [hupper n]

/-- The projection commutes with every isometry preserving the set. -/
private theorem projection_equivariant (ha : IsGeometricAction Γ X)
    {W : Set X} (hw : IsClosedConvex W) (hne : W.Nonempty)
    (H : Subgroup Γ) (inv : ∀ h : H, ∀ x ∈ W, h.val • x ∈ W)
    (g : H) (x : X) :
    g.val • nearestProj hw.1 hne x = nearestProj hw.1 hne (g.val • x) := by
  let P := nearestProj hw.1 hne
  have hp : g.val • P x ∈ W := inv g _ (nearestProj_mem _ _ _)
  have hq : P (g.val • x) ∈ W := nearestProj_mem _ _ _
  have hle := nearestProj_le hw.1 hne x (inv g⁻¹ _ hq)
  have hrev : dist (g.val • x) (g.val • P x) ≤ dist (g.val • x) (P (g.val • x)) := by
    rw [(ha.2.1 g.val).dist_eq, ← (ha.2.1 (g⁻¹ : H).val).dist_eq (g.val • x) (P (g.val • x))]
    simp only [Subgroup.coe_inv, inv_smul_smul]
    exact hle
  have hs := nearest_proj_sq_add_le ha.1 hw hq
    (fun _ hz => nearestProj_le hw.1 hne (g.val • x) hz) hp
  change g.val • P x = P (g.val • x)
  symm
  apply dist_eq_zero.mp
  nlinarith [dist_nonneg (x := P (g.val • x)) (y := g.val • P x),
    dist_nonneg (x := g.val • x) (y := g.val • P x)]

/-- Project an ambient translating line to the carrier. It stays parametrized
by unit speed, since its length over every whole number of periods cannot
decrease and the projection is nonexpansive. -/
theorem hyperbolic_on_carrier (ha : IsGeometricAction Γ X)
    {W : Set X} (hw : IsClosedConvex W) (hne : W.Nonempty)
    (H : Subgroup Γ) (inv : ∀ h : H, ∀ x ∈ W, h.val • x ∈ W)
    (g : H) (hyp : IsHyperbolicIsometry (fun x : X => g.val • x)) :
    IsHyperbolicIsometry (fun y : W => (carrierAction W H inv).smul g y) := by
  obtain ⟨_, c, τ, hc, hτ, htr⟩ := hyp
  let p := fun s => nearestProj hw.1 hne (c s)
  have hmove (h : H) (s : ℝ) := projection_equivariant ha hw hne H inv h (c s)
  have htrans (s : ℝ) : g.val • p s = p (s + τ) := by
    simpa only [p, htr] using hmove g s
  have hlip (s t : ℝ) : dist (p s) (p t) ≤ |s - t| :=
    (nearestProj_lipschitz ha.1 hw hne (c s) (c t)).trans_eq (hc s t)
  have eq (s t : ℝ) (hst : s ≤ t) : dist (p s) (p t) = |s - t| := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((t - s) / τ)
    have hn' := (div_lt_iff₀ hτ).mp hn
    have hlo := shift_le_displacement ha hc (show 0 ≤ (n : ℝ) * τ by positivity)
      (axis_powers htr n) (p s)
    rw [axis_powers htrans n] at hlo
    apply le_antisymm (hlip s t)
    have hu := hlip t (s + n * τ)
    rw [abs_of_nonpos (by linarith)] at hu
    rw [abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith [dist_triangle (p s) (p t) (p (s + n * τ))]
  refine ⟨?_, (fun t => ⟨p t, nearestProj_mem hw.1 hne _⟩), τ, ?_, hτ,
    fun s => Subtype.ext (htrans s)⟩
  · rw [isometry_iff_dist_eq]
    exact fun x y => (ha.2.1 g.val).dist_eq x.val y.val
  · intro s t
    change dist (p s) (p t) = _
    rcases le_total s t with h | h
    · exact eq s t h
    · rw [dist_comm, abs_sub_comm]
      exact eq t s h

/-- The same element witnessing large order in the ambient action gives
a translating axis in every nonempty invariant closed convex subspace. -/
theorem exists_axis_in_carrier (ha : IsGeometricAction Γ X)
    (bh : BridsonHaefligerGeometricBounds Γ X) (hd : WalkDuality Γ X)
    {W : Set X} (hw : IsClosedConvex W) (hne : W.Nonempty)
    (H : Subgroup Γ) (inv : ∀ h : H, ∀ x ∈ W, h.val • x ∈ W)
    (o : X) (μ : FinSuppProb H) (hfg : Group.FG H) (hna : ¬ IsAmenableGroup H)
    (hs : μ.IsSymmetric) (hg : μ.IsGenerating) (hp : HasPositiveDrift H X μ o) :
    ∃ g : H, IsHyperbolicIsometry (fun y : W => (carrierAction W H inv).smul g y) := by
  obtain ⟨K, _, hK⟩ := bh.1
  obtain ⟨g, hpow⟩ := long_powers_of_drift ha hd H o μ hfg hna hs hg hp K
  rcases bh.2 g.val with ⟨_, p, hfix⟩ | h
  · obtain ⟨m, hm, hmk, he⟩ := hK g.val (torsion_at_fixed_point ha g.val p hfix)
    exact (hpow m hm hmk (Subtype.ext (by simpa using he))).elim
  · exact ⟨g, hyperbolic_on_carrier ha hw hne H inv g h⟩

end StrongTitsCAT0
