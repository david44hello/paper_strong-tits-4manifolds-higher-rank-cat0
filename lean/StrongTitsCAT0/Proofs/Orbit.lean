-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Proofs.CAT0Basics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Long powers in the ambient group

Use the orbit estimate of [STA26, proof of Lemma 2.14] on the original geometric
action. The projected group need not act properly, even on an active factor.
-/

@[expose] public section
namespace StrongTitsCAT0

theorem long_powers_of_drift {Γ X : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]
    (ha : IsGeometricAction Γ X) (hd : WalkDuality Γ X)
    (H : Subgroup Γ) (o : X) (μ : FinSuppProb H)
    (hfg : Group.FG H) (hna : ¬ IsAmenableGroup H) (hs : μ.IsSymmetric) (hg : μ.IsGenerating)
    (hp : HasPositiveDrift H X μ o) (K : ℕ) :
    ∃ g : H, ∀ k : ℕ, 1 ≤ k → k ≤ K → g ^ k ≠ 1 := by
  let r : ℝ := 1 / (32 * (K : ℝ) + 4)
  have hr : 0 < r := by unfold r; positivity
  have hdpos : 0 < 32 * (K : ℝ) + 4 := by positivity
  have hrid : r * (32 * (K : ℝ) + 4) = 1 := by
    exact one_div_mul_cancel hdpos.ne'
  have hsmall : r ≤ 1 / 4 := by nlinarith [mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) K)]
  obtain ⟨g, hL, h2⟩ := hd H o μ hfg hna hs hg hp (r ^ 2) (by positivity)
  let L := dist o (g • o)
  change 0 < L at hL
  change (2 - r ^ 2) * L ≤ _ at h2
  have hδ : r ^ 2 * L ≤ L := mul_le_of_le_one_left hL.le (by nlinarith)
  have he : 16 * (K : ℝ) * L * Real.sqrt (L * (r ^ 2 * L)) +
      2 * L * (r ^ 2 * L) < L ^ 2 := by
    rw [show L * (r ^ 2 * L) = (r * L) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h : 16 * (K : ℝ) * r + 2 * r ^ 2 < 1 := by nlinarith
    convert mul_lt_mul_of_pos_right h (sq_pos_of_pos hL) using 1 <;> ring
  exact ⟨g, pow_ne_one_of_near_geodesic ha.1 (fun g : H => ha.2.1 g.1)
    (K := K) (u := g) (p := o) hL (by positivity) hδ rfl (by linarith) he⟩

/-- Proper discontinuity makes point stabilizers torsion. -/
theorem torsion_at_fixed_point {Γ X : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]
    (hact : IsGeometricAction Γ X) (g : Γ) (p : X) (hfix_p : g • p = p) :
    ∃ m : ℕ, 0 < m ∧ g ^ m = 1 := by
  have hfix_pow : ∀ n : ℕ, (g ^ n) • p = p := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn => rw [pow_succ', mul_smul, ihn, hfix_p]
  have hfin := hact.2.2.1 {p} isCompact_singleton
  have hrange_sub : Set.range (fun n : ℕ => g ^ n) ⊆
      {g : Γ | ((fun z : X => g • z) '' {p} ∩ {p}).Nonempty} := by
    rintro _ ⟨n, rfl⟩
    exact ⟨p, ⟨p, Set.mem_singleton p, hfix_pow n⟩, Set.mem_singleton p⟩
  have hfin_range : (Set.range (fun n : ℕ => g ^ n)).Finite := hfin.subset hrange_sub
  have hnot_inj : ¬ Function.Injective (fun n : ℕ => g ^ n) := fun hinj =>
    Set.infinite_univ (by simpa [Set.preimage_range] using hfin_range.preimage hinj.injOn)
  simp only [Function.Injective, not_forall] at hnot_inj
  rcases hnot_inj with ⟨a, b, hab_eq, hab_ne⟩
  have hex_pos : ∃ m : ℕ, 0 < m ∧ g ^ m = 1 := by
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
      have h1 : g ^ a * g ^ (b - a) = g ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, hab_eq]
      exact mul_left_cancel h1
    · refine ⟨a - b, Nat.sub_pos_of_lt hgt, ?_⟩
      have h1 : g ^ b * g ^ (a - b) = g ^ b * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one, hab_eq]
      exact mul_left_cancel h1
  exact hex_pos

end StrongTitsCAT0
