-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Defs
public import StrongTitsCAT0.Proofs.Amenability
public import StrongTitsCAT0.Proofs.CAT0Basics

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity & Consistency Witnesses for `StrongTitsCAT0.Defs`

Demonstrates that the core geometric structures and hypotheses in `StrongTitsCAT0/Defs.lean`
are jointly satisfiable on concrete mathematical objects (no contradictory or vacuous
assumptions):
- `isCAT0_real` & `hasFlatRankLE_real`: `ℝ` is CAT(0) of flat rank `≤ 1`.
- `isGeometricAction_Z_real`, `adamsBallmannCaprace_Z_real`,
  `bridsonHaefligerGeometricBounds_Z_real`, `flatTorusTheoremExists_Z_real`:
  `ℤ ↷ ℝ` by translations is a geometric CAT(0) action satisfying `AdamsBallmannCaprace`,
  `BridsonHaefligerGeometricBounds`, and `FlatTorusTheoremExists`.
- `productSplittingData_Z_real`: concrete `ProductSplittingData (Multiplicative ℤ) ℝ`.
- `isSimplicialTreeAction_Z_line`: `ℤ` acting by translations on the bi-infinite line graph
  `(ℤ, lineGraph)` satisfies `IsSimplicialTreeAction`.
- `completeCAT1MetricGraph_Icc`: the closed interval `[0, π/4] ⊂ ℝ` satisfies
  `CompleteCAT1MetricGraph`.
- `isThickSphericalBuilding_fin3`: the 3-point discrete space `(Fin 3, d_π)` satisfies the
  full Kleiner–Leeb `IsThickSphericalBuilding` atlas axiom (`d = 1`, `W = O(1) = {±1}`).
- `isClosedConvex_singleton_zero`, `hasAsymptoticConeCompactDimLE_singleton`,
  `localHausdorffTendsto_const`: concrete carrier / asymptotic cone witnesses on `{0} ⊂ ℝ`.
-/

@[expose] public section

namespace StrongTitsCAT0.NonVacuity

/-! ### 1. `ℝ` is CAT(0) of flat rank `≤ 1` -/

theorem isCAT0_real : IsCAT0 ℝ := by
  refine ⟨fun x y => ⟨fun t => (1 - t) * x + t * y, ?_⟩, ?_⟩
  · refine ⟨by ring, by ring, fun s _ t _ => ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have h : ((1 - s) * x + s * y) - ((1 - t) * x + t * y) = (s - t) * (y - x) := by ring
    rw [h, abs_mul, abs_sub_comm y x]
  · intro x y z γ η hγ hη t ht u hu
    have hγt : γ t = (1 - t) * x + t * y := by
      have h1 : |γ t - x| = t * |x - y| := by
        have := hγ.2.2 t ht 0 ⟨le_rfl, zero_le_one⟩
        rw [hγ.1, sub_zero, abs_of_nonneg ht.1, Real.dist_eq, Real.dist_eq] at this
        exact this
      have h2 : |γ t - y| = (1 - t) * |x - y| := by
        have := hγ.2.2 t ht 1 ⟨zero_le_one, le_rfl⟩
        rw [hγ.2.1, Real.dist_eq, Real.dist_eq] at this
        have habs : |t - 1| = 1 - t := by rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
        rw [habs] at this
        exact this
      by_cases hxy : x ≤ y
      · have hxy' : |x - y| = y - x := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        rw [hxy'] at h1 h2
        rcases abs_cases (γ t - x) with ⟨h1a, _⟩ | ⟨h1a, _⟩ <;>
        rcases abs_cases (γ t - y) with ⟨h2a, _⟩ | ⟨h2a, _⟩ <;> nlinarith [ht.1, ht.2]
      · have hxy' : |x - y| = x - y := abs_of_nonneg (by linarith)
        rw [hxy'] at h1 h2
        rcases abs_cases (γ t - x) with ⟨h1a, _⟩ | ⟨h1a, _⟩ <;>
        rcases abs_cases (γ t - y) with ⟨h2a, _⟩ | ⟨h2a, _⟩ <;> nlinarith [ht.1, ht.2]
    have hηu : η u = (1 - u) * x + u * z := by
      have h1 : |η u - x| = u * |x - z| := by
        have := hη.2.2 u hu 0 ⟨le_rfl, zero_le_one⟩
        rw [hη.1, sub_zero, abs_of_nonneg hu.1, Real.dist_eq, Real.dist_eq] at this
        exact this
      have h2 : |η u - z| = (1 - u) * |x - z| := by
        have := hη.2.2 u hu 1 ⟨zero_le_one, le_rfl⟩
        rw [hη.2.1, Real.dist_eq, Real.dist_eq] at this
        have habs : |u - 1| = 1 - u := by rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.2])]
        rw [habs] at this
        exact this
      by_cases hxz : x ≤ z
      · have hxz' : |x - z| = z - x := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        rw [hxz'] at h1 h2
        rcases abs_cases (η u - x) with ⟨h1a, _⟩ | ⟨h1a, _⟩ <;>
        rcases abs_cases (η u - z) with ⟨h2a, _⟩ | ⟨h2a, _⟩ <;> nlinarith [hu.1, hu.2]
      · have hxz' : |x - z| = x - z := abs_of_nonneg (by linarith)
        rw [hxz'] at h1 h2
        rcases abs_cases (η u - x) with ⟨h1a, _⟩ | ⟨h1a, _⟩ <;>
        rcases abs_cases (η u - z) with ⟨h2a, _⟩ | ⟨h2a, _⟩ <;> nlinarith [hu.1, hu.2]
    rw [hγt, hηu, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs, sq_abs, sq_abs]
    linarith [show (((1 - t) * x + t * y) - ((1 - u) * x + u * z)) ^ 2 =
      (t ^ 2 - t * u) * (x - y) ^ 2 + (u ^ 2 - t * u) * (x - z) ^ 2 + t * u * (y - z) ^ 2 by ring]

private noncomputable def eVec {d : ℕ} (k : Fin d) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (Pi.single k 1)

private theorem eVec_apply {d : ℕ} (k i : Fin d) :
    eVec k i = if i = k then 1 else 0 := by
  simp [eVec]

private theorem norm_eVec {d : ℕ} (k : Fin d) : ‖eVec k‖ = 1 := by
  have hsq : ‖eVec k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin d, ‖eVec k i‖ ^ 2 = if i = k then 1 else 0 := fun i => by
      rw [eVec_apply]; split_ifs <;> simp
    simp_rw [hterm]
    simp
  nlinarith [norm_nonneg (eVec k)]

theorem hasFlatRankLE_real : HasFlatRankLE ℝ 1 := by
  intro d f hf
  by_contra hgt
  push Not at hgt
  have h0 : 0 < d := by omega
  have h1 : 1 < d := by omega
  let k₀ : Fin d := ⟨0, h0⟩
  let k₁ : Fin d := ⟨1, h1⟩
  have hne : k₀ ≠ k₁ := by simp [k₀, k₁]
  have hd0 : dist (f (eVec k₀)) (f 0) = 1 := by
    rw [hf.dist_eq, dist_zero_right, norm_eVec]
  have hd1 : dist (f (eVec k₁)) (f 0) = 1 := by
    rw [hf.dist_eq, dist_zero_right, norm_eVec]
  have hd01 : dist (f (eVec k₀)) (f (eVec k₁)) ^ 2 = 2 := by
    rw [hf.dist_eq, dist_eq_norm, EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin d, ‖(eVec k₀ - eVec k₁) i‖ ^ 2 =
        (if i = k₀ then (1 : ℝ) else 0) + (if i = k₁ then (1 : ℝ) else 0) := by
      intro i
      rw [PiLp.sub_apply, eVec_apply, eVec_apply]
      by_cases hi0 : i = k₀
      · subst hi0; simp [hne]
      · by_cases hi1 : i = k₁
        · subst hi1; simp [hne.symm]
        · simp [hi0, hi1]
    simp_rw [hterm, Finset.sum_add_distrib]
    norm_num
  rw [Real.dist_eq] at hd0 hd1 hd01
  have ha : (f (eVec k₀) - f 0) ^ 2 = 1 := by rw [← sq_abs, hd0]; norm_num
  have hb : (f (eVec k₁) - f 0) ^ 2 = 1 := by rw [← sq_abs, hd1]; norm_num
  have hab : (f (eVec k₀) - f (eVec k₁)) ^ 2 = 2 := by rw [← sq_abs]; exact hd01
  rcases sq_eq_one_iff.mp ha with ha1 | ha1 <;>
  rcases sq_eq_one_iff.mp hb with hb1 | hb1 <;> nlinarith

/-! ### 2. Geometric Action `Multiplicative ℤ ↷ ℝ` and Associated Witnesses -/

def toRealZ (g : Multiplicative ℤ) : ℝ := ((Multiplicative.toAdd g : ℤ) : ℝ)

@[instance_reducible]
def mulZActionReal : MulAction (Multiplicative ℤ) ℝ where
  smul g x := x + toRealZ g
  one_smul x := by
    change x + ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) = x
    simp
  mul_smul g h x := by
    change x + ((Multiplicative.toAdd (g * h) : ℤ) : ℝ) =
      (x + ((Multiplicative.toAdd h : ℤ) : ℝ)) + ((Multiplicative.toAdd g : ℤ) : ℝ)
    simp [toAdd_mul]
    ring

theorem isGeometricAction_Z_real :
    @IsGeometricAction (Multiplicative ℤ) ℝ _ _ mulZActionReal := by
  let _ : MulAction (Multiplicative ℤ) ℝ := mulZActionReal
  refine ⟨isCAT0_real, ?_, ?_, ?_⟩
  · intro g
    exact Isometry.of_dist_eq fun x y => by
      change dist (x + toRealZ g) (y + toRealZ g) = dist x y
      simp [Real.dist_eq]
  · intro K hK
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hK.isBounded
    let N : ℤ := ⌈2 * max R 0⌉ + 1
    refine Set.Finite.subset (Set.finite_Icc (-N) N |>.image Multiplicative.ofAdd) ?_
    intro g hg
    rcases hg with ⟨y, ⟨x, hxK, rfl⟩, hyK⟩
    have hx : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hxK
    have hy : |x + toRealZ g| ≤ R := by
      have h1 := hR hyK
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
      exact h1
    have hgn : |toRealZ g| ≤ 2 * max R 0 := by
      have hR0 : R ≤ max R 0 := le_max_left _ _
      have htri := abs_add_le (x + toRealZ g) (-x)
      rw [add_neg_cancel_comm, abs_neg] at htri
      linarith
    have hceil : 2 * max R 0 ≤ (⌈2 * max R 0⌉ : ℝ) := Int.le_ceil _
    have hN : (N : ℝ) = (⌈2 * max R 0⌉ : ℝ) + 1 := by simp [N]
    rcases abs_le.mp hgn with ⟨h1, h2⟩
    dsimp only [toRealZ] at h1 h2
    have hlow : ((-N : ℤ) : ℝ) ≤ ((Multiplicative.toAdd g : ℤ) : ℝ) := by
      push_cast; linarith
    have hhigh : ((Multiplicative.toAdd g : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by
      linarith
    refine ⟨Multiplicative.toAdd g, ⟨Int.cast_le.mp hlow, Int.cast_le.mp hhigh⟩, by simp⟩
  · refine ⟨Set.Icc (0 : ℝ) 1, isCompact_Icc, fun x => ?_⟩
    refine ⟨Multiplicative.ofAdd ⌊x⌋, x - (⌊x⌋ : ℝ),
      ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩, ?_⟩
    change (x - (⌊x⌋ : ℝ)) + ((Multiplicative.toAdd (Multiplicative.ofAdd ⌊x⌋) : ℤ) : ℝ) = x
    simp

theorem adamsBallmannCaprace_Z_real :
    @AdamsBallmannCaprace (Multiplicative ℤ) ℝ _ _ _ _ mulZActionReal isGeometricAction_Z_real := by
  intro H _
  refine ⟨⊤, fun x y => by
    apply Subtype.ext; apply Subtype.ext
    exact mul_comm x.1.1 y.1.1, inferInstance⟩

theorem bridsonHaefligerGeometricBounds_Z_real :
    @BridsonHaefligerGeometricBounds (Multiplicative ℤ) ℝ _ _ mulZActionReal := by
  let _ : MulAction (Multiplicative ℤ) ℝ := mulZActionReal
  refine ⟨⟨1, Nat.one_pos, fun g ⟨m, hm, hpow⟩ => ⟨1, Nat.one_pos, le_rfl, ?_⟩⟩, fun g => ?_⟩
  · have hmul : (m : ℤ) * Multiplicative.toAdd g = 0 := by
      have := congrArg Multiplicative.toAdd hpow
      simpa [toAdd_pow] using this
    have hg0 : Multiplicative.toAdd g = 0 := by
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd (by exact_mod_cast h : m = 0) hm.ne'
      · exact h
    simpa [pow_one] using congrArg Multiplicative.ofAdd hg0
  · by_cases hg : Multiplicative.toAdd g = 0
    · left
      refine ⟨isGeometricAction_Z_real.2.1 g, 0, ?_⟩
      change 0 + toRealZ g = 0
      simp [toRealZ, hg]
    · right
      refine ⟨isGeometricAction_Z_real.2.1 g, ?_⟩
      by_cases hpos : 0 < Multiplicative.toAdd g
      · refine ⟨fun t => t, toRealZ g, fun s t => by simp [Real.dist_eq],
          by dsimp only [toRealZ]; exact_mod_cast hpos, fun t => rfl⟩
      · refine ⟨fun t => -t, -(toRealZ g),
          fun s t => by simp [Real.dist_eq],
          by
            have hneg : Multiplicative.toAdd g < 0 := lt_of_le_of_ne (not_lt.mp hpos) hg
            have : toRealZ g < 0 := by dsimp only [toRealZ]; exact_mod_cast hneg
            linarith,
          fun t => by change -t + toRealZ g = -(t + -(toRealZ g)); ring⟩

noncomputable def rToE1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => x)

private theorem rToE1_apply (x : ℝ) : rToE1 x 0 = x := rfl

private theorem norm_rToE1 (x : ℝ) : ‖rToE1 x‖ = |x| := by
  have hsq : ‖rToE1 x‖ ^ 2 = |x| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [rToE1, Real.norm_eq_abs]
  nlinarith [norm_nonneg (rToE1 x), abs_nonneg x]

private theorem rToE1_continuous : Continuous rToE1 :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ => continuous_id)

theorem flatTorusTheoremExists_Z_real :
    @FlatTorusTheoremExists (Multiplicative ℤ) ℝ _ _ _ _ mulZActionReal := by
  let _ : MulAction (Multiplicative ℤ) ℝ := mulZActionReal
  intro c hc
  have hc0 : Multiplicative.toAdd c ≠ 0 := by
    intro h0
    obtain ⟨_, σ, τ, hσ, hτ, htr⟩ := hc
    have hfix : c • σ 0 = σ 0 := by change σ 0 + toRealZ c = σ 0; simp [toRealZ, h0]
    have hdist := hσ 0 τ
    have htr0 : σ τ = σ 0 := by
      have h := htr 0
      dsimp only at h
      rw [zero_add, hfix] at h
      exact h.symm
    rw [htr0, dist_self, zero_sub, abs_neg, abs_of_pos hτ] at hdist
    linarith
  have htau : ∀ n : ℤ, translationLength (fun x : ℝ => (c ^ n) • x) = |(n : ℝ) * toRealZ c| := by
    intro n
    have hconst : ∀ x : ℝ, dist x ((c ^ n) • x) = |(n : ℝ) * toRealZ c| := fun x => by
      change dist x (x + toRealZ (c ^ n)) = _
      rw [Real.dist_eq, toRealZ, toRealZ, toAdd_zpow, zsmul_eq_mul]
      push_cast
      rw [show x - (x + (n : ℝ) * ((Multiplicative.toAdd c : ℤ) : ℝ)) =
        -((n : ℝ) * ((Multiplicative.toAdd c : ℤ) : ℝ)) by ring, abs_neg]
    simp_rw [translationLength, hconst]
    exact ciInf_const
  let isoZ : (Subgroup.zpowers c) ≃* Multiplicative (Fin 1 → ℤ) :=
    { toFun := fun a => Multiplicative.ofAdd (fun _ => Classical.choose a.2)
      invFun := fun v => ⟨c ^ (Multiplicative.toAdd v 0), Subgroup.zpow_mem_zpowers c _⟩
      left_inv := fun a => Subtype.ext (Classical.choose_spec a.2)
      right_inv := fun v => by
        apply Multiplicative.toAdd.injective
        ext i
        fin_cases i
        have hspec := Classical.choose_spec (Subgroup.zpow_mem_zpowers c (Multiplicative.toAdd v 0))
        have hadd := congrArg Multiplicative.toAdd hspec
        simp only [toAdd_zpow, zsmul_eq_mul] at hadd
        exact mul_right_cancel₀ hc0 hadd
      map_mul' := fun a b => by
        apply Multiplicative.toAdd.injective
        ext i
        fin_cases i
        have ha : c ^ Classical.choose a.2 = a.1 := Classical.choose_spec a.2
        have hb : c ^ Classical.choose b.2 = b.1 := Classical.choose_spec b.2
        have hab : c ^ Classical.choose (a * b).2 = a.1 * b.1 := Classical.choose_spec (a * b).2
        have hmul : c ^ (Classical.choose a.2 + Classical.choose b.2) = c ^ Classical.choose (a * b).2 := by
          rw [zpow_add, ha, hb]; exact hab.symm
        have hadd := congrArg Multiplicative.toAdd hmul
        simp only [toAdd_zpow, zsmul_eq_mul] at hadd
        exact (mul_right_cancel₀ hc0 hadd).symm }
  exact ⟨{
    isoZ := isoZ
    Y := PUnit.{1}
    instMetricY := inferInstance
    instProperY := inferInstance
    instNonemptyY := ⟨PUnit.unit⟩
    cat0Y := ⟨fun _ _ => ⟨fun _ => PUnit.unit, rfl, rfl, fun _ _ _ _ => by simp⟩,
      fun _ _ _ _ _ _ _ _ _ _ _ => by simp⟩
    embed := fun u _ => u 0
    embed_range := by
      ext x; constructor
      · rintro ⟨⟨u, _⟩, rfl⟩ a
        obtain ⟨n, hn⟩ := a.2
        change dist (u 0) (u 0 + toRealZ a.1) = translationLength (fun y : ℝ => a.1 • y)
        rw [← hn, htau n, Real.dist_eq, toRealZ, toRealZ, toAdd_zpow, zsmul_eq_mul]
        push_cast
        rw [show u 0 - (u 0 + (n : ℝ) * ((Multiplicative.toAdd c : ℤ) : ℝ)) =
          -((n : ℝ) * ((Multiplicative.toAdd c : ℤ) : ℝ)) by ring, abs_neg]
      · intro _
        exact ⟨⟨rToE1 x, PUnit.unit⟩, rfl⟩
    embed_dist_sq := fun u v _ _ => by
      simp only [dist_eq_zero.mpr (Subsingleton.elim _ _), zero_pow (by norm_num : 2 ≠ 0), add_zero]
      rw [Real.dist_eq, dist_eq_norm, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs]
    vec := fun a => rToE1 (toRealZ a.1)
    vec_add := fun a b => by
      ext i; fin_cases i
      change toRealZ (a.1 * b.1) = toRealZ a.1 + toRealZ b.1
      simp [toRealZ, toAdd_mul]
    vec_norm_eq_tau := fun a => by
      obtain ⟨n, hn⟩ := a.2
      change ‖rToE1 (toRealZ a.1)‖ = translationLength (fun x : ℝ => a.1 • x)
      rw [norm_rToE1, ← hn, htau n, toRealZ, toRealZ, toAdd_zpow, zsmul_eq_mul]
      push_cast; rfl
    vec_basis_linIndep := by
      rw [Fintype.linearIndependent_iff]
      intro f hf i
      fin_cases i
      have h0 : f 0 * toRealZ c = 0 := by
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hf
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.smul_apply,
          smul_eq_mul, PiLp.zero_apply] at h1
        have hiso : (isoZ.symm (Multiplicative.ofAdd (Pi.single 0 1))).1 = c := by
          change c ^ (1 : ℤ) = c; exact zpow_one c
        simpa [rToE1_apply, hiso] using h1
      have hc0R : toRealZ c ≠ 0 := by dsimp only [toRealZ]; exact_mod_cast hc0
      exact (mul_eq_zero.mp h0).resolve_right hc0R
    lattice_fund_domain := by
      let r : ℝ := |toRealZ c|
      refine ⟨rToE1 '' Set.Icc (-r) r, isCompact_Icc.image rToE1_continuous, fun u => ?_⟩
      let q : ℤ := ⌊u 0 / toRealZ c⌋
      refine ⟨⟨c ^ q, Subgroup.zpow_mem_zpowers c q⟩,
        rToE1 (u 0 - (q : ℝ) * toRealZ c),
        ⟨u 0 - (q : ℝ) * toRealZ c, ?_, rfl⟩, ?_⟩
      · have h1 : (q : ℝ) ≤ u 0 / toRealZ c := Int.floor_le _
        have h2 : u 0 / toRealZ c < (q : ℝ) + 1 := Int.lt_floor_add_one _
        by_cases hcpos : (0 : ℝ) < toRealZ c
        · have hr_eq : r = toRealZ c := abs_of_pos hcpos
          have h1' : (q : ℝ) * toRealZ c ≤ u 0 := (le_div_iff₀ hcpos).mp h1
          have h2' : u 0 < ((q : ℝ) + 1) * toRealZ c := (div_lt_iff₀ hcpos).mp h2
          exact ⟨by linarith, by linarith⟩
        · have hcneg : toRealZ c < 0 :=
            lt_of_le_of_ne (not_lt.mp hcpos) (by dsimp only [toRealZ]; exact_mod_cast hc0)
          have hr_eq : r = -(toRealZ c) := abs_of_neg hcneg
          have h1' : u 0 ≤ (q : ℝ) * toRealZ c := (le_div_iff_of_neg hcneg).mp h1
          have h2' : ((q : ℝ) + 1) * toRealZ c < u 0 := (div_lt_iff_of_neg hcneg).mp h2
          exact ⟨by linarith, by linarith⟩
      · ext i; fin_cases i
        change toRealZ (c ^ q) + (u 0 - (q : ℝ) * toRealZ c) = u 0
        simp only [toRealZ, toAdd_zpow, zsmul_eq_mul]
        push_cast
        ring
    A_action := fun _ _ _ => rfl
    C_act_E :=
      { smul := fun g u => u + rToE1 (toRealZ g.1)
        one_smul := fun u => by
          ext i; fin_cases i
          change u 0 + toRealZ 1 = u 0
          simp [toRealZ]
        mul_smul := fun g h u => by
          ext i; fin_cases i
          change u 0 + toRealZ (g.1 * h.1) = (u 0 + toRealZ h.1) + toRealZ g.1
          simp only [toRealZ, toAdd_mul, Int.cast_add]; ring }
    C_act_Y :=
      { smul := fun _ y => y
        one_smul := fun _ => rfl
        mul_smul := fun _ _ _ => rfl }
    C_act_E_isom := fun g => Isometry.of_dist_eq fun u v => by
      change dist (u + rToE1 (toRealZ g.1)) (v + rToE1 (toRealZ g.1)) = dist u v
      simp [dist_eq_norm]
    C_act_Y_isom := fun _ => Isometry.of_dist_eq fun _ _ => rfl
    C_action := fun _ _ _ => rfl
    C_act_A_eq_E := fun _ _ _ => rfl
    C_act_A_triv_Y := fun _ _ _ => rfl
  }⟩

noncomputable def productSplittingData_Z_real :
    @ProductSplittingData (Multiplicative ℤ) ℝ _ _ _ _ mulZActionReal :=
  let _ : MulAction (Multiplicative ℤ) ℝ := mulZActionReal
  { m := 1
    k := 0
    X_i := Fin.elim0
    instMetric := fun i => Fin.elim0 i
    instProper := fun i => Fin.elim0 i
    o_i := fun i => Fin.elim0 i
    cat0_i := fun i => Fin.elim0 i
    unbounded_i := fun i => Fin.elim0 i
    cocompact_i := fun i => Fin.elim0 i
    d_i := fun i => Fin.elim0 i
    d_i_spec := fun i => Fin.elim0 i
    factor_type := fun i => Fin.elim0 i
    Γ₀ := ⊤
    Γ₀_normal := inferInstance
    Γ₀_finIdx := inferInstance
    act_E :=
      { smul := fun g u => u + rToE1 (toRealZ g.1)
        one_smul := fun u => by
          ext i; fin_cases i
          change u 0 + toRealZ 1 = u 0
          simp [toRealZ]
        mul_smul := fun g h u => by
          ext i; fin_cases i
          change u 0 + toRealZ (g.1 * h.1) = (u 0 + toRealZ h.1) + toRealZ g.1
          simp only [toRealZ, toAdd_mul, Int.cast_add]; ring }
    act_E_isom := fun g => Isometry.of_dist_eq fun u v => by
      change dist (u + rToE1 (toRealZ g.1)) (v + rToE1 (toRealZ g.1)) = dist u v
      simp [dist_eq_norm]
    act_i := fun i => Fin.elim0 i
    act_i_isom := fun i => Fin.elim0 i
    embed := fun u _ => u 0
    embed_closedConvex := by
      have hrange : Set.range (fun p : EuclideanSpace ℝ (Fin 1) × (∀ i : Fin 0, Fin.elim0 i) =>
          p.1 0) = Set.univ := by
        ext x; simp only [Set.mem_range, Set.mem_univ, iff_true]
        exact ⟨⟨rToE1 x, fun i => Fin.elim0 i⟩, rfl⟩
      rw [hrange]
      exact ⟨isClosed_univ, fun _ _ _ _ _ _ _ _ => trivial⟩
    embed_dist_sq := fun u v _ _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rw [Real.dist_eq, dist_eq_norm, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq]
    embed_equivar := fun _ _ _ => rfl }

/-! ### 3. Simplicial Tree Action: `ℤ` acting on the bi-infinite line graph `(ℤ, lineGraph)` -/

def lineGraph : SimpleGraph ℤ :=
  SimpleGraph.fromRel (fun m n : ℤ => m + 1 = n)

private theorem lineGraph_adj_iff (m n : ℤ) :
    lineGraph.Adj m n ↔ m + 1 = n ∨ n + 1 = m := by
  simp only [lineGraph, SimpleGraph.fromRel_adj]
  constructor
  · exact And.right
  · intro h; exact ⟨by omega, h⟩

@[instance_reducible]
def mulZActionInt : MulAction (Multiplicative ℤ) ℤ where
  smul g n := n + (Multiplicative.toAdd g : ℤ)
  one_smul n := by
    change n + (Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) = n
    simp
  mul_smul g h n := by
    change n + (Multiplicative.toAdd (g * h) : ℤ) =
      (n + (Multiplicative.toAdd h : ℤ)) + (Multiplicative.toAdd g : ℤ)
    simp [toAdd_mul]; omega

private theorem lineGraph_connected : lineGraph.Connected := by
  refine ⟨fun u v => ?_⟩
  suffices h : ∀ (d : ℕ) (a b : ℤ), (b - a).natAbs = d → lineGraph.Reachable a b from
    h (v - u).natAbs u v rfl
  intro d
  induction d with
  | zero =>
    intro a b hab
    have : a = b := by omega
    subst this; exact SimpleGraph.Reachable.refl _
  | succ d ih =>
    intro a b hab
    by_cases hlt : a < b
    · have h1 : lineGraph.Adj a (a + 1) := (lineGraph_adj_iff _ _).mpr (Or.inl rfl)
      exact (SimpleGraph.Adj.reachable h1).trans (ih (a + 1) b (by omega))
    · have h1 : lineGraph.Adj a (a - 1) := (lineGraph_adj_iff _ _).mpr (Or.inr (by omega))
      exact (SimpleGraph.Adj.reachable h1).trans (ih (a - 1) b (by omega))

private theorem lineGraph_isAcyclic : lineGraph.IsAcyclic := by
  intro u p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  let f : Fin p.length → ℤ := fun i => p.getVert i.1
  have hlen_pos : 0 < p.length := by omega
  have hne : (Finset.univ : Finset (Fin p.length)).Nonempty := ⟨⟨0, hlen_pos⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ f hne
  let prevIdx : Fin p.length := ⟨(i₀.1 + p.length - 1) % p.length, Nat.mod_lt _ hlen_pos⟩
  let nextIdx : Fin p.length := ⟨(i₀.1 + 1) % p.length, Nat.mod_lt _ hlen_pos⟩
  have hne_prev_next : prevIdx ≠ nextIdx := by
    intro h
    have hval : (i₀.1 + p.length - 1) % p.length = (i₀.1 + 1) % p.length := congrArg Fin.val h
    have h1 : (i₀.1 + p.length - 1) % p.length = if i₀.1 = 0 then p.length - 1 else i₀.1 - 1 := by
      split_ifs with hz
      · rw [hz, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      · rw [show i₀.1 + p.length - 1 = (i₀.1 - 1) + p.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    have h2 : (i₀.1 + 1) % p.length = if i₀.1 + 1 = p.length then 0 else i₀.1 + 1 := by
      split_ifs with he
      · rw [he, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [h1, h2] at hval
    split_ifs at hval <;> omega
  have hadj_next : lineGraph.Adj (f i₀) (f nextIdx) := by
    by_cases hlast : i₀.1 + 1 = p.length
    · have hnext0 : nextIdx.1 = 0 := by simp [nextIdx, hlast]
      have hget : p.getVert (i₀.1 + 1) = p.getVert 0 := by
        rw [hlast, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      have hadj := p.adj_getVert_succ (show i₀.1 < p.length from i₀.2)
      simpa [f, hnext0, hget] using hadj
    · have hnext : nextIdx.1 = i₀.1 + 1 := by
        simp only [nextIdx]; exact Nat.mod_eq_of_lt (by omega)
      simpa [f, hnext] using p.adj_getVert_succ i₀.2
  have hadj_prev : lineGraph.Adj (f prevIdx) (f i₀) := by
    by_cases hz : i₀.1 = 0
    · have hprev : prevIdx.1 = p.length - 1 := by
        simp only [prevIdx, hz, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have hget : p.getVert (p.length - 1 + 1) = p.getVert 0 := by
        rw [show p.length - 1 + 1 = p.length by omega,
          SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      have hadj := p.adj_getVert_succ (show p.length - 1 < p.length by omega)
      simpa [f, hprev, hz, hget] using hadj
    · have hprev : prevIdx.1 = i₀.1 - 1 := by
        simp only [prevIdx]
        rw [show i₀.1 + p.length - 1 = (i₀.1 - 1) + p.length by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      have hadj := p.adj_getVert_succ (show i₀.1 - 1 < p.length by omega)
      rw [show i₀.1 - 1 + 1 = i₀.1 by omega] at hadj
      simpa [f, hprev] using hadj
  have hle_next : f nextIdx ≤ f i₀ := hi₀_max nextIdx (Finset.mem_univ _)
  have hle_prev : f prevIdx ≤ f i₀ := hi₀_max prevIdx (Finset.mem_univ _)
  have heq_pn : f prevIdx = f nextIdx := by
    rcases (lineGraph_adj_iff _ _).mp hadj_next with h1 | h1 <;>
    rcases (lineGraph_adj_iff _ _).mp hadj_prev with h2 | h2 <;> omega
  have hnodup : (p.support.tail).Nodup := hp.support_nodup
  have htail_len : p.support.tail.length = p.length := by
    simp [SimpleGraph.Walk.length_support]
  have hget_tail : ∀ j : Fin p.length,
      p.support.tail[j.1]'(by omega) = p.getVert (j.1 + 1) := by
    intro j
    rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
  have hinj_f : Function.Injective f := by
    intro a b hab
    let sa : Fin p.length := ⟨(a.1 + p.length - 1) % p.length, Nat.mod_lt _ hlen_pos⟩
    let sb : Fin p.length := ⟨(b.1 + p.length - 1) % p.length, Nat.mod_lt _ hlen_pos⟩
    have hsa : p.support.tail[sa.1]'(by omega) = f a := by
      rw [hget_tail]
      by_cases hz : a.1 = 0
      · have h1 : sa.1 = p.length - 1 := by
          simp only [sa, hz, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [h1, show p.length - 1 + 1 = p.length by omega,
          SimpleGraph.Walk.getVert_length, ← SimpleGraph.Walk.getVert_zero p]
        simp [f, hz]
      · have h1 : sa.1 = a.1 - 1 := by
          simp only [sa]
          rw [show a.1 + p.length - 1 = (a.1 - 1) + p.length by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1, show a.1 - 1 + 1 = a.1 by omega]
    have hsb : p.support.tail[sb.1]'(by omega) = f b := by
      rw [hget_tail]
      by_cases hz : b.1 = 0
      · have h1 : sb.1 = p.length - 1 := by
          simp only [sb, hz, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [h1, show p.length - 1 + 1 = p.length by omega,
          SimpleGraph.Walk.getVert_length, ← SimpleGraph.Walk.getVert_zero p]
        simp [f, hz]
      · have h1 : sb.1 = b.1 - 1 := by
          simp only [sb]
          rw [show b.1 + p.length - 1 = (b.1 - 1) + p.length by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1, show b.1 - 1 + 1 = b.1 by omega]
    have hidx : sa.1 = sb.1 :=
      (List.Nodup.getElem_inj_iff hnodup).mp (by rw [hsa, hsb, hab])
    have h1a : sa.1 = if a.1 = 0 then p.length - 1 else a.1 - 1 := by
      simp only [sa]
      split_ifs with hz
      · rw [hz, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      · rw [show a.1 + p.length - 1 = (a.1 - 1) + p.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    have h1b : sb.1 = if b.1 = 0 then p.length - 1 else b.1 - 1 := by
      simp only [sb]
      split_ifs with hz
      · rw [hz, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      · rw [show b.1 + p.length - 1 = (b.1 - 1) + p.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    rw [h1a, h1b] at hidx
    ext
    split_ifs at hidx <;> omega
  exact hne_prev_next (hinj_f heq_pn)

theorem isSimplicialTreeAction_Z_line :
    @IsSimplicialTreeAction (Multiplicative ℤ) ℤ _ lineGraph mulZActionInt := by
  let _ : MulAction (Multiplicative ℤ) ℤ := mulZActionInt
  refine ⟨⟨lineGraph_connected, lineGraph_isAcyclic⟩, fun g u v => ?_⟩
  rw [lineGraph_adj_iff, lineGraph_adj_iff]
  change (u + (Multiplicative.toAdd g : ℤ)) + 1 = v + (Multiplicative.toAdd g : ℤ) ∨
      (v + (Multiplicative.toAdd g : ℤ)) + 1 = u + (Multiplicative.toAdd g : ℤ) ↔
      u + 1 = v ∨ v + 1 = u
  omega

/-! ### 4. Complete CAT(1) Metric Graph Witness on `[0, π/4] ⊂ ℝ` -/

noncomputable abbrev IccPi4 := Set.Icc (0 : ℝ) (Real.pi / 4)

private theorem unitGeod_Icc_eq {x y : IccPi4} {γ : ℝ → IccPi4}
    (hγ : IsUnitGeodesic x y γ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (dist x y)) :
    (γ t : ℝ) = if (x : ℝ) ≤ (y : ℝ) then (x : ℝ) + t else (x : ℝ) - t := by
  have h1 : |(γ t : ℝ) - (x : ℝ)| = t := by
    have := hγ.2.2 t ht 0 ⟨le_rfl, dist_nonneg⟩
    rw [hγ.1, sub_zero, abs_of_nonneg ht.1] at this
    simpa [Subtype.dist_eq, Real.dist_eq] using this
  have h2 : |(γ t : ℝ) - (y : ℝ)| = |(x : ℝ) - (y : ℝ)| - t := by
    have := hγ.2.2 t ht (dist x y) ⟨dist_nonneg, le_rfl⟩
    rw [hγ.2.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at this
    simpa [Subtype.dist_eq, Real.dist_eq] using this
  split_ifs with hxy
  · have hxy' : |(x : ℝ) - (y : ℝ)| = (y : ℝ) - (x : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [hxy'] at h2
    rcases abs_cases ((γ t : ℝ) - (x : ℝ)) with ⟨h1a, _⟩ | ⟨h1a, _⟩ <;>
    rcases abs_cases ((γ t : ℝ) - (y : ℝ)) with ⟨h2a, _⟩ | ⟨h2a, _⟩ <;> linarith [ht.1]
  · have hxy' : |(x : ℝ) - (y : ℝ)| = (x : ℝ) - (y : ℝ) := abs_of_nonneg (by linarith)
    rw [hxy'] at h2
    rcases abs_cases ((γ t : ℝ) - (x : ℝ)) with ⟨h1a, _⟩ | ⟨h1a, _⟩ <;>
    rcases abs_cases ((γ t : ℝ) - (y : ℝ)) with ⟨h2a, _⟩ | ⟨h2a, _⟩ <;> linarith [ht.1]

private theorem unitGeod_Icc_image {x y : IccPi4} {γ : ℝ → IccPi4}
    (hγ : IsUnitGeodesic x y γ) (z : IccPi4) :
    z ∈ γ '' Set.Icc (0 : ℝ) (dist x y) ↔
      min (x : ℝ) (y : ℝ) ≤ (z : ℝ) ∧ (z : ℝ) ≤ max (x : ℝ) (y : ℝ) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hval := unitGeod_Icc_eq hγ ht
    have hd : dist x y = |(x : ℝ) - (y : ℝ)| := by simp [Subtype.dist_eq, Real.dist_eq]
    rw [hval]
    split_ifs with hxy
    · rw [min_eq_left hxy, max_eq_right hxy]
      have : dist x y = (y : ℝ) - (x : ℝ) := by rw [hd, abs_sub_comm, abs_of_nonneg (by linarith)]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [min_eq_right (le_of_not_ge hxy), max_eq_left (le_of_not_ge hxy)]
      have : dist x y = (x : ℝ) - (y : ℝ) := by rw [hd, abs_of_nonneg (by linarith)]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rintro ⟨hmin, hmax⟩
    by_cases hxy : (x : ℝ) ≤ (y : ℝ)
    · rw [min_eq_left hxy] at hmin
      rw [max_eq_right hxy] at hmax
      have hd : dist x y = (y : ℝ) - (x : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      have ht : (z : ℝ) - (x : ℝ) ∈ Set.Icc (0 : ℝ) (dist x y) := ⟨by linarith, by linarith⟩
      refine ⟨(z : ℝ) - (x : ℝ), ht, Subtype.ext ?_⟩
      rw [unitGeod_Icc_eq hγ ht]
      simp only [hxy, ↓reduceIte]; ring
    · rw [min_eq_right (le_of_not_ge hxy)] at hmin
      rw [max_eq_left (le_of_not_ge hxy)] at hmax
      have hd : dist x y = (x : ℝ) - (y : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
      have ht : (x : ℝ) - (z : ℝ) ∈ Set.Icc (0 : ℝ) (dist x y) := ⟨by linarith, by linarith⟩
      refine ⟨(x : ℝ) - (z : ℝ), ht, Subtype.ext ?_⟩
      rw [unitGeod_Icc_eq hγ ht]
      simp only [hxy, ↓reduceIte]; ring

noncomputable def completeCAT1MetricGraph_Icc :
    CompleteCAT1MetricGraph IccPi4 where
  complete := isClosed_Icc.completeSpace_coe
  is_length_space := fun x y ε hε => by
    let α : ℝ → IccPi4 := fun s =>
      let t := max 0 (min 1 s)
      ⟨(1 - t) * (x : ℝ) + t * (y : ℝ),
        by
          have ht0 : 0 ≤ t := le_max_left _ _
          have ht1 : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
          nlinarith [x.2.1, y.2.1],
        by
          have ht0 : 0 ≤ t := le_max_left _ _
          have ht1 : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
          nlinarith [x.2.2, y.2.2]⟩
    refine ⟨α, ?_, ?_, ?_, ?_⟩
    · refine Continuous.continuousOn ?_
      refine Continuous.subtype_mk ?_ _
      have ht_cont : Continuous (fun s : ℝ => max (0 : ℝ) (min (1 : ℝ) s)) :=
        continuous_const.max (continuous_const.min continuous_id)
      exact ((continuous_const.sub ht_cont).mul continuous_const).add (ht_cont.mul continuous_const)
    · apply Subtype.ext; simp [α]
    · apply Subtype.ext; simp [α]
    · intro s hs
      have hts : max (0 : ℝ) (min 1 s) = s := by
        rw [min_eq_right hs.2, max_eq_right hs.1]
      have hval : (α s : ℝ) = (1 - s) * (x : ℝ) + s * (y : ℝ) := by dsimp only [α]; rw [hts]
      rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
        Real.dist_eq, Real.dist_eq, Real.dist_eq, hval]
      have h1 : (x : ℝ) - ((1 - s) * (x : ℝ) + s * (y : ℝ)) = s * ((x : ℝ) - (y : ℝ)) := by ring
      have h2 : ((1 - s) * (x : ℝ) + s * (y : ℝ)) - (y : ℝ) = (1 - s) * ((x : ℝ) - (y : ℝ)) := by ring
      rw [h1, h2, abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (show (0 : ℝ) ≤ 1 - s by linarith [hs.2])]
      linarith
  unique_geod := fun x y _ => by
    have hpi4 : 0 ≤ Real.pi / 4 := by linarith [Real.pi_pos]
    refine ⟨⟨fun t => if (x : ℝ) ≤ (y : ℝ) then
        ⟨max 0 (min (Real.pi / 4) ((x : ℝ) + t)),
          le_max_left _ _, max_le hpi4 (min_le_left _ _)⟩
      else
        ⟨max 0 (min (Real.pi / 4) ((x : ℝ) - t)),
          le_max_left _ _, max_le hpi4 (min_le_left _ _)⟩,
      ?_, ?_, ?_⟩, ?_⟩
    · apply Subtype.ext
      split_ifs <;> simp [min_eq_right x.2.2, max_eq_right x.2.1]
    · apply Subtype.ext
      have hd : dist x y = |(x : ℝ) - (y : ℝ)| := by simp [Subtype.dist_eq, Real.dist_eq]
      split_ifs with hxy
      · have : dist x y = (y : ℝ) - (x : ℝ) := by rw [hd, abs_sub_comm, abs_of_nonneg (by linarith)]
        simp [this, min_eq_right y.2.2, max_eq_right y.2.1]
      · have : dist x y = (x : ℝ) - (y : ℝ) := by rw [hd, abs_of_nonneg (by linarith)]
        simp [this, min_eq_right y.2.2, max_eq_right y.2.1]
    · intro s hs t ht
      have hd : dist x y = |(x : ℝ) - (y : ℝ)| := by simp [Subtype.dist_eq, Real.dist_eq]
      rw [Subtype.dist_eq, Real.dist_eq]
      split_ifs with hxy
      · have hxy' : dist x y = (y : ℝ) - (x : ℝ) := by
          rw [hd, abs_sub_comm, abs_of_nonneg (by linarith)]
        have hs0 : 0 ≤ (x : ℝ) + s := by linarith [x.2.1, hs.1]
        have hs1 : (x : ℝ) + s ≤ Real.pi / 4 := by linarith [y.2.2, hs.2, hxy']
        have ht0 : 0 ≤ (x : ℝ) + t := by linarith [x.2.1, ht.1]
        have ht1 : (x : ℝ) + t ≤ Real.pi / 4 := by linarith [y.2.2, ht.2, hxy']
        simp [min_eq_right hs1, max_eq_right hs0, min_eq_right ht1, max_eq_right ht0]
      · have hxy' : dist x y = (x : ℝ) - (y : ℝ) := by rw [hd, abs_of_nonneg (by linarith)]
        have hs0 : 0 ≤ (x : ℝ) - s := by linarith [y.2.1, hs.2, hxy']
        have hs1 : (x : ℝ) - s ≤ Real.pi / 4 := by linarith [x.2.2, hs.1]
        have ht0 : 0 ≤ (x : ℝ) - t := by linarith [y.2.1, ht.2, hxy']
        have ht1 : (x : ℝ) - t ≤ Real.pi / 4 := by linarith [x.2.2, ht.1]
        simp [min_eq_right hs1, max_eq_right hs0, min_eq_right ht1, max_eq_right ht0, abs_sub_comm]
    · intro γ₁ γ₂ h₁ h₂ t ht
      apply Subtype.ext
      rw [unitGeod_Icc_eq h₁ ht, unitGeod_Icc_eq h₂ ht]
  no_short_cycle := fun a b c γ_ab γ_bc γ_ca h_ab h_bc h_ca _ s₁ hs₁ s₂ hs₂ _s₃ _hs₃
      hs₁_le hs₂_le _hs₃_le heq₁ heq₂ _heq₃ hnot₁ hnot₂ _hnot₃ => by
    have h_ab_mem_ca : ∀ t ∈ Set.Icc (0 : ℝ) (dist a b),
        (min (a : ℝ) (c : ℝ) ≤ (γ_ab t : ℝ) ∧ (γ_ab t : ℝ) ≤ max (a : ℝ) (c : ℝ)) →
        t ≤ s₁ := by
      intro t ht hmem
      by_contra hgt; push Not at hgt
      exact hnot₁ t ⟨hgt, ht.2⟩ ((unitGeod_Icc_image h_ca (γ_ab t)).mpr
        ⟨by simpa [min_comm] using hmem.1, by simpa [max_comm] using hmem.2⟩)
    have h_bc_mem_ab : ∀ t ∈ Set.Icc (0 : ℝ) (dist b c),
        (min (a : ℝ) (b : ℝ) ≤ (γ_bc t : ℝ) ∧ (γ_bc t : ℝ) ≤ max (a : ℝ) (b : ℝ)) →
        t ≤ s₂ := by
      intro t ht hmem
      by_contra hgt; push Not at hgt
      exact hnot₂ t ⟨hgt, ht.2⟩ ((unitGeod_Icc_image h_ab (γ_bc t)).mpr hmem)
    have hab_s1_ab : min (a : ℝ) (b : ℝ) ≤ (γ_ab s₁ : ℝ) ∧ (γ_ab s₁ : ℝ) ≤ max (a : ℝ) (b : ℝ) :=
      (unitGeod_Icc_image h_ab (γ_ab s₁)).mp ⟨s₁, hs₁, rfl⟩
    have hab_s1_ca : min (a : ℝ) (c : ℝ) ≤ (γ_ab s₁ : ℝ) ∧ (γ_ab s₁ : ℝ) ≤ max (a : ℝ) (c : ℝ) := by
      have hm := (unitGeod_Icc_image h_ca (γ_ab s₁)).mp
        ⟨dist c a - s₁, ⟨by linarith, by linarith [hs₁.1]⟩, heq₁.symm⟩
      exact ⟨by simpa [min_comm] using hm.1, by simpa [max_comm] using hm.2⟩
    have hbc_s2_bc : min (b : ℝ) (c : ℝ) ≤ (γ_bc s₂ : ℝ) ∧ (γ_bc s₂ : ℝ) ≤ max (b : ℝ) (c : ℝ) :=
      (unitGeod_Icc_image h_bc (γ_bc s₂)).mp ⟨s₂, hs₂, rfl⟩
    have hbc_s2_ab : min (a : ℝ) (b : ℝ) ≤ (γ_bc s₂ : ℝ) ∧ (γ_bc s₂ : ℝ) ≤ max (a : ℝ) (b : ℝ) :=
      (unitGeod_Icc_image h_ab (γ_bc s₂)).mp
        ⟨dist a b - s₂, ⟨by linarith, by linarith [hs₂.1]⟩, heq₂.symm⟩
    apply Subtype.ext
    rcases le_total (a : ℝ) (b : ℝ) with hab | hba <;>
    rcases le_total (b : ℝ) (c : ℝ) with hbc | hcb <;>
    rcases le_total (a : ℝ) (c : ℝ) with hac | hca
    · -- a ≤ b ≤ c: median is b
      have hb1 : dist a b ≤ s₁ := h_ab_mem_ca (dist a b) ⟨dist_nonneg, le_rfl⟩
        (by rw [h_ab.2.1, min_eq_left hac, max_eq_right hac]; exact ⟨hab, hbc⟩)
      have hs1_eq : s₁ = dist a b := le_antisymm hs₁.2 hb1
      rw [hs1_eq, h_ab.2.1]
      rw [min_eq_left hbc, max_eq_right hbc] at hbc_s2_bc
      rw [min_eq_left hab, max_eq_right hab] at hbc_s2_ab
      linarith
    · -- a ≤ b ≤ c ≤ a => a = b = c
      rw [min_eq_left hab, max_eq_right hab] at hab_s1_ab hbc_s2_ab
      linarith
    · -- a ≤ c ≤ b: median is c
      have hdc : dist c a = (c : ℝ) - (a : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
      have hdab : dist a b = (b : ℝ) - (a : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      have hca_le : dist c a ≤ s₁ := h_ab_mem_ca (dist c a) ⟨dist_nonneg, by linarith⟩ (by
        rw [unitGeod_Icc_eq h_ab ⟨dist_nonneg, by linarith⟩]
        simp only [hab, ↓reduceIte, hdc, min_eq_left hac, max_eq_right hac]
        exact ⟨by linarith, by linarith⟩)
      have hs1_eq : s₁ = dist c a := le_antisymm hs₁_le hca_le
      have h1 : γ_ab s₁ = c := by rw [heq₁, hs1_eq, sub_self, h_ca.1]
      have h2_le : dist b c ≤ s₂ := h_bc_mem_ab (dist b c) ⟨dist_nonneg, le_rfl⟩
        (by rw [h_bc.2.1, min_eq_left hab, max_eq_right hab]; exact ⟨hac, hcb⟩)
      have hs2_eq : s₂ = dist b c := le_antisymm hs₂.2 h2_le
      have h2 : γ_bc s₂ = c := by rw [hs2_eq, h_bc.2.1]
      rw [h1, h2]
    · -- c ≤ a ≤ b: median is a
      rw [min_eq_left hab, max_eq_right hab] at hab_s1_ab
      rw [min_eq_right hca, max_eq_left hca] at hab_s1_ca
      have h1 : (γ_ab s₁ : ℝ) = (a : ℝ) := by linarith
      have hdab : dist a b = (b : ℝ) - (a : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      have hdbc : dist b c = (b : ℝ) - (c : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
      have hab_le : dist a b ≤ s₂ := h_bc_mem_ab (dist a b) ⟨dist_nonneg, by linarith⟩ (by
        rw [unitGeod_Icc_eq h_bc ⟨dist_nonneg, by linarith⟩]
        split_ifs with hbc'
        · have heq : (b : ℝ) = (c : ℝ) := le_antisymm hbc' hcb
          rw [hdab, min_eq_left hab, max_eq_right hab]; exact ⟨by linarith, by linarith⟩
        · rw [hdab, min_eq_left hab, max_eq_right hab]; exact ⟨by linarith, by linarith⟩)
      have hs2_eq : s₂ = dist a b := le_antisymm hs₂_le hab_le
      have h2 : γ_bc s₂ = a := by rw [heq₂, hs2_eq, sub_self, h_ab.1]
      rw [h1, h2]
    · -- b ≤ a ≤ c: median is a
      rw [min_eq_right hba, max_eq_left hba] at hab_s1_ab
      rw [min_eq_left hac, max_eq_right hac] at hab_s1_ca
      have h1 : (γ_ab s₁ : ℝ) = (a : ℝ) := by linarith
      have hdab : dist a b = (a : ℝ) - (b : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
      have hdbc : dist b c = (c : ℝ) - (b : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      have hab_le : dist a b ≤ s₂ := h_bc_mem_ab (dist a b) ⟨dist_nonneg, by linarith⟩ (by
        rw [unitGeod_Icc_eq h_bc ⟨dist_nonneg, by linarith⟩]
        simp only [hbc, ↓reduceIte, hdab, min_eq_right hba, max_eq_left hba]
        exact ⟨by linarith, by linarith⟩)
      have hs2_eq : s₂ = dist a b := le_antisymm hs₂_le hab_le
      have h2 : γ_bc s₂ = a := by rw [heq₂, hs2_eq, sub_self, h_ab.1]
      rw [h1, h2]
    · -- b ≤ c ≤ a: median is c
      have hdc : dist c a = (a : ℝ) - (c : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      have hdab : dist a b = (a : ℝ) - (b : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
      have hca_le : dist c a ≤ s₁ := h_ab_mem_ca (dist c a) ⟨dist_nonneg, by linarith⟩ (by
        rw [unitGeod_Icc_eq h_ab ⟨dist_nonneg, by linarith⟩]
        split_ifs with hab'
        · have heq : (a : ℝ) = (b : ℝ) := le_antisymm hab' hba
          rw [hdc, min_eq_right hca, max_eq_left hca]; exact ⟨by linarith, by linarith⟩
        · rw [hdc, min_eq_right hca, max_eq_left hca]; exact ⟨by linarith, by linarith⟩)
      have hs1_eq : s₁ = dist c a := le_antisymm hs₁_le hca_le
      have h1 : γ_ab s₁ = c := by rw [heq₁, hs1_eq, sub_self, h_ca.1]
      have h2_le : dist b c ≤ s₂ := h_bc_mem_ab (dist b c) ⟨dist_nonneg, le_rfl⟩
        (by rw [h_bc.2.1, min_eq_right hba, max_eq_left hba]; exact ⟨hbc, hca⟩)
      have hs2_eq : s₂ = dist b c := le_antisymm hs₂.2 h2_le
      have h2 : γ_bc s₂ = c := by rw [hs2_eq, h_bc.2.1]
      rw [h1, h2]
    · -- b ≤ a, c ≤ b, a ≤ c => a = b = c
      rw [min_eq_right hba, max_eq_left hba] at hab_s1_ab hbc_s2_ab
      linarith
    · -- c ≤ b ≤ a: median is b
      have hb1 : dist a b ≤ s₁ := h_ab_mem_ca (dist a b) ⟨dist_nonneg, le_rfl⟩
        (by rw [h_ab.2.1, min_eq_right hca, max_eq_left hca]; exact ⟨hcb, hba⟩)
      have hs1_eq : s₁ = dist a b := le_antisymm hs₁.2 hb1
      rw [hs1_eq, h_ab.2.1]
      rw [min_eq_right hcb, max_eq_left hcb] at hbc_s2_bc
      rw [min_eq_right hba, max_eq_left hba] at hbc_s2_ab
      linarith
  alphaMin := Real.pi / 4
  alphaMin_pos := by linarith [Real.pi_pos]
  vertices := {⟨0, le_rfl, by linarith [Real.pi_pos]⟩, ⟨Real.pi / 4, by linarith [Real.pi_pos], le_rfl⟩}
  vertices_sep := fun u hu v hv huv => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · rw [Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg,
        abs_of_pos (show (0 : ℝ) < Real.pi / 4 by linarith [Real.pi_pos])]
    · rw [Subtype.dist_eq, Real.dist_eq, sub_zero,
        abs_of_pos (show (0 : ℝ) < Real.pi / 4 by linarith [Real.pi_pos])]
    · exact absurd rfl huv
  open_edge := fun p len hlen _ hp_isom _ => by
    have hd : dist (p 0) (p len) = len := by
      have h := hp_isom 0 ⟨le_rfl, hlen.le⟩ len ⟨hlen.le, le_rfl⟩
      rw [h, zero_sub, abs_neg, abs_of_pos hlen]
    have hp_geod : IsUnitGeodesic (p 0) (p len) p :=
      ⟨rfl, by rw [hd], fun s hs u hu => hp_isom s (by rwa [← hd]) u (by rwa [← hd])⟩
    have hset : p '' Set.Ioo (0 : ℝ) len =
        Subtype.val ⁻¹' Set.Ioo (min ((p 0 : IccPi4) : ℝ) (p len : ℝ))
          (max ((p 0 : IccPi4) : ℝ) (p len : ℝ)) := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_Ioo]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have hpt := unitGeod_Icc_eq hp_geod ⟨ht.1.le, by rw [hd]; exact ht.2.le⟩
        split_ifs at hpt with hxy
        · have hxy' : len = (p len : ℝ) - (p 0 : ℝ) := by
            calc len = dist (p 0) (p len) := hd.symm
              _ = |(p 0 : ℝ) - (p len : ℝ)| := by rw [Subtype.dist_eq, Real.dist_eq]
              _ = |(p len : ℝ) - (p 0 : ℝ)| := abs_sub_comm _ _
              _ = (p len : ℝ) - (p 0 : ℝ) := abs_of_nonneg (by linarith)
          rw [min_eq_left hxy, max_eq_right hxy, hpt]
          exact ⟨by linarith [ht.1], by linarith [ht.2, hxy']⟩
        · have hxy' : len = (p 0 : ℝ) - (p len : ℝ) := by
            calc len = dist (p 0) (p len) := hd.symm
              _ = |(p 0 : ℝ) - (p len : ℝ)| := by rw [Subtype.dist_eq, Real.dist_eq]
              _ = (p 0 : ℝ) - (p len : ℝ) := abs_of_nonneg (by linarith)
          rw [min_eq_right (le_of_not_ge hxy), max_eq_left (le_of_not_ge hxy), hpt]
          exact ⟨by linarith [ht.2, hxy'], by linarith [ht.1]⟩
      · intro hz
        obtain ⟨t, ht, htz⟩ := (unitGeod_Icc_image hp_geod z).mpr ⟨hz.1.le, hz.2.le⟩
        rw [hd] at ht
        have hne0 : t ≠ 0 := by
          intro h0; rw [h0] at htz; rw [← htz] at hz
          rcases le_total ((p 0 : IccPi4) : ℝ) (p len : ℝ) with hle | hle
          · rw [min_eq_left hle] at hz; linarith [hz.1]
          · rw [max_eq_left hle] at hz; linarith [hz.2]
        have hnel : t ≠ len := by
          intro hl; rw [hl] at htz; rw [← htz] at hz
          rcases le_total ((p 0 : IccPi4) : ℝ) (p len : ℝ) with hle | hle
          · rw [max_eq_right hle] at hz; linarith [hz.2]
          · rw [min_eq_right hle] at hz; linarith [hz.1]
        exact ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm hne0), lt_of_le_of_ne ht.2 hnel⟩, htz⟩
    rw [hset]
    exact isOpen_Ioo.preimage continuous_subtype_val

/-! ### 5. Thick Spherical Building Witness: 3-point discrete space `(Fin 3, d_π)` (`d = 1`) -/

private theorem sphereVec1_eq_pm (u : SphereVec 1) : u.1 0 = 1 ∨ u.1 0 = -1 := by
  have hsq : ‖u.1‖ ^ 2 = 1 := by rw [u.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
    sq_abs] at hsq
  exact sq_eq_one_iff.mp hsq

private theorem sphereVec1_ext {u v : SphereVec 1} (h : u.1 0 = v.1 0) : u = v := by
  apply Subtype.ext
  ext i
  fin_cases i
  exact h

private theorem sphereVec1_eq_or_neg (u v : SphereVec 1) : u = v ∨ u.1 = -v.1 := by
  rcases sphereVec1_eq_pm u with hu | hu <;> rcases sphereVec1_eq_pm v with hv | hv
  · exact Or.inl (sphereVec1_ext (hu.trans hv.symm))
  · right; ext i; fin_cases i; simp [hu, hv]
  · right; ext i; fin_cases i; simp [hu, hv]
  · exact Or.inl (sphereVec1_ext (hu.trans hv.symm))

private theorem orth1_eq_id_or_neg (w : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) :
    w = LinearIsometryEquiv.refl ℝ _ ∨ w = LinearIsometryEquiv.neg ℝ := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := rToE1 1
  have hnorm : ‖w e₀‖ = 1 := by rw [w.norm_map, norm_rToE1, abs_one]
  have hw0 : (w e₀) 0 = 1 ∨ (w e₀) 0 = -1 := sphereVec1_eq_pm ⟨w e₀, hnorm⟩
  have hgen : ∀ v : EuclideanSpace ℝ (Fin 1), v = (v 0) • e₀ := fun v => by
    ext i; fin_cases i; simp [e₀, rToE1_apply]
  rcases hw0 with h1 | h1
  · left
    ext v i
    fin_cases i
    change (w v) 0 = v 0
    conv_lhs => rw [hgen v]
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, h1, mul_one]
  · right
    ext v i
    fin_cases i
    change (w v) 0 = -(v 0)
    conv_lhs => rw [hgen v]
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, h1, mul_neg_one]

theorem isThickSphericalBuilding_fin3 :
    IsThickSphericalBuilding (Fin 3) (fun x y => if x = y then 0 else Real.pi) := by
  let dZ : Fin 3 → Fin 3 → ℝ := fun x y => if x = y then 0 else Real.pi
  let W : Subgroup (EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) := ⊤
  let A : Set (SphereVec 1 → Fin 3) := {ι | Function.Injective ι}
  refine ⟨1, W, A, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `IsFiniteReflectionGroup W`
    refine ⟨?_, ?_, ?_⟩
    · have hsub : (Set.univ : Set (EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1))) ⊆
          {LinearIsometryEquiv.refl ℝ _, LinearIsometryEquiv.neg ℝ} := fun w _ => by
        rcases orth1_eq_id_or_neg w with rfl | rfl <;> simp
      have hfin : (Set.univ : Set (EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1))).Finite :=
        (Set.finite_singleton _ |>.insert _).subset hsub
      exact @Finite.of_injective _ _ (Set.finite_univ_iff.mp hfin) Subtype.val Subtype.val_injective
    · rw [eq_comm, eq_top_iff]
      intro w _
      rcases orth1_eq_id_or_neg w with rfl | rfl
      · exact Subgroup.one_mem _
      · refine Subgroup.subset_closure ⟨trivial, rToE1 1, ?_, fun v => ?_⟩
        · intro h
          have := congrArg (fun u : EuclideanSpace ℝ (Fin 1) => u 0) h
          simp [rToE1_apply] at this
        · ext i; fin_cases i
          change -(v 0) = (v - (2 * inner ℝ v (rToE1 1) / ‖rToE1 1‖ ^ 2) • rToE1 1) 0
          rw [norm_rToE1, abs_one, one_pow, div_one, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          simp [rToE1_apply]; ring
    · intro v hv
      have hneg := hv (LinearIsometryEquiv.neg ℝ) trivial
      ext i; fin_cases i
      have h0 : -(v 0) = v 0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) => u 0) hneg
      change v 0 = 0
      linarith
  · -- `A.Nonempty`
    refine ⟨fun u => if u.1 0 = 1 then 0 else 1, fun u v huv => ?_⟩
    rcases sphereVec1_eq_pm u with hu | hu <;> rcases sphereVec1_eq_pm v with hv | hv
    · exact sphereVec1_ext (hu.trans hv.symm)
    · norm_num [hu, hv] at huv
    · norm_num [hu, hv] at huv
    · exact sphereVec1_ext (hu.trans hv.symm)
  · -- isometric embeddings
    intro ι hι u v
    rcases sphereVec1_eq_or_neg u v with rfl | hneg
    · simp only [↓reduceIte, sphereDist]
      rw [real_inner_self_eq_norm_sq, u.2, one_pow, Real.arccos_one]
    · have hne : u ≠ v := by
        intro h; subst h
        have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) hneg
        change u.1 0 = -(u.1 0) at h0
        rcases sphereVec1_eq_pm u with hu | hu <;> linarith
      have hine : ι u ≠ ι v := fun h => hne (hι h)
      simp only [hine, ↓reduceIte, sphereDist]
      rw [hneg, inner_neg_left, real_inner_self_eq_norm_sq, v.2, one_pow, Real.arccos_neg_one]
  · -- `W`-invariance
    intro ι hι w _ u v huv
    have h1 := hι huv
    apply Subtype.ext
    exact w.injective (congrArg Subtype.val h1)
  · -- apartment overlap
    intro ι₁ hι₁ ι₂ hι₂
    refine ⟨?_, ?_⟩
    · intro u hu v _ huv t _ w ⟨c, hc, hw⟩
      rcases sphereVec1_eq_or_neg u v with rfl | hneg
      · have hw1 : w.1 = c • u.1 := by
          rw [hw]; ext i; fin_cases i; simp; ring
        have hc1 : c = 1 := by
          have := congrArg norm hw1
          rw [w.2, norm_smul, u.2, mul_one, Real.norm_of_nonneg hc.le] at this
          exact this.symm
        have hwu : w = u := Subtype.ext (by rw [hw1, hc1, one_smul])
        rw [hwu]; exact hu
      · exfalso; apply huv; rw [hneg, neg_add_cancel]
    · let epos : SphereVec 1 := ⟨rToE1 1, by rw [norm_rToE1, abs_one]⟩
      let eneg : SphereVec 1 := ⟨rToE1 (-1), by rw [norm_rToE1, abs_neg, abs_one]⟩
      have hcases : ∀ u : SphereVec 1, u = epos ∨ u = eneg := fun u => by
        rcases sphereVec1_eq_pm u with hu | hu
        · exact Or.inl (sphereVec1_ext hu)
        · exact Or.inr (sphereVec1_ext hu)
      have hneg_epos : applyOrth (LinearIsometryEquiv.neg ℝ) epos = eneg :=
        sphereVec1_ext (by change -(1 : ℝ) = -1; rfl)
      have hneg_eneg : applyOrth (LinearIsometryEquiv.neg ℝ) eneg = epos :=
        sphereVec1_ext (by change -(-1 : ℝ) = 1; norm_num)
      have hne_pm : epos ≠ eneg := fun h => by
        have h0 := congrArg (fun x : SphereVec 1 => x.1 0) h
        change (1 : ℝ) = -1 at h0; linarith
      by_cases h1 : ι₁ epos ∈ Set.range ι₂
      · rcases h1 with ⟨v, hv⟩
        rcases hcases v with rfl | rfl
        · refine ⟨LinearIsometryEquiv.refl ℝ _, trivial, fun u hu => ?_⟩
          rcases hcases u with rfl | rfl
          · exact hv
          · rcases hu with ⟨v', hv'⟩
            rcases hcases v' with rfl | rfl
            · exact absurd (hι₁ (hv'.symm.trans hv)).symm hne_pm
            · exact hv'
        · refine ⟨LinearIsometryEquiv.neg ℝ, trivial, fun u hu => ?_⟩
          rcases hcases u with rfl | rfl
          · rw [hneg_epos]; exact hv
          · rcases hu with ⟨v', hv'⟩
            rcases hcases v' with rfl | rfl
            · rw [hneg_eneg]; exact hv'
            · exact absurd (hι₁ (hv'.symm.trans hv)).symm hne_pm
      · by_cases h2 : ι₁ eneg ∈ Set.range ι₂
        · rcases h2 with ⟨v, hv⟩
          rcases hcases v with rfl | rfl
          · refine ⟨LinearIsometryEquiv.neg ℝ, trivial, fun u hu => ?_⟩
            rcases hcases u with rfl | rfl
            · exact absurd hu h1
            · rw [hneg_eneg]; exact hv
          · refine ⟨LinearIsometryEquiv.refl ℝ _, trivial, fun u hu => ?_⟩
            rcases hcases u with rfl | rfl
            · exact absurd hu h1
            · exact hv
        · refine ⟨LinearIsometryEquiv.refl ℝ _, trivial, fun u hu => ?_⟩
          rcases hcases u with rfl | rfl
          · exact absurd hu h1
          · exact absurd hu h2
  · -- any two points lie in an apartment
    intro x y
    let epos : SphereVec 1 := ⟨rToE1 1, by rw [norm_rToE1, abs_one]⟩
    let eneg : SphereVec 1 := ⟨rToE1 (-1), by rw [norm_rToE1, abs_neg, abs_one]⟩
    by_cases hxy : x = y
    · subst hxy
      let y' : Fin 3 := if x = 0 then 1 else 0
      have hne : x ≠ y' := by dsimp only [y']; split_ifs with h <;> simp [h]
      refine ⟨fun u => if u.1 0 = 1 then x else y', fun u v huv => ?_, ?_, ?_⟩
      · rcases sphereVec1_eq_pm u with hu | hu <;> rcases sphereVec1_eq_pm v with hv | hv
        · exact sphereVec1_ext (hu.trans hv.symm)
        · norm_num [hu, hv] at huv; exact absurd huv hne
        · norm_num [hu, hv] at huv; exact absurd huv.symm hne
        · exact sphereVec1_ext (hu.trans hv.symm)
      · exact ⟨epos, by norm_num [epos, rToE1_apply]⟩
      · exact ⟨epos, by norm_num [epos, rToE1_apply]⟩
    · refine ⟨fun u => if u.1 0 = 1 then x else y, fun u v huv => ?_, ?_, ?_⟩
      · rcases sphereVec1_eq_pm u with hu | hu <;> rcases sphereVec1_eq_pm v with hv | hv
        · exact sphereVec1_ext (hu.trans hv.symm)
        · norm_num [hu, hv] at huv; exact absurd huv hxy
        · norm_num [hu, hv] at huv; exact absurd huv.symm hxy
        · exact sphereVec1_ext (hu.trans hv.symm)
      · exact ⟨epos, by norm_num [epos, rToE1_apply]⟩
      · exact ⟨eneg, by norm_num [eneg, rToE1_apply]⟩
  · -- thickness: every panel `P` (`= ∅` for `d = 1`) lies in 3 distinct chambers `{0}, {1}, {2}`!
    intro ι _ v₀ _ α hα
    dsimp only
    intro _
    have hPempty : modelChamber W v₀ ∩ {u : SphereVec 1 | inner ℝ u.1 α = 0} = ∅ := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hu⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hu
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, star_trivial] at hu
      have hα0 : α 0 ≠ 0 := fun h => hα.1 (by ext i; fin_cases i; exact h)
      rcases sphereVec1_eq_pm u with h1 | h1 <;>
        rcases mul_eq_zero.mp hu with ha | hb <;> first | exact hα0 ha | linarith
    have hΔ_eq : modelChamber W v₀ = {v₀} := by
      ext u; simp only [modelChamber, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hu
        have hpos_wall : IsWallNormal W (rToE1 1) := by
          refine ⟨fun h => by have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) h; simp [rToE1_apply] at this,
            LinearIsometryEquiv.neg ℝ, trivial, fun v => by
              ext i; fin_cases i
              change -(v 0) = (v - (2 * inner ℝ v (rToE1 1) / ‖rToE1 1‖ ^ 2) • rToE1 1) 0
              rw [norm_rToE1, abs_one, one_pow, div_one, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
              simp [rToE1_apply]; ring⟩
        have hneg_wall : IsWallNormal W (rToE1 (-1)) := by
          refine ⟨fun h => by have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) h; simp [rToE1_apply] at this,
            LinearIsometryEquiv.neg ℝ, trivial, fun v => by
              ext i; fin_cases i
              change -(v 0) = (v - (2 * inner ℝ v (rToE1 (-1)) / ‖rToE1 (-1)‖ ^ 2) • rToE1 (-1)) 0
              rw [norm_rToE1, abs_neg, abs_one, one_pow, div_one,
                EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
              simp [rToE1_apply]; ring⟩
        rcases sphereVec1_eq_pm v₀ with hv | hv <;> rcases sphereVec1_eq_pm u with hu1 | hu1
        · exact sphereVec1_ext (hu1.trans hv.symm)
        · have h := hu _ hpos_wall (by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            simp [rToE1_apply, hv])
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
          simp [rToE1_apply, hu1] at h
          linarith
        · have h := hu _ hneg_wall (by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            simp [rToE1_apply, hv])
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
          simp [rToE1_apply, hu1] at h
          linarith
        · exact sphereVec1_ext (hu1.trans hv.symm)
      · rintro rfl; intro β _ hβ; exact hβ
    let ι₁ : SphereVec 1 → Fin 3 := fun u => if u = v₀ then 0 else 1
    let ι₂ : SphereVec 1 → Fin 3 := fun u => if u = v₀ then 1 else 2
    let ι₃ : SphereVec 1 → Fin 3 := fun u => if u = v₀ then 2 else 0
    have hinj : ∀ (a b : Fin 3), a ≠ b → Function.Injective (fun u : SphereVec 1 => if u = v₀ then a else b) := by
      intro a b hab u v huv
      by_cases hu : u = v₀ <;> by_cases hv : v = v₀
      · rw [hu, hv]
      · simp [hu, hv] at huv; exact absurd huv hab
      · simp [hu, hv] at huv; exact absurd huv.symm hab
      · rcases sphereVec1_eq_or_neg u v₀ with rfl | h1
        · exact absurd rfl hu
        · rcases sphereVec1_eq_or_neg v v₀ with rfl | h2
          · exact absurd rfl hv
          · exact Subtype.ext (h1.trans h2.symm)
    refine ⟨ι₁, hinj 0 1 (by decide), ι₂, hinj 1 2 (by decide), ι₃, hinj 2 0 (by decide),
      by simp [hPempty], by simp [hPempty], by simp [hPempty], ?_, ?_, ?_⟩
    · simp only [hΔ_eq, Set.image_singleton, ι₁, ι₂, ↓reduceIte]; intro h
      have := Set.singleton_eq_singleton_iff.mp h; exact absurd this (by decide)
    · simp only [hΔ_eq, Set.image_singleton, ι₁, ι₃, ↓reduceIte]; intro h
      have := Set.singleton_eq_singleton_iff.mp h; exact absurd this (by decide)
    · simp only [hΔ_eq, Set.image_singleton, ι₂, ι₃, ↓reduceIte]; intro h
      have := Set.singleton_eq_singleton_iff.mp h; exact absurd this (by decide)
  · -- triangle inequality
    intro x y z
    dsimp only [dZ]
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;>
      simp_all

/-! ### 6. Convex Carrier & Asymptotic Cone Witness on `{0} ⊂ ℝ` -/

theorem isClosedConvex_singleton_zero : IsClosedConvex ({0} : Set ℝ) := by
  refine ⟨isClosed_singleton, fun x hx y hy γ hγ t ht => ?_⟩
  simp only [Set.mem_singleton_iff] at hx hy ⊢
  subst hx; subst hy
  have h0 := hγ.2.2 t ht 0 ⟨le_rfl, zero_le_one⟩
  rw [hγ.1, dist_self, mul_zero] at h0
  exact dist_eq_zero.mp h0

theorem hasAsymptoticConeCompactDimLE_singleton :
    HasAsymptoticConeCompactDimLE ({0} : Set ℝ) 2 := by
  classical
  intro ω _ r star Z _ cls hcone K _
  have hsub : Subsingleton Z := by
    refine ⟨fun z₁ z₂ => ?_⟩
    obtain ⟨x₁, hx₁, rfl⟩ := hcone.2.2.2 z₁
    obtain ⟨x₂, hx₂, rfl⟩ := hcone.2.2.2 z₂
    have h0 : ∀ n : ℕ, (r n)⁻¹ * dist (x₁ n).1 (x₂ n).1 = 0 := fun n => by
      have h1 : (x₁ n).1 = 0 := (x₁ n).2
      have h2 : (x₂ n).1 = 0 := (x₂ n).2
      rw [h1, h2, dist_self, mul_zero]
    have htend := hcone.2.2.1 x₁ x₂ hx₁ hx₂
    simp_rw [h0] at htend
    have hdist0 : dist (cls x₁) (cls x₂) = 0 :=
      tendsto_nhds_unique htend tendsto_const_nhds
    exact dist_eq_zero.mp hdist0
  intro m U hU hcov
  by_cases hKne : Nonempty K
  · obtain ⟨k₀⟩ := hKne
    obtain ⟨i₀, hi₀⟩ := hcov k₀
    refine ⟨1, fun _ => U i₀, fun _ => hU i₀, fun x => ⟨0, ?_⟩, fun _ => ⟨i₀, Set.Subset.rfl⟩,
      fun x => ?_⟩
    · have : x = k₀ := Subtype.ext (Subsingleton.elim x.1 k₀.1)
      rw [this]; exact hi₀
    · exact le_trans (Finset.card_filter_le _ _) (by simp)
  · refine ⟨0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun x => absurd ⟨x⟩ hKne,
      fun j => Fin.elim0 j, fun x => absurd ⟨x⟩ hKne⟩

theorem localHausdorffTendsto_const {X : Type*} [MetricSpace X] (W : Set X) :
    LocalHausdorffTendsto (fun _ => W) W :=
  fun _ _ _ hε => ⟨0, fun _ _ _ _ => by simp [hε]⟩

end StrongTitsCAT0.NonVacuity
