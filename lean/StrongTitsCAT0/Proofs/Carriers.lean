-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Defs
public import StrongTitsCAT0.Proofs.Amenability
public import StrongTitsCAT0.Proofs.CAT0Basics
public import StrongTitsCAT0.Proofs.Centralizers

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Non-Cocompact Low-Rank Convex Carriers

Proves all results of Section 5 of the preprint:
- `lemma_5_1_local_hausdorff`: local Hausdorff limits `W_∞ = lim g_j(W)` inherit
  `HasAsymptoticConeCompactDimLE W_∞ 2` (from `[KL20, Rem. 4.3]`);
- `lemma_5_1_uniform_parallel_flats`: uniform separation bound `Λ_W < ∞` on parallel 2-flats
  across all local Hausdorff limits `W_∞` (from `[BH99, Thm. II.2.13-14]`, `[KL20]`, and
  `unit_cube3_not_dim2`);
- `lemma_5_2_properness_packing`: properness packing bound in a closed ball of `X` for
  pairwise 2-separated points (`Lemma 5.2` finiteness step);
- `lemma_5_3_carrier_fixed`: a finitely generated nonamenable subgroup `H ≤ Γ` preserving `W`
  and fixing `ξ ∈ ∂W` contains `F₂` (combining our proved `parallel_set_stabilization`,
  local Hausdorff compactness of `g_n • W`, relative parallel-set splitting via
  `bh99_line_parallel_split`, and `sta26_transverse_dim0_free`);
- `theorem_1_4_proof` (`thm:intro_carrier`) and `corollary_5_4_proof` (`cor:carrier_splitting`).
-/

@[expose] public section

namespace StrongTitsCAT0

/-! ### Lemma 5.1(1): Local Hausdorff Limits Preserve Asymptotic-Cone Compact Dimension -/

/-- Lemma 5.1(1) (part 1): If `g_j • W → W_∞` in the local
Hausdorff topology and `W` has asymptotic cones of compact topological dimension `≤ 2`, then
every asymptotic cone of `W_∞` also has compact topological dimension `≤ 2`. -/
theorem lemma_5_1_local_hausdorff {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] {hact : IsGeometricAction Γ X} {W : Set X}
    (hIn : CarrierExternalInputs Γ X hact W)
    (hW_ne : W.Nonempty) (hW_dim : HasAsymptoticConeCompactDimLE W 2)
    (g : ℕ → Γ) (W_inf : Set X)
    (hLH : LocalHausdorffTendsto (fun j => (fun x : X => g j • x) '' W) W_inf) :
    HasAsymptoticConeCompactDimLE W_inf 2 := by
  intro ω hω r star Z _ cls hcone K hK
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  -- By `[KL20, Rem. 4.3]`, `K` is an asymptotic subset of `W_∞`.
  have hK_Winf : IsAsymptoticSubset W_inf K :=
    hIn.kl20_cone_is_asymp_subset W_inf ω hω r star Z cls hcone K hK
  -- Show `K` is also an asymptotic subset of `W` by approximating finite subsets within distance `1`!
  have hK_W : IsAsymptoticSubset W K := by
    intro ε hε S
    let ε' : ℝ := min (ε / 2) (1 / 4)
    have hε'_pos : 0 < ε' := lt_min (by linarith) (by norm_num)
    -- Choose scale `r₀ ≥ max (1/ε) (4/ε)` so that `2 / r₀ < ε / 2`!
    let δ : ℝ := min (ε / 2) (ε / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    obtain ⟨r₀, φ, hr₀, hφWinf, hφdist⟩ := hK_Winf δ hδ_pos S
    have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by positivity) hr₀
    have hr₀_ge : 1 / ε ≤ r₀ := by
      have h1 : δ ≤ ε := le_trans (min_le_left _ _) (by linarith)
      have h2 : 1 / ε ≤ 1 / δ := one_div_le_one_div_of_le hδ_pos h1
      linarith
    -- Pick a ball containing `φ '' S`
    by_cases hSempty : S = ∅
    · refine ⟨max (1 / ε) 1, φ, le_max_left _ _, fun x hx => by simp [hSempty] at hx,
        fun x hx => by simp [hSempty] at hx⟩
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
      obtain ⟨x₀, hx₀⟩ := hSne
      let R : ℝ := S.sup' ⟨x₀, hx₀⟩ (fun x => dist (φ x₀) (φ x))
      have hR_in : ∀ x ∈ S, φ x ∈ Metric.closedBall (φ x₀) R := by
        intro x hx
        rw [Metric.mem_closedBall, dist_comm]
        exact Finset.le_sup' (fun y => dist (φ x₀) (φ y)) hx
      -- By local Hausdorff convergence on `closedBall (φ x₀) R`, choose `j` with error `< 1/2`!
      obtain ⟨N, hN⟩ := hLH (φ x₀) R (1 / 2) (by norm_num)
      have hclose : ∀ x ∈ S, Metric.infDist (φ x) ((fun z : X => g N • z) '' W) < 1 / 2 := by
        intro x hx
        have hinf0 : Metric.infDist (φ x) W_inf = 0 := Metric.infDist_zero_of_mem (hφWinf x hx)
        have hdiff := hN N le_rfl (φ x) (hR_in x hx)
        rw [hinf0, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hdiff
        exact hdiff
      -- For each `x ∈ S`, choose `y_x ∈ g N • W` within distance `1` of `φ x`, and pull back by `(g N)⁻¹`!
      have hex_y : ∀ x : K, ∃ w : X, (x ∈ S → w ∈ W ∧ dist (φ x) (g N • w) < 1) := by
        intro x
        by_cases hx : x ∈ S
        · have hne : ((fun z : X => g N • z) '' W).Nonempty := hW_ne.image _
          obtain ⟨z, hz, hdz⟩ := (Metric.infDist_lt_iff hne).mp (lt_trans (hclose x hx) (by norm_num : (1 : ℝ) / 2 < 1))
          rcases hz with ⟨w, hwW, rfl⟩
          exact ⟨w, fun _ => ⟨hwW, hdz⟩⟩
        · exact ⟨φ x, fun h => absurd h hx⟩
      choose ψ hψ using hex_y
      refine ⟨r₀, ψ, hr₀_ge, fun x hx => (hψ x hx).1, fun x hx y hy => ?_⟩
      have hdx : dist (φ x) (g N • ψ x) < 1 := (hψ x hx).2
      have hdy : dist (φ y) (g N • ψ y) < 1 := (hψ y hy).2
      have hpull : dist (ψ x) (ψ y) = dist (g N • ψ x) (g N • ψ y) :=
        ((hact.2.1 (g N)).dist_eq (ψ x) (ψ y)).symm
      have htri1 : dist (g N • ψ x) (g N • ψ y) ≤ dist (φ x) (φ y) + 2 := by
        have t1 := dist_triangle (g N • ψ x) (φ x) (g N • ψ y)
        have t2 := dist_triangle (φ x) (φ y) (g N • ψ y)
        rw [dist_comm (g N • ψ x) (φ x)] at t1
        linarith
      have htri2 : dist (φ x) (φ y) ≤ dist (g N • ψ x) (g N • ψ y) + 2 := by
        have t1 := dist_triangle (φ x) (g N • ψ x) (φ y)
        have t2 := dist_triangle (g N • ψ x) (g N • ψ y) (φ y)
        rw [dist_comm (g N • ψ y) (φ y)] at t2
        linarith
      have hdiff_d : |dist (ψ x) (ψ y) - dist (φ x) (φ y)| ≤ 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have h2r : r₀⁻¹ * 2 ≤ ε / 2 := by
        have hδ_le : δ ≤ ε / 4 := min_le_right _ _
        have hr4 : 4 / ε ≤ r₀ := by
          have : 4 / ε = 1 / (ε / 4) := by field_simp
          rw [this]
          exact le_trans (one_div_le_one_div_of_le hδ_pos hδ_le) hr₀
        have : 2 ≤ r₀ * (ε / 2) := by
          have h1 := mul_le_mul_of_nonneg_right hr4 (show 0 ≤ ε / 2 by linarith)
          have h2 : (4 / ε) * (ε / 2) = 2 := by field_simp; ring
          linarith
        rw [inv_mul_le_iff₀ hr₀_pos]
        exact this
      have hφ_err := hφdist x hx y hy
      have hδ_le2 : δ ≤ ε / 2 := min_le_left _ _
      have hscale : |r₀⁻¹ * dist (ψ x) (ψ y) - r₀⁻¹ * dist (φ x) (φ y)| ≤ ε / 2 := by
        rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr₀_pos)]
        exact le_trans (mul_le_mul_of_nonneg_left hdiff_d (inv_pos.mpr hr₀_pos).le) h2r
      have htri_abs : |r₀⁻¹ * dist (ψ x) (ψ y) - dist x y| ≤
          |r₀⁻¹ * dist (ψ x) (ψ y) - r₀⁻¹ * dist (φ x) (φ y)| +
          |r₀⁻¹ * dist (φ x) (φ y) - dist x y| := by
        have := abs_add_le (r₀⁻¹ * dist (ψ x) (ψ y) - r₀⁻¹ * dist (φ x) (φ y))
          (r₀⁻¹ * dist (φ x) (φ y) - dist x y)
        simpa using this
      linarith
  exact hIn.kl20_dim_of_asymp_subset W 2 K hK_W hW_dim

/-! ### Lemma 5.1(4): Uniform Separation Bound `Λ_W` on Parallel 2-Flats -/

/-- Lemma 5.1(4) (part 4): There exists a uniform constant
`Λ_W ≥ 0` bounding `infDist (f₁ 0) (range f₂)` for all parallel 2-flats `f₁, f₂` in any local
Hausdorff limit `W_∞ = lim g_j(W)`. -/
theorem lemma_5_1_uniform_parallel_flats {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] {hact : IsGeometricAction Γ X} {W : Set X}
    (hW_ne : W.Nonempty) (hW_dim : HasAsymptoticConeCompactDimLE W 2)
    (hIn : CarrierExternalInputs Γ X hact W) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (g : ℕ → Γ) (W_inf : Set X),
      IsClosedConvex W_inf → W_inf.Nonempty →
      LocalHausdorffTendsto (fun j => (fun x : X => g j • x) '' W) W_inf →
      ∀ (f₁ f₂ : EuclideanSpace ℝ (Fin 2) → X), IsFlat 2 f₁ → IsFlat 2 f₂ →
        Set.range f₁ ⊆ W_inf → Set.range f₂ ⊆ W_inf →
        (∃ C : ℝ, ∀ u, dist (f₁ u) (f₂ u) ≤ C) →
        Metric.infDist (f₁ 0) (Set.range f₂) ≤ Λ := by
  by_contra hno
  push Not at hno
  -- Show the unit 3-cube `Cube3` is an asymptotic subset of `W`, contradicting `unit_cube3_not_dim2`!
  let Cube3 : Set (EuclideanSpace ℝ (Fin 3)) :=
    {v | ∀ i : Fin 3, v i ∈ Set.Icc (0 : ℝ) 1}
  have hCube3_comp : IsCompact Cube3 := by
    have hclosed : IsClosed Cube3 := by
      have heq : Cube3 = ⋂ i : Fin 3, {v : EuclideanSpace ℝ (Fin 3) | v i ∈ Set.Icc (0 : ℝ) 1} := by
        ext v; simp [Cube3]
      rw [heq]
      exact isClosed_iInter fun i => isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
    have hbdd : Bornology.IsBounded Cube3 := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨3, fun v hv => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖v‖ ^ 2 = ∑ i : Fin 3, ‖v i‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : Fin 3, ‖v i‖ ^ 2 ≤ 3 := by
        calc ∑ i : Fin 3, ‖v i‖ ^ 2
            ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
              have habs : ‖v i‖ ≤ 1 := by
                rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hv i).1], (hv i).2⟩
              nlinarith [norm_nonneg (v i)]
          _ = 3 := by norm_num
      nlinarith [norm_nonneg v]
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have : CompactSpace Cube3 := isCompact_iff_compactSpace.mp hCube3_comp
  have hCube3_asymp : IsAsymptoticSubset W Cube3 := by
    intro ε hε S
    let M : ℝ := max (1 / ε) (4 / ε + 1)
    have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    obtain ⟨g, W_inf, hconv, hne, hLH, f₁, f₂, hf₁, hf₂, hr₁, hr₂, hpar, hgt⟩ := hno M hM_nn
    obtain ⟨e, he⟩ := hIn.bh99_flat_strip_2 W_inf hconv f₁ f₂ hf₁ hf₂ hr₁ hr₂ hpar
    let D : ℝ := Metric.infDist (f₁ 0) (Set.range f₂)
    -- Embed `[0, 1]³` scaled by `M` into `[0, D]³ ⊆ W_inf` via `u ↦ e (M • u.1)`!
    have he_in : ∀ u : Cube3, e (M • u.1) ∈ W_inf := fun u =>
      (he (M • u.1) (M • u.1)
        (fun i => ⟨mul_nonneg hM_nn (u.2 i).1,
          le_trans (mul_le_of_le_one_right hM_nn (u.2 i).2) hgt.le⟩)
        (fun i => ⟨mul_nonneg hM_nn (u.2 i).1,
          le_trans (mul_le_of_le_one_right hM_nn (u.2 i).2) hgt.le⟩)).1
    have he_dist : ∀ u v : Cube3, dist (e (M • u.1)) (e (M • v.1)) = M * dist u v := by
      intro u v
      have h1 := (he (M • u.1) (M • v.1)
        (fun i => ⟨mul_nonneg hM_nn (u.2 i).1,
          le_trans (mul_le_of_le_one_right hM_nn (u.2 i).2) hgt.le⟩)
        (fun i => ⟨mul_nonneg hM_nn (v.2 i).1,
          le_trans (mul_le_of_le_one_right hM_nn (v.2 i).2) hgt.le⟩)).2
      rw [h1, dist_smul₀, Real.norm_of_nonneg hM_nn]
      rfl
    -- Approximate the finite subset `{e (M • u.1) | u ∈ S} ⊆ W_inf` within distance `1` in `g N • W`!
    by_cases hSempty : S = ∅
    · obtain ⟨w₀, hw₀⟩ := hW_ne
      exact ⟨M, fun _ => w₀, le_max_left _ _, fun x hx => by simp [hSempty] at hx,
        fun x hx => by simp [hSempty] at hx⟩
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
      obtain ⟨x₀, hx₀⟩ := hSne
      let R : ℝ := S.sup' ⟨x₀, hx₀⟩ (fun u => dist (e (M • x₀.1)) (e (M • u.1)))
      obtain ⟨N, hN⟩ := hLH (e (M • x₀.1)) R (1 / 2) (by norm_num)
      have hex_w : ∀ u : Cube3, ∃ w : X, (u ∈ S → w ∈ W ∧ dist (e (M • u.1)) (g N • w) < 1) := by
        intro u
        by_cases hu : u ∈ S
        · have hR_in : e (M • u.1) ∈ Metric.closedBall (e (M • x₀.1)) R := by
            rw [Metric.mem_closedBall, dist_comm]
            exact Finset.le_sup' (fun y => dist (e (M • x₀.1)) (e (M • y.1))) hu
          have hdiff := hN N le_rfl (e (M • u.1)) hR_in
          rw [Metric.infDist_zero_of_mem (he_in u), sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hdiff
          have hne_img : ((fun z : X => g N • z) '' W).Nonempty := hW_ne.image _
          obtain ⟨z, ⟨w, hwW, rfl⟩, hdz⟩ :=
            (Metric.infDist_lt_iff hne_img).mp (lt_trans hdiff (by norm_num : (1 : ℝ) / 2 < 1))
          exact ⟨w, fun _ => ⟨hwW, hdz⟩⟩
        · obtain ⟨w₀, _⟩ := hW_ne; exact ⟨w₀, fun h => absurd h hu⟩
      choose ψ hψ using hex_w
      refine ⟨M, ψ, le_max_left _ _, fun u hu => (hψ u hu).1, fun u hu v hv => ?_⟩
      have hdu : dist (e (M • u.1)) (g N • ψ u) < 1 := (hψ u hu).2
      have hdv : dist (e (M • v.1)) (g N • ψ v) < 1 := (hψ v hv).2
      have hpull : dist (ψ u) (ψ v) = dist (g N • ψ u) (g N • ψ v) :=
        ((hact.2.1 (g N)).dist_eq (ψ u) (ψ v)).symm
      have htri1 : dist (g N • ψ u) (g N • ψ v) ≤ M * dist u v + 2 := by
        have t1 := dist_triangle (g N • ψ u) (e (M • u.1)) (g N • ψ v)
        have t2 := dist_triangle (e (M • u.1)) (e (M • v.1)) (g N • ψ v)
        rw [dist_comm (g N • ψ u) (e (M • u.1))] at t1
        rw [he_dist u v] at t2
        linarith
      have htri2 : M * dist u v ≤ dist (g N • ψ u) (g N • ψ v) + 2 := by
        have t1 := dist_triangle (e (M • u.1)) (g N • ψ u) (e (M • v.1))
        have t2 := dist_triangle (g N • ψ u) (g N • ψ v) (e (M • v.1))
        rw [dist_comm (g N • ψ v) (e (M • v.1))] at t2
        rw [he_dist u v] at t1
        linarith
      have hdiff : |dist (ψ u) (ψ v) - M * dist u v| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hreq : M⁻¹ * dist (ψ u) (ψ v) - dist u v = M⁻¹ * (dist (ψ u) (ψ v) - M * dist u v) := by
        field_simp [hM_pos.ne']
      rw [hreq, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
      have h2M : M⁻¹ * 2 < ε := by
        rw [inv_mul_lt_iff₀ hM_pos]
        have hM4 : 4 / ε + 1 ≤ M := le_max_right _ _
        have h1 : (4 / ε + 1) * ε = 4 + ε := by field_simp
        nlinarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdiff (inv_pos.mpr hM_pos).le) h2M
  exact hIn.unit_cube3_not_dim2 (hIn.kl20_dim_of_asymp_subset W 2 Cube3 hCube3_asymp hW_dim)

/-! ### Helper: `ProdL2` Metric Product, Covering Dimension Transfer, and Lemmas 5.1(2),(3) + 5.2 -/

/-- The `ℓ²` product metric space on `A × B`, with `dist (a₁, b₁) (a₂, b₂) = √(d(a₁, a₂)² + d(b₁, b₂)²)`. -/
@[ext]
structure ProdL2 (A B : Type*) where
  fst : A
  snd : B

lemma sqrt_sq_add_sq_triangle {a₁ b₁ a₂ b₂ : ℝ} (_ha₁ : 0 ≤ a₁) (_hb₁ : 0 ≤ b₁)
    (_ha₂ : 0 ≤ a₂) (_hb₂ : 0 ≤ b₂) :
    Real.sqrt ((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) ≤
      Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
  have h1 : 0 ≤ a₁ ^ 2 + b₁ ^ 2 := by positivity
  have h2 : 0 ≤ a₂ ^ 2 + b₂ ^ 2 := by positivity
  have hcs_sq : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
  have hcs : a₁ * a₂ + b₁ * b₂ ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
    have hsq : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]; exact hcs_sq
    nlinarith [mul_nonneg (Real.sqrt_nonneg (a₁ ^ 2 + b₁ ^ 2)) (Real.sqrt_nonneg (a₂ ^ 2 + b₂ ^ 2))]
  have hsq_le : (a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2 ≤
      (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) ^ 2 := by
    have hsq1 := Real.sq_sqrt h1
    have hsq2 := Real.sq_sqrt h2
    nlinarith
  have hnn : 0 ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by positivity
  exact Real.sqrt_le_iff.mpr ⟨hnn, hsq_le⟩

lemma abs_sqrt_sq_add_sub_le {a b b' : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ b') :
    |Real.sqrt (a ^ 2 + b' ^ 2) - Real.sqrt (a ^ 2 + b ^ 2)| ≤ |b' - b| := by
  have h1 : 0 ≤ a ^ 2 + b' ^ 2 := by positivity
  have h2 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have hs1 : b' ≤ Real.sqrt (a ^ 2 + b' ^ 2) :=
    le_trans (by rw [Real.sqrt_sq hb']) (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a]))
  have hs2 : b ≤ Real.sqrt (a ^ 2 + b ^ 2) :=
    le_trans (by rw [Real.sqrt_sq hb]) (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a]))
  have hdiff : (Real.sqrt (a ^ 2 + b' ^ 2) - Real.sqrt (a ^ 2 + b ^ 2)) *
      (Real.sqrt (a ^ 2 + b' ^ 2) + Real.sqrt (a ^ 2 + b ^ 2)) = (b' - b) * (b' + b) := by
    have hsq1 := Real.sq_sqrt h1
    have hsq2 := Real.sq_sqrt h2
    nlinarith
  by_cases hsum0 : Real.sqrt (a ^ 2 + b' ^ 2) + Real.sqrt (a ^ 2 + b ^ 2) = 0
  · have hz1 : Real.sqrt (a ^ 2 + b' ^ 2) = 0 := by
      linarith [Real.sqrt_nonneg (a ^ 2 + b' ^ 2), Real.sqrt_nonneg (a ^ 2 + b ^ 2)]
    have hz2 : Real.sqrt (a ^ 2 + b ^ 2) = 0 := by linarith
    rw [hz1, hz2, sub_self, abs_zero]; exact abs_nonneg _
  · have hpos : 0 < Real.sqrt (a ^ 2 + b' ^ 2) + Real.sqrt (a ^ 2 + b ^ 2) :=
      lt_of_le_of_ne (by positivity) (Ne.symm hsum0)
    have hmul_le : |Real.sqrt (a ^ 2 + b' ^ 2) - Real.sqrt (a ^ 2 + b ^ 2)| *
        (Real.sqrt (a ^ 2 + b' ^ 2) + Real.sqrt (a ^ 2 + b ^ 2)) ≤
        |b' - b| * (Real.sqrt (a ^ 2 + b' ^ 2) + Real.sqrt (a ^ 2 + b ^ 2)) := by
      rw [← abs_of_pos hpos, ← abs_mul, hdiff, abs_mul, abs_of_nonneg (show 0 ≤ b' + b by linarith), abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    exact le_of_mul_le_mul_right hmul_le hpos

noncomputable instance {A B : Type*} [MetricSpace A] [MetricSpace B] : MetricSpace (ProdL2 A B) where
  dist p q := Real.sqrt (dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2)
  dist_self p := by simp
  dist_comm p q := by rw [dist_comm p.fst q.fst, dist_comm p.snd q.snd]
  dist_triangle p q r := by
    have h1 : dist p.fst r.fst ≤ dist p.fst q.fst + dist q.fst r.fst := dist_triangle _ _ _
    have h2 : dist p.snd r.snd ≤ dist p.snd q.snd + dist q.snd r.snd := dist_triangle _ _ _
    have hsq : dist p.fst r.fst ^ 2 + dist p.snd r.snd ^ 2 ≤
        (dist p.fst q.fst + dist q.fst r.fst) ^ 2 + (dist p.snd q.snd + dist q.snd r.snd) ^ 2 := by
      nlinarith [dist_nonneg (x := p.fst) (y := r.fst), dist_nonneg (x := p.snd) (y := r.snd)]
    exact le_trans (Real.sqrt_le_sqrt hsq)
      (sqrt_sq_add_sq_triangle dist_nonneg dist_nonneg dist_nonneg dist_nonneg)
  eq_of_dist_eq_zero {p q} h := by
    have h0 : dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 = 0 := by
      have := congrArg (· ^ 2) h
      rw [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
      exact this
    have hf : dist p.fst q.fst = 0 := by
      nlinarith [sq_nonneg (dist p.fst q.fst), sq_nonneg (dist p.snd q.snd), dist_nonneg (x := p.fst) (y := q.fst)]
    have hs : dist p.snd q.snd = 0 := by
      nlinarith [sq_nonneg (dist p.fst q.fst), sq_nonneg (dist p.snd q.snd), dist_nonneg (x := p.snd) (y := q.snd)]
    exact ProdL2.ext (dist_eq_zero.mp hf) (dist_eq_zero.mp hs)

/-- `ProdL2 A B` is canonically homeomorphic (in fact bi-Lipschitz) to `A × B`. -/
noncomputable def homeomorphProdL2 (A B : Type*) [MetricSpace A] [MetricSpace B] :
    ProdL2 A B ≃ₜ A × B where
  toFun p := (p.fst, p.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine (LipschitzWith.mk_one fun p q => ?_).continuous
    rw [Prod.dist_eq]
    have h1 : dist p.fst q.fst ≤ Real.sqrt (dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2) :=
      le_trans (by rw [Real.sqrt_sq (dist_nonneg (x := p.fst) (y := q.fst))])
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (dist p.snd q.snd)]))
    have h2 : dist p.snd q.snd ≤ Real.sqrt (dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2) :=
      le_trans (by rw [Real.sqrt_sq (dist_nonneg (x := p.snd) (y := q.snd))])
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (dist p.fst q.fst)]))
    exact max_le h1 h2
  continuous_invFun := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => ?_).continuous
    change Real.sqrt (dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2) ≤ 2 * max (dist p.1 q.1) (dist p.2 q.2)
    have h1 : dist p.1 q.1 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_left _ _
    have h2 : dist p.2 q.2 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_right _ _
    have hm : 0 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_trans dist_nonneg h1
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [dist_nonneg (x := p.1) (y := q.1), dist_nonneg (x := p.2) (y := q.2)]⟩

/-- Covering dimension is a topological invariant (preserved by homeomorphisms). -/
lemma hasCoveringDimLE_of_homeomorph {K₁ K₂ : Type*} [TopologicalSpace K₁] [TopologicalSpace K₂]
    (e : K₁ ≃ₜ K₂) {d : ℕ} (h : HasCoveringDimLE K₁ d) : HasCoveringDimLE K₂ d := by
  intro m U hU_open hU_cov
  obtain ⟨n, V, hV_open, hV_cov, hV_ref, hV_ord⟩ :=
    h m (fun i => e ⁻¹' U i) (fun i => (hU_open i).preimage e.continuous)
      (fun x => by obtain ⟨i, hi⟩ := hU_cov (e x); exact ⟨i, hi⟩)
  refine ⟨n, fun j => e.symm ⁻¹' V j, fun j => (hV_open j).preimage e.symm.continuous,
    fun y => by obtain ⟨j, hj⟩ := hV_cov (e.symm y); exact ⟨j, hj⟩,
    fun j => by
      obtain ⟨i, hi⟩ := hV_ref j
      refine ⟨i, fun y hy => ?_⟩
      have := hi hy
      simpa using this,
    fun y => by
      classical
      have hcard := hV_ord (e.symm y)
      convert hcard using 2
      ext j
      simp⟩

/-- If `e : ℝ^k × W₂ → W_amb` is an isometric `ℓ²`-product embedding and `K₀` is an asymptotic
subset of `W₂`, then `ProdL2 [0, 1]^k K₀` is an asymptotic subset of `W_amb`. -/
lemma prod_asymp_subset_of_embed {X : Type*} [MetricSpace X] (k : ℕ)
    (W₂ W_amb : Set X) (hW₂_ne : W₂.Nonempty)
    (e : EuclideanSpace ℝ (Fin k) → W₂ → X)
    (he_in : ∀ u (y : W₂), e u y ∈ W_amb)
    (he_dist_sq : ∀ u v (x y : W₂), dist (e u x) (e v y) ^ 2 = dist u v ^ 2 + dist x.1 y.1 ^ 2)
    (K₀ : Type*) [MetricSpace K₀] (hK₀ : IsAsymptoticSubset W₂ K₀) :
    IsAsymptoticSubset W_amb
      (ProdL2 {v : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, v i ∈ Set.Icc (0 : ℝ) 1} K₀) := by
  classical
  intro ε hε S
  obtain ⟨w₀, hw₀⟩ := hW₂_ne
  obtain ⟨r, φ, hr, hφW₂, hφdist⟩ := hK₀ ε hε (S.image ProdL2.snd)
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  let ψ : ProdL2 {v : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, v i ∈ Set.Icc (0 : ℝ) 1} K₀ → X :=
    fun p => if h : φ p.snd ∈ W₂ then e (r • p.fst.1) ⟨φ p.snd, h⟩ else e 0 ⟨w₀, hw₀⟩
  refine ⟨r, ψ, hr, fun p hp => ?_, fun p hp q hq => ?_⟩
  · have hp2 : φ p.snd ∈ W₂ := hφW₂ p.snd (Finset.mem_image_of_mem _ hp)
    dsimp only [ψ]
    rw [dite_eq_left hp2]
    exact he_in _ _
  · have hp2 : φ p.snd ∈ W₂ := hφW₂ p.snd (Finset.mem_image_of_mem _ hp)
    have hq2 : φ q.snd ∈ W₂ := hφW₂ q.snd (Finset.mem_image_of_mem _ hq)
    dsimp only [ψ]
    rw [dite_eq_left hp2, dite_eq_left hq2]
    have hdist_sq : dist (e (r • p.fst.1) ⟨φ p.snd, hp2⟩) (e (r • q.fst.1) ⟨φ q.snd, hq2⟩) ^ 2 =
        (r * dist p.fst q.fst) ^ 2 + dist (φ p.snd) (φ q.snd) ^ 2 := by
      rw [he_dist_sq, dist_smul₀, Real.norm_of_nonneg hr_pos.le]
      rfl
    have hdist_e : dist (e (r • p.fst.1) ⟨φ p.snd, hp2⟩) (e (r • q.fst.1) ⟨φ q.snd, hq2⟩) =
        Real.sqrt ((r * dist p.fst q.fst) ^ 2 + dist (φ p.snd) (φ q.snd) ^ 2) := by
      rw [← hdist_sq, Real.sqrt_sq dist_nonneg]
    have hrescaled : r⁻¹ * dist (e (r • p.fst.1) ⟨φ p.snd, hp2⟩) (e (r • q.fst.1) ⟨φ q.snd, hq2⟩) =
        Real.sqrt (dist p.fst q.fst ^ 2 + (r⁻¹ * dist (φ p.snd) (φ q.snd)) ^ 2) := by
      rw [hdist_e, ← Real.sqrt_sq (inv_pos.mpr hr_pos).le, ← Real.sqrt_mul (sq_nonneg r⁻¹)]
      congr 1
      have hmul_inv : r⁻¹ ^ 2 * (r * dist p.fst q.fst) ^ 2 = dist p.fst q.fst ^ 2 := by
        rw [← mul_pow, inv_mul_cancel_left₀ hr_pos.ne']
      rw [mul_add, hmul_inv, ← mul_pow, Real.sqrt_sq (inv_pos.mpr hr_pos).le]
    rw [hrescaled]
    have hle := abs_sqrt_sq_add_sub_le (a := dist p.fst q.fst) (b := dist p.snd q.snd)
      (b' := r⁻¹ * dist (φ p.snd) (φ q.snd)) dist_nonneg (mul_nonneg (inv_pos.mpr hr_pos).le dist_nonneg)
    have hlt := hφdist p.snd (Finset.mem_image_of_mem _ hp) q.snd (Finset.mem_image_of_mem _ hq)
    exact lt_of_le_of_lt hle hlt

/-- Lemma 5.1(2) (part 2): For every local Hausdorff limit
`W_∞ = lim g_j(W)`, any compact metric space `K` whose product collar `[0, 1] × K` is an
asymptotic subset of `W_∞` has covering dimension `≤ 1`. -/
theorem lemma_5_1_tits_dim {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] {hact : IsGeometricAction Γ X} {W : Set X}
    (hW_ne : W.Nonempty) (hW_dim : HasAsymptoticConeCompactDimLE W 2)
    (hIn : CarrierExternalInputs Γ X hact W)
    (g : ℕ → Γ) (W_inf : Set X)
    (_hconv : IsClosedConvex W_inf) (_hne : W_inf.Nonempty)
    (hLH : LocalHausdorffTendsto (fun j => (fun x : X => g j • x) '' W) W_inf)
    (K : Type) [MetricSpace K] [CompactSpace K]
    (hcollar : IsAsymptoticSubset W_inf
      ({v : EuclideanSpace ℝ (Fin 1) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} × K)) :
    HasCoveringDimLE K 1 := by
  by_cases hKne : Nonempty K
  · have hWinf_dim : HasAsymptoticConeCompactDimLE W_inf 2 :=
      lemma_5_1_local_hausdorff hIn hW_ne hW_dim g W_inf hLH
    have hCube1_comp : IsCompact {v : EuclideanSpace ℝ (Fin 1) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} := by
      have hclosed : IsClosed {v : EuclideanSpace ℝ (Fin 1) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} := by
        have heq : {v : EuclideanSpace ℝ (Fin 1) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} =
            ⋂ i : Fin 1, {v : EuclideanSpace ℝ (Fin 1) | v i ∈ Set.Icc (0 : ℝ) 1} := by
          ext v; simp
        rw [heq]
        exact isClosed_iInter fun i => isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
      have hbdd : Bornology.IsBounded {v : EuclideanSpace ℝ (Fin 1) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} := by
        rw [Metric.isBounded_iff_subset_closedBall 0]
        refine ⟨1, fun v hv => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖v‖ ^ 2 = ∑ i : Fin 1, ‖v i‖ ^ 2 := EuclideanSpace.norm_sq_eq v
        have h0 := hv 0
        have habs : ‖v 0‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [h0.1], h0.2⟩
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsq
        nlinarith [norm_nonneg v, norm_nonneg (v 0)]
      exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
    have : CompactSpace {v : EuclideanSpace ℝ (Fin 1) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} :=
      isCompact_iff_compactSpace.mp hCube1_comp
    have hdim2 : HasCoveringDimLE
        ({v : EuclideanSpace ℝ (Fin 1) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} × K) 2 :=
      hIn.kl20_dim_of_asymp_subset W_inf 2 _ hcollar hWinf_dim
    simpa using hIn.hurewicz_prod 1 2 K (by norm_num) hdim2
  · intro m U _ _
    refine ⟨0, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      fun x => absurd ⟨x⟩ hKne, fun j => Fin.elim0 j, fun x => absurd ⟨x⟩ hKne⟩

/-- Lemma 5.1(3) (part 3): Every compact metric space `K`
covered by two closed asymptotic subsets `A, B` of `W` (representing the Reshetnyak double
`W⁻ ∪_F W⁺`) has covering dimension `≤ 2`. -/
theorem lemma_5_1_double_dim {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] {hact : IsGeometricAction Γ X} {W : Set X}
    (hW_dim : HasAsymptoticConeCompactDimLE W 2)
    (hIn : CarrierExternalInputs Γ X hact W)
    (K : Type) [MetricSpace K] [CompactSpace K] (A B : Set K)
    (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = Set.univ)
    (hA_as : IsAsymptoticSubset W A) (hB_as : IsAsymptoticSubset W B) :
    HasCoveringDimLE K 2 := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
  exact hIn.finite_closed_sum K A B 2 hA hB hAB
    (hIn.kl20_dim_of_asymp_subset W 2 A hA_as hW_dim)
    (hIn.kl20_dim_of_asymp_subset W 2 B hB_as hW_dim)

/-- Lemma 5.2 (`lem:carrier_period` properness packing bound): In a proper metric space `X`,
every closed ball `Metric.closedBall x₀ R` admits a uniform upper bound `N` on the cardinality
of any pairwise `2`-separated finite subset. -/
theorem lemma_5_2_properness_packing {X : Type*} [MetricSpace X] [ProperSpace X]
    (x₀ : X) (R : ℝ) :
    ∃ N : ℕ, ∀ (S : Finset X),
      (∀ x ∈ S, x ∈ Metric.closedBall x₀ R) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 ≤ dist x y) →
      S.card ≤ N := by
  classical
  have hcov : Metric.closedBall x₀ R ⊆ ⋃ y : X, Metric.ball y 1 := fun z _ =>
    Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨F, hF⟩ := (isCompact_closedBall x₀ R).elim_finite_subcover
    (fun y : X => Metric.ball y 1) (fun _ => Metric.isOpen_ball) hcov
  refine ⟨F.card, fun S hS_ball hS_sep => ?_⟩
  have hex : ∀ x : X, x ∈ S → ∃ y ∈ F, x ∈ Metric.ball y 1 := fun x hx => by
    rcases Set.mem_iUnion₂.mp (hF (hS_ball x hx)) with ⟨y, hyF, hxy⟩
    exact ⟨y, hyF, hxy⟩
  choose f hf using hex
  refine Finset.card_le_card_of_injOn (fun x => if h : x ∈ S then f x h else x₀) ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe] at hx ⊢
    simp only [hx, ↓reduceDIte]
    exact (hf x hx).1
  · intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    dsimp only at hxy
    simp only [hx, hy, ↓reduceDIte] at hxy
    by_contra hne
    have hd_sep : 2 ≤ dist x y := hS_sep x hx y hy hne
    have hdx : dist x (f x hx) < 1 := Metric.mem_ball.mp (hf x hx).2
    have hdy : dist y (f y hy) < 1 := Metric.mem_ball.mp (hf y hy).2
    rw [← hxy, dist_comm] at hdy
    linarith [dist_triangle x (f x hx) y]

/-! ### Local Hausdorff Subsequence Compactness + Lemma 5.3 + Theorem 1.4 + Corollary 5.4 -/

/-- Arzelà–Ascoli local Hausdorff compactness in a proper CAT(0) space: if a sequence of
closed convex sets `g_n • W` contains points `x_n ∈ g_n • W` staying in a bounded ball, then
along a subsequence `g_{φ n} • W` converges in the local Hausdorff topology to a nonempty
closed convex limit `W_∞` (preserving any subgroup `H'` that preserves every `g_n • W` and
containing the limit of any convergent sequence `y_n ∈ g_n • W`). -/
theorem local_hausdorff_subseq_of_bounded {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (W : Set X) (hW_conv : IsClosedConvex W)
    (g : ℕ → Γ) (x : ℕ → X) (hxW : ∀ n : ℕ, x n ∈ (fun z : X => g n • z) '' W)
    (hxbdd : ∃ (p : X) (R : ℝ), ∀ n : ℕ, dist p (x n) ≤ R) :
    ∃ (φ : ℕ → ℕ) (W_inf : Set X),
      StrictMono φ ∧ IsClosedConvex W_inf ∧ W_inf.Nonempty ∧
      LocalHausdorffTendsto (fun n => (fun z : X => g (φ n) • z) '' W) W_inf := by
  obtain ⟨p, R, hR⟩ := hxbdd
  let A : ℕ → Set X := fun n => (fun z : X => g n • z) '' W
  let f : ℕ → X → ℝ := fun n z => Metric.infDist z (A n)
  have hA_ne : ∀ n : ℕ, (A n).Nonempty := fun n => ⟨x n, hxW n⟩
  have hA_closed : ∀ n : ℕ, IsClosed (A n) := by
    intro n
    have heq : A n = (fun z : X => (g n)⁻¹ • z) ⁻¹' W := by
      ext z
      simp only [A, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [inv_smul_smul]
        exact hw
      · intro hz
        exact ⟨(g n)⁻¹ • z, hz, smul_inv_smul (g n) z⟩
    rw [heq]
    exact hW_conv.1.preimage (hact.2.1 (g n)⁻¹).continuous
  have hf_nn : ∀ (n : ℕ) (z : X), 0 ≤ f n z := fun _ _ => Metric.infDist_nonneg
  have hf_ub : ∀ (n : ℕ) (z : X), f n z ≤ dist z p + R := by
    intro n z
    have h1 : f n z ≤ dist z (x n) := Metric.infDist_le_dist_of_mem (hxW n)
    have h2 : dist z (x n) ≤ dist z p + dist p (x n) := dist_triangle z p (x n)
    have h3 : dist p (x n) ≤ R := hR n
    linarith
  have hf_lip : ∀ (n : ℕ) (z₁ z₂ : X), |f n z₁ - f n z₂| ≤ dist z₁ z₂ := by
    intro n z₁ z₂
    have h1 : f n z₁ ≤ f n z₂ + dist z₁ z₂ := Metric.infDist_le_infDist_add_dist
    have h2 : f n z₂ ≤ f n z₁ + dist z₂ z₁ := Metric.infDist_le_infDist_add_dist
    rw [dist_comm] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Separability of proper `X` and Tychonoff sequential compactness on `ℕ → ℝ`
  let q : ℕ → X := TopologicalSpace.denseSeq X
  have hq_dense : DenseRange q := TopologicalSpace.denseRange_denseSeq X
  let K_pi : Set (ℕ → ℝ) :=
    {u : ℕ → ℝ | ∀ k : ℕ, u k ∈ Metric.closedBall (0 : ℝ) (dist (q k) p + R)}
  have hK_pi_comp : IsCompact K_pi :=
    isCompact_pi_infinite fun k => isCompact_closedBall (0 : ℝ) (dist (q k) p + R)
  have h_in_K_pi : ∀ n : ℕ, (fun k : ℕ => f n (q k)) ∈ K_pi := by
    intro n k
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (hf_nn n (q k))]
    exact hf_ub n (q k)
  obtain ⟨L, _, φ, hφ_mono, hφ_tendsto⟩ := hK_pi_comp.tendsto_subseq h_in_K_pi
  have hL_conv : ∀ k : ℕ, Filter.Tendsto (fun n : ℕ => f (φ n) (q k)) Filter.atTop (nhds (L k)) :=
    tendsto_pi_nhds.mp hφ_tendsto
  -- Pointwise convergence everywhere on `X` via `1`-Lipschitz equicontinuity
  have hex_lim : ∀ z : X, ∃ l : ℝ, Filter.Tendsto (fun n : ℕ => f (φ n) z) Filter.atTop (nhds l) := by
    intro z
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr ?_)
    intro ε hε
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hq_dense z (ε / 4) (by linarith)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hL_conv k) (ε / 4) (by linarith)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm_qk : dist (f (φ m) z) (f (φ m) (q k)) ≤ dist z (q k) := by
      rw [Real.dist_eq]; exact hf_lip (φ m) z (q k)
    have hn_qk : dist (f (φ n) z) (f (φ n) (q k)) ≤ dist z (q k) := by
      rw [Real.dist_eq]; exact hf_lip (φ n) z (q k)
    have hm_L : dist (f (φ m) (q k)) (L k) < ε / 4 := hN m hm
    have hn_L : dist (f (φ n) (q k)) (L k) < ε / 4 := hN n hn
    have htri1 := dist_triangle (f (φ m) z) (f (φ m) (q k)) (f (φ n) z)
    have htri2 := dist_triangle (f (φ m) (q k)) (L k) (f (φ n) z)
    have htri3 := dist_triangle (L k) (f (φ n) (q k)) (f (φ n) z)
    rw [dist_comm (L k) (f (φ n) (q k)), dist_comm (f (φ n) (q k)) (f (φ n) z)] at htri3
    linarith
  choose f_inf hf_inf using hex_lim
  have hf_inf_nn : ∀ z : X, 0 ≤ f_inf z := by
    intro z
    by_contra hlt
    push Not at hlt
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hf_inf z) (-f_inf z / 2) (by linarith)
    have h1 := hN N le_rfl
    rw [Real.dist_eq] at h1
    have h2 := le_abs_self (f (φ N) z - f_inf z)
    have h3 := hf_nn (φ N) z
    linarith
  have hf_inf_lip : ∀ z₁ z₂ : X, |f_inf z₁ - f_inf z₂| ≤ dist z₁ z₂ := by
    intro z₁ z₂
    rw [← Real.dist_eq]
    by_contra hgt
    push Not at hgt
    let ε : ℝ := (dist (f_inf z₁) (f_inf z₂) - dist z₁ z₂) / 3
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hf_inf z₁) ε hε
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hf_inf z₂) ε hε
    let N : ℕ := max N₁ N₂
    have hd1 : dist (f (φ N) z₁) (f_inf z₁) < ε := hN₁ N (le_max_left _ _)
    have hd2 : dist (f (φ N) z₂) (f_inf z₂) < ε := hN₂ N (le_max_right _ _)
    have hd12 : dist (f (φ N) z₁) (f (φ N) z₂) ≤ dist z₁ z₂ := by
      rw [Real.dist_eq]; exact hf_lip (φ N) z₁ z₂
    have htri1 := dist_triangle (f_inf z₁) (f (φ N) z₁) (f_inf z₂)
    have htri2 := dist_triangle (f (φ N) z₁) (f (φ N) z₂) (f_inf z₂)
    rw [dist_comm (f_inf z₁) (f (φ N) z₁)] at htri1
    dsimp only [ε] at hd1 hd2
    linarith
  have hf_inf_cont : Continuous f_inf :=
    (LipschitzWith.mk_one fun z₁ z₂ => by
      rw [Real.dist_eq]; exact hf_inf_lip z₁ z₂).continuous
  -- Uniform convergence on every closed ball `Metric.closedBall x₀ R'`
  have hf_unif : ∀ (x₀ : X) (R' ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ Metric.closedBall x₀ R', |f (φ n) z - f_inf z| < ε := by
    intro x₀ R' ε hε
    have hε3 : 0 < ε / 3 := by linarith
    have hcov : Metric.closedBall x₀ R' ⊆ ⋃ y : X, Metric.ball y (ε / 3) := by
      intro z _
      exact Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self hε3⟩
    obtain ⟨F, hF⟩ :=
      (isCompact_closedBall x₀ R').elim_finite_subcover (fun y : X => Metric.ball y (ε / 3))
        (fun _ => Metric.isOpen_ball) hcov
    have hexN : ∀ y : X, ∃ N : ℕ, ∀ n ≥ N, dist (f (φ n) y) (f_inf y) < ε / 3 :=
      fun y => Metric.tendsto_atTop.mp (hf_inf y) (ε / 3) hε3
    choose N_pt hN_pt using hexN
    refine ⟨F.sup N_pt, fun n hn z hz => ?_⟩
    have hzF : z ∈ ⋃ y ∈ F, Metric.ball y (ε / 3) := hF hz
    rcases Set.mem_iUnion₂.mp hzF with ⟨y, hyF, hzy⟩
    rw [Metric.mem_ball] at hzy
    have hn_y : N_pt y ≤ n := le_trans (Finset.le_sup hyF) hn
    have hd_y : dist (f (φ n) y) (f_inf y) < ε / 3 := hN_pt y n hn_y
    have hd_fn : dist (f (φ n) z) (f (φ n) y) ≤ dist z y := by
      rw [Real.dist_eq]; exact hf_lip (φ n) z y
    have hd_finf : dist (f_inf y) (f_inf z) ≤ dist y z := by
      rw [Real.dist_eq]; exact hf_inf_lip y z
    rw [dist_comm y z] at hd_finf
    rw [← Real.dist_eq]
    have htri1 := dist_triangle (f (φ n) z) (f (φ n) y) (f_inf z)
    have htri2 := dist_triangle (f (φ n) y) (f_inf y) (f_inf z)
    linarith
  -- Zero set `W_inf := {z : X | f_inf z = 0}` is closed, convex, nonempty, with `infDist · W_inf = f_inf`
  let W_inf : Set X := {z : X | f_inf z = 0}
  have hW_inf_closed : IsClosed W_inf := by
    have heq : W_inf = f_inf ⁻¹' {(0 : ℝ)} := by ext z; simp [W_inf]
    rw [heq]
    exact isClosed_singleton.preimage hf_inf_cont
  have hW_inf_conv : IsClosedConvex W_inf := by
    refine ⟨hW_inf_closed, ?_⟩
    intro a ha b hb γ hγ t ht
    change f_inf a = 0 at ha
    change f_inf b = 0 at hb
    change f_inf (γ t) = 0
    apply le_antisymm _ (hf_inf_nn (γ t))
    by_contra hpos
    push Not at hpos
    let ε : ℝ := f_inf (γ t) / 3
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hf_inf a) ε hε
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hf_inf b) ε hε
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp (hf_inf (γ t)) ε hε
    let N : ℕ := max (max N₁ N₂) N₃
    have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
    have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
    have hN3 : N₃ ≤ N := le_max_right _ _
    let m : ℕ := φ N
    have hfa : f m a < ε := by
      have h : dist (f m a) (f_inf a) < ε := hN₁ N hN1
      rw [ha, dist_zero_right, Real.norm_of_nonneg (hf_nn m a)] at h
      exact h
    have hfb : f m b < ε := by
      have h : dist (f m b) (f_inf b) < ε := hN₂ N hN2
      rw [hb, dist_zero_right, Real.norm_of_nonneg (hf_nn m b)] at h
      exact h
    have hfγ : f_inf (γ t) - ε < f m (γ t) := by
      have h : dist (f m (γ t)) (f_inf (γ t)) < ε := hN₃ N hN3
      rw [dist_comm, Real.dist_eq] at h
      have hle := le_abs_self (f_inf (γ t) - f m (γ t))
      linarith
    obtain ⟨_, ⟨u, huW, rfl⟩, hda⟩ := (Metric.infDist_lt_iff (hA_ne m)).mp hfa
    obtain ⟨_, ⟨v, hvW, rfl⟩, hdb⟩ := (Metric.infDist_lt_iff (hA_ne m)).mp hfb
    obtain ⟨η, hη⟩ := hact.1.1 u v
    have hη_gm : IsGeodesicSegment (g m • u) (g m • v) (fun s => g m • η s) := by
      refine ⟨by change g m • η 0 = g m • u; rw [hη.1],
        by change g m • η 1 = g m • v; rw [hη.2.1], fun s₁ hs₁ s₂ hs₂ => ?_⟩
      rw [(hact.2.1 (g m)).dist_eq, (hact.2.1 (g m)).dist_eq, hη.2.2 s₁ hs₁ s₂ hs₂]
    have hd_conv : dist (γ t) (g m • η t) ≤ (1 - t) * dist a (g m • u) + t * dist b (g m • v) :=
      dist_geodesic_convex hact.1 hγ hη_gm ht
    have hgm_mem : g m • η t ∈ A m := ⟨η t, hW_conv.2 u huW v hvW η hη t ht, rfl⟩
    have hfm_le : f m (γ t) ≤ dist (γ t) (g m • η t) := Metric.infDist_le_dist_of_mem hgm_mem
    have ht1 : (1 - t) * dist a (g m • u) ≤ (1 - t) * ε :=
      mul_le_mul_of_nonneg_left hda.le (by linarith [ht.2])
    have ht2 : t * dist b (g m • v) ≤ t * ε :=
      mul_le_mul_of_nonneg_left hdb.le ht.1
    have hsum : (1 - t) * ε + t * ε = ε := by ring
    have hfm_eps : f m (γ t) ≤ ε := by linarith
    dsimp only [ε] at hfγ hfm_eps
    linarith
  have h_realize : ∀ z : X, ∃ y ∈ W_inf, dist z y ≤ f_inf z := by
    intro z
    have hex_y : ∀ n : ℕ, ∃ y ∈ A (φ n), f (φ n) z = dist z y :=
      fun n => (hA_closed (φ n)).exists_infDist_eq_dist (hA_ne (φ n)) z
    choose y hyA hdy using hex_y
    have hy_ball : ∀ n : ℕ, y n ∈ Metric.closedBall z (dist z p + R) := by
      intro n
      rw [Metric.mem_closedBall, dist_comm, ← hdy n]
      exact hf_ub (φ n) z
    obtain ⟨y_inf, _, ψ, hψ_mono, hy_tendsto⟩ :=
      (isCompact_closedBall z (dist z p + R)).tendsto_subseq hy_ball
    have hy_Winf : y_inf ∈ W_inf := by
      change f_inf y_inf = 0
      apply le_antisymm _ (hf_inf_nn y_inf)
      by_contra hpos
      push Not at hpos
      let ε : ℝ := f_inf y_inf / 3
      have hε : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hf_inf y_inf) ε hε
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hy_tendsto ε hε
      let n : ℕ := max N₁ N₂
      have hn1 : N₁ ≤ ψ n := le_trans (le_max_left _ _) (hψ_mono.id_le n)
      have hn2 : N₂ ≤ n := le_max_right _ _
      have hd_f : dist (f (φ (ψ n)) y_inf) (f_inf y_inf) < ε := hN₁ (ψ n) hn1
      have hd_y : dist (y (ψ n)) y_inf < ε := hN₂ n hn2
      have hf_yn : f (φ (ψ n)) (y (ψ n)) = 0 := Metric.infDist_zero_of_mem (hyA (ψ n))
      have hlip_n : |f (φ (ψ n)) y_inf - f (φ (ψ n)) (y (ψ n))| ≤ dist y_inf (y (ψ n)) :=
        hf_lip (φ (ψ n)) y_inf (y (ψ n))
      rw [hf_yn, sub_zero, abs_of_nonneg (hf_nn (φ (ψ n)) y_inf), dist_comm] at hlip_n
      rw [dist_comm, Real.dist_eq] at hd_f
      have hle := le_abs_self (f_inf y_inf - f (φ (ψ n)) y_inf)
      have h_upper : f (φ (ψ n)) y_inf < ε := lt_of_le_of_lt hlip_n hd_y
      have h_lower : f_inf y_inf - ε < f (φ (ψ n)) y_inf := by linarith
      dsimp only [ε] at h_upper h_lower
      linarith
    have hzy_le : dist z y_inf ≤ f_inf z := by
      by_contra hgt
      push Not at hgt
      let ε : ℝ := (dist z y_inf - f_inf z) / 3
      have hε : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hf_inf z) ε hε
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hy_tendsto ε hε
      let n : ℕ := max N₁ N₂
      have hn1 : N₁ ≤ ψ n := le_trans (le_max_left _ _) (hψ_mono.id_le n)
      have hn2 : N₂ ≤ n := le_max_right _ _
      have hd_f : dist (f (φ (ψ n)) z) (f_inf z) < ε := hN₁ (ψ n) hn1
      have hd_y : dist (y (ψ n)) y_inf < ε := hN₂ n hn2
      rw [Real.dist_eq] at hd_f
      have hle := le_abs_self (f (φ (ψ n)) z - f_inf z)
      have hf_lt : dist z (y (ψ n)) < f_inf z + ε := by
        rw [← hdy (ψ n)]
        linarith
      have htri := dist_triangle z (y (ψ n)) y_inf
      have hdist_lt : dist z y_inf < f_inf z + 2 * ε := by linarith
      dsimp only [ε] at hdist_lt
      linarith
    exact ⟨y_inf, hy_Winf, hzy_le⟩
  have hW_inf_ne : W_inf.Nonempty := by
    obtain ⟨y, hyW, _⟩ := h_realize p
    exact ⟨y, hyW⟩
  have hf_inf_eq : ∀ z : X, Metric.infDist z W_inf = f_inf z := by
    intro z
    apply le_antisymm
    · obtain ⟨y, hyW, hzy⟩ := h_realize z
      exact le_trans (Metric.infDist_le_dist_of_mem hyW) hzy
    · refine (Metric.le_infDist hW_inf_ne).mpr fun w hw => ?_
      change f_inf w = 0 at hw
      have hlip := hf_inf_lip z w
      rw [hw, sub_zero, abs_of_nonneg (hf_inf_nn z)] at hlip
      exact hlip
  refine ⟨φ, W_inf, hφ_mono, hW_inf_conv, hW_inf_ne, ?_⟩
  intro x₀ R' ε hε
  obtain ⟨N, hN⟩ := hf_unif x₀ R' ε hε
  refine ⟨N, fun n hn z hz => ?_⟩
  rw [hf_inf_eq z]
  exact hN n hn z hz

/-- Lemma 5.3 (`lem:carrier_fixed`): If a finitely generated nonamenable subgroup `H ≤ Γ`
preserves `W` and fixes a ray `ξ` inside `W`, then `H` contains `F₂`. -/
theorem lemma_5_3_carrier_fixed {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (W : Set X) (hW_conv : IsClosedConvex W) (hW_ne : W.Nonempty)
    (hW_dim : HasAsymptoticConeCompactDimLE W 2)
    (hIn : CarrierExternalInputs Γ X hact W)
    (H : Subgroup Γ) (hfg : Group.FG H) (hnonam : ¬ IsAmenableGroup H)
    (hHW : ∀ h : H, ∀ x ∈ W, h.1 • x ∈ W)
    (o : X) (_hoW : o ∈ W) (r₀ : GeodesicRay o) (hr₀W : ∀ t : NNReal, r₀ t ∈ W)
    (hfix : ∀ h : H, BoundaryFixes h.1 r₀) :
    ContainsFreeSubgroup2 H := by
  obtain ⟨γ, g, t, σ, ht0, ht_inf, hconj, hσ_line, hσ_conv⟩ :=
    parallel_set_stabilization hact H hfg r₀ hfix
  -- Points `x n := g n • r₀ (t n) ∈ g n • W` stay in a bounded ball around `σ 0`!
  have hxW : ∀ n : ℕ, g n • r₀ ⟨t n, ht0 n⟩ ∈ (fun z : X => g n • z) '' W := fun n =>
    ⟨r₀ ⟨t n, ht0 n⟩, hr₀W _, rfl⟩
  have hxbdd : ∃ (p : X) (R : ℝ), ∀ n : ℕ, dist p (g n • r₀ ⟨t n, ht0 n⟩) ≤ R := by
    obtain ⟨N, hN⟩ := hσ_conv 1 1 (by norm_num)
    let S : Finset ℝ := (Finset.range (N + 1)).image (fun n => dist (σ 0) (g n • r₀ ⟨t n, ht0 n⟩))
    refine ⟨σ 0, max 1 (S.sup' (by simp [S]) id), fun n => ?_⟩
    by_cases hn : n ≥ N
    · have h1 := (hN n hn 0 ⟨by norm_num, by norm_num⟩).2 (by simpa using ht0 n)
      simp only [add_zero] at h1
      rw [dist_comm]
      exact le_trans h1.le (le_max_left _ _)
    · have hlt : n < N + 1 := by omega
      have hmem : dist (σ 0) (g n • r₀ ⟨t n, ht0 n⟩) ∈ S :=
        Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hlt, rfl⟩
      exact le_trans (Finset.le_sup' id hmem) (le_max_right _ _)
  obtain ⟨φ, W_inf, hφ_mono, hWinf_conv, hWinf_ne, hLH⟩ :=
    local_hausdorff_subseq_of_bounded hact W hW_conv g (fun n => g n • r₀ ⟨t n, ht0 n⟩) hxW hxbdd
  -- Conjugate subgroup `H' := γ H γ⁻¹`
  let conjHom : Γ ≃* Γ := MulAut.conj γ
  let H' : Subgroup Γ := H.map conjHom.toMonoidHom
  let eH : H ≃* H' := Subgroup.equivMapOfInjective H conjHom.toMonoidHom conjHom.injective
  have hH'fg : Group.FG H' := by
    classical
    obtain ⟨F, hF⟩ := hfg
    refine ⟨F.image eH, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hy : eH.symm x ∈ Subsemigroup.closure (F : Set H) := by rw [hF]; trivial
    have hmap : ∀ z ∈ Subsemigroup.closure (F : Set H),
        eH z ∈ Subsemigroup.closure ((F.image eH : Finset H') : Set H') := by
      intro z hz
      refine Subsemigroup.closure_induction
        (p := fun w _ => eH w ∈ Subsemigroup.closure ((F.image eH : Finset H') : Set H'))
        ?_ ?_ hz
      · intro w hw
        exact Subsemigroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem eH hw))
      · intro a b _ _ ha hb
        rw [map_mul]; exact Subsemigroup.mul_mem _ ha hb
    simpa using hmap (eH.symm x) hy
  have hH'nonam : ¬ IsAmenableGroup H' := fun h =>
    hnonam (isAmenableGroup_of_mulEquiv eH.symm h)
  -- `W_inf` inherits `HasAsymptoticConeCompactDimLE W_inf 2` by Lemma 5.1(1)!
  have hWinf_dim : HasAsymptoticConeCompactDimLE W_inf 2 :=
    lemma_5_1_local_hausdorff hIn hW_ne hW_dim (fun n => g (φ n)) W_inf hLH
  -- `H'` preserves every `g (φ n) • W`, hence preserves `W_inf`!
  have hH'_Winf : ∀ h' : H', ∀ x ∈ W_inf, h'.1 • x ∈ W_inf := by
    intro h' x hx
    rcases h'.2 with ⟨h, hhH, hh'eq⟩
    change conjHom h = h'.1 at hh'eq
    rw [← hh'eq]
    have h_pres : ∀ n : ℕ, (fun z : X => conjHom h • z) '' ((fun z : X => g (φ n) • z) '' W) =
        (fun z : X => g (φ n) • z) '' W := by
      intro n
      ext y; constructor
      · rintro ⟨_, ⟨w, hwW, rfl⟩, rfl⟩
        refine ⟨h • w, hHW ⟨h, hhH⟩ w hwW, ?_⟩
        symm
        change (γ * h * γ⁻¹) • (g (φ n) • w) = g (φ n) • (h • w)
        rw [← hconj (φ n) ⟨h, hhH⟩, ← mul_smul, ← mul_smul]
        congr 1; group
      · rintro ⟨w, hwW, rfl⟩
        refine ⟨g (φ n) • (h⁻¹ • w), ⟨h⁻¹ • w, hHW ⟨h⁻¹, H.inv_mem hhH⟩ w hwW, rfl⟩, ?_⟩
        change (γ * h * γ⁻¹) • (g (φ n) • (h⁻¹ • w)) = g (φ n) • w
        rw [← hconj (φ n) ⟨h, hhH⟩, ← mul_smul, ← mul_smul]
        have : g (φ n) * h * (g (φ n))⁻¹ * g (φ n) * h⁻¹ = g (φ n) := by group
        rw [this]
    -- `infDist (conjHom h • x) W_inf = 0` since `infDist (conjHom h • x) (g (φ n) • W) = infDist x (g (φ n) • W) → 0`!
    have hinf0 : Metric.infDist (conjHom h • x) W_inf = 0 := by
      apply le_antisymm _ Metric.infDist_nonneg
      by_contra hpos
      push Not at hpos
      obtain ⟨N₁, hN₁⟩ := hLH x 1 (Metric.infDist (conjHom h • x) W_inf / 2) (by linarith)
      obtain ⟨N₂, hN₂⟩ := hLH (conjHom h • x) 1 (Metric.infDist (conjHom h • x) W_inf / 2) (by linarith)
      let N := max N₁ N₂
      have h1 := hN₁ N (le_max_left _ _) x (Metric.mem_closedBall_self (by norm_num))
      have h2 := hN₂ N (le_max_right _ _) (conjHom h • x) (Metric.mem_closedBall_self (by norm_num))
      rw [Metric.infDist_zero_of_mem hx, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h1
      have heq_inf : Metric.infDist (conjHom h • x) ((fun z : X => g (φ N) • z) '' W) =
          Metric.infDist x ((fun z : X => g (φ N) • z) '' W) := by
        conv_lhs => rw [← h_pres N]
        have hne_s : ((fun z : X => g (φ N) • z) '' W).Nonempty := hW_ne.image _
        have hle1 : Metric.infDist (conjHom h • x) ((fun z : X => conjHom h • z) ''
            ((fun z : X => g (φ N) • z) '' W)) ≤ Metric.infDist x ((fun z : X => g (φ N) • z) '' W) := by
          refine (Metric.le_infDist hne_s).mpr fun y hy => ?_
          calc Metric.infDist (conjHom h • x) ((fun z : X => conjHom h • z) ''
                ((fun z : X => g (φ N) • z) '' W))
              ≤ dist (conjHom h • x) (conjHom h • y) := Metric.infDist_le_dist_of_mem ⟨y, hy, rfl⟩
            _ = dist x y := (hact.2.1 (conjHom h)).dist_eq x y
        have hle2 : Metric.infDist x ((fun z : X => g (φ N) • z) '' W) ≤
            Metric.infDist (conjHom h • x) ((fun z : X => conjHom h • z) ''
              ((fun z : X => g (φ N) • z) '' W)) := by
          refine (Metric.le_infDist (hne_s.image _)).mpr fun y hy => ?_
          rcases hy with ⟨z, hz, rfl⟩
          calc Metric.infDist x ((fun z : X => g (φ N) • z) '' W)
              ≤ dist x z := Metric.infDist_le_dist_of_mem hz
            _ = dist (conjHom h • x) (conjHom h • z) := ((hact.2.1 (conjHom h)).dist_eq x z).symm
        exact le_antisymm hle1 hle2
      rw [heq_inf] at h2
      have h2' := (abs_le.mp h2.le).1
      linarith
    exact (hWinf_conv.1.mem_iff_infDist_zero hWinf_ne).mpr hinf0
  -- Every point `σ s` lies in `W_inf`!
  have hσ_in : ∀ s : ℝ, σ s ∈ W_inf := by
    intro s
    have hinf0 : Metric.infDist (σ s) W_inf = 0 := by
      apply le_antisymm _ Metric.infDist_nonneg
      by_contra hpos
      push Not at hpos
      let ε := Metric.infDist (σ s) W_inf / 3
      have hε : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨N₁, hN₁⟩ := hLH (σ s) 1 ε hε
      obtain ⟨N₂, hN₂⟩ := hσ_conv (|s| + 1) ε hε
      let N := max N₁ N₂
      have hφN : N ≤ φ N := hφ_mono.id_le N
      have hs_in : s ∈ Set.Icc (-(|s| + 1)) (|s| + 1) :=
        ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
      have hconvN := hN₂ (φ N) (le_trans (le_max_right _ _) hφN) s hs_in
      have hdist_σ := hconvN.2 hconvN.1
      have hmem_gnW : g (φ N) • r₀ ⟨t (φ N) + s, hconvN.1⟩ ∈ (fun z : X => g (φ N) • z) '' W :=
        ⟨r₀ ⟨t (φ N) + s, hconvN.1⟩, hr₀W _, rfl⟩
      have hinf_lt : Metric.infDist (σ s) ((fun z : X => g (φ N) • z) '' W) < ε := by
        calc Metric.infDist (σ s) ((fun z : X => g (φ N) • z) '' W)
            ≤ dist (σ s) (g (φ N) • r₀ ⟨t (φ N) + s, hconvN.1⟩) := Metric.infDist_le_dist_of_mem hmem_gnW
          _ < ε := by rw [dist_comm]; exact hdist_σ
      have hLH_N := hN₁ N (le_max_left _ _) (σ s) (Metric.mem_closedBall_self (by norm_num))
      have h2' := (abs_le.mp hLH_N.le).1
      dsimp only [ε] at hinf_lt h2'
      linarith
    exact (hWinf_conv.1.mem_iff_infDist_zero hWinf_ne).mpr hinf0
  -- `H'` moves every point `σ s` by a bounded distance (independent of `s`)!
  have hH'_fix_σ : ∀ h' : H', ∃ C : ℝ, ∀ s : ℝ, dist (σ s) (h'.1 • σ s) ≤ C := by
    intro h'
    rcases h'.2 with ⟨h, hhH, hh'eq⟩
    change conjHom h = h'.1 at hh'eq
    rw [← hh'eq]
    obtain ⟨C, hC⟩ := hfix ⟨h, hhH⟩
    refine ⟨C, fun s => ?_⟩
    by_contra hgt
    push Not at hgt
    let ε := (dist (σ s) (conjHom h • σ s) - C) / 3
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨N, hN⟩ := hσ_conv (|s| + 1) ε hε
    have hs_in : s ∈ Set.Icc (-(|s| + 1)) (|s| + 1) :=
      ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
    have hconvN := hN N le_rfl s hs_in
    have hd1 : dist (g N • r₀ ⟨t N + s, hconvN.1⟩) (σ s) < ε := hconvN.2 hconvN.1
    have hd2 : dist (conjHom h • (g N • r₀ ⟨t N + s, hconvN.1⟩)) (conjHom h • σ s) < ε := by
      rw [(hact.2.1 (conjHom h)).dist_eq]; exact hd1
    have hd_mid : dist (g N • r₀ ⟨t N + s, hconvN.1⟩)
        (conjHom h • (g N • r₀ ⟨t N + s, hconvN.1⟩)) ≤ C := by
      have heq : conjHom h • (g N • r₀ ⟨t N + s, hconvN.1⟩) = g N • (h • r₀ ⟨t N + s, hconvN.1⟩) := by
        change (γ * h * γ⁻¹) • (g N • r₀ _) = g N • (h • r₀ _)
        rw [← hconj N ⟨h, hhH⟩, ← mul_smul, ← mul_smul]
        congr 1; group
      rw [heq, (hact.2.1 (g N)).dist_eq]
      exact hC ⟨t N + s, hconvN.1⟩
    have htri1 := dist_triangle (σ s) (g N • r₀ ⟨t N + s, hconvN.1⟩) (conjHom h • σ s)
    have htri2 := dist_triangle (g N • r₀ ⟨t N + s, hconvN.1⟩)
      (conjHom h • (g N • r₀ ⟨t N + s, hconvN.1⟩)) (conjHom h • σ s)
    rw [dist_comm (g N • r₀ ⟨t N + s, hconvN.1⟩) (σ s)] at hd1
    dsimp only [ε] at hd1 hd2
    linarith
  -- Split the ambient parallel set `P_X(σ) = ℝ × Y` (`[BH99, Thm. II.2.14]`), then prove
  -- directly from convexity of `dist · W_inf` that `W₂ := Y ∩ W_inf` gives `P_{W_inf}(σ) = ℝ × W₂ ⊆ W_inf`!
  obtain ⟨Y, y₀, e_amb, β, actY, hY_conv, hy₀_eq, he_σ, he_0, he_sq, he_eq⟩ :=
    hIn.bh99_line_parallel_split H' σ hσ_line hH'_fix_σ
  have he_in_Winf : ∀ (y : Y), y.1 ∈ W_inf → ∀ t : ℝ, e_amb t y ∈ W_inf := by
    intro y hyW t
    let f : ℝ → ℝ := fun s => Metric.infDist (e_amb s y) W_inf
    have hf_nn : ∀ s : ℝ, 0 ≤ f s := fun _ => Metric.infDist_nonneg
    have hf0 : f 0 = 0 := by
      dsimp only [f]; rw [he_0 y]; exact Metric.infDist_zero_of_mem hyW
    have hf_bdd : ∀ s : ℝ, f s ≤ dist y.1 (σ 0) := fun s => by
      have h1 : Metric.infDist (e_amb s y) W_inf ≤ dist (e_amb s y) (σ s) :=
        Metric.infDist_le_dist_of_mem (hσ_in s)
      have h2 : dist (e_amb s y) (σ s) = dist y.1 (σ 0) := by
        rw [← he_σ s, ← hy₀_eq]
        have hsq := he_sq s s y y₀
        rw [sub_self, zero_pow (by norm_num), zero_add] at hsq
        nlinarith [dist_nonneg (x := e_amb s y) (y := e_amb s y₀), dist_nonneg (x := y.1) (y := y₀.1)]
      linarith
    have hf_conv : ∀ (a b u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
        f ((1 - u) * a + u * b) ≤ (1 - u) * f a + u * f b := by
      intro a b u hu
      have hline : ∀ s₁ s₂ : ℝ, dist (e_amb s₁ y) (e_amb s₂ y) = |s₁ - s₂| := fun s₁ s₂ => by
        have hsq := he_sq s₁ s₂ y y
        rw [dist_self, zero_pow (by norm_num), add_zero] at hsq
        have : dist (e_amb s₁ y) (e_amb s₂ y) ^ 2 = |s₁ - s₂| ^ 2 := by rw [hsq, sq_abs]
        nlinarith [dist_nonneg (x := e_amb s₁ y) (y := e_amb s₂ y), abs_nonneg (s₁ - s₂)]
      let γ : ℝ → X := fun s => e_amb ((1 - s) * a + s * b) y
      have hγ : IsGeodesicSegment (e_amb a y) (e_amb b y) γ := by
        refine ⟨by simp [γ], by simp [γ], fun s₁ _ s₂ _ => ?_⟩
        dsimp only [γ]
        rw [hline, hline]
        have hsub : ((1 - s₁) * a + s₁ * b) - ((1 - s₂) * a + s₂ * b) = (s₁ - s₂) * (b - a) := by ring
        rw [hsub, abs_mul, abs_sub_comm b a]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hex_w : ∀ s : ℝ, ∃ w ∈ W_inf, dist (e_amb s y) w < f s + ε := fun s =>
        (Metric.infDist_lt_iff hWinf_ne).mp (by linarith)
      obtain ⟨w₁, hw₁, hd₁⟩ := hex_w a
      obtain ⟨w₂, hw₂, hd₂⟩ := hex_w b
      obtain ⟨η, hη⟩ := hact.1.1 w₁ w₂
      have hηu_W : η u ∈ W_inf := hWinf_conv.2 w₁ hw₁ w₂ hw₂ η hη u hu
      have hconv := dist_geodesic_convex hact.1 hγ hη hu
      have hle_inf : f ((1 - u) * a + u * b) ≤ dist (γ u) (η u) :=
        Metric.infDist_le_dist_of_mem hηu_W
      have hu0 : 0 ≤ u := hu.1
      have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
      nlinarith
    have hf_le0 : f t ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨k, hk⟩ := exists_nat_gt (dist y.1 (σ 0) / ε)
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hu_in : (1 : ℝ) / ((k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hk_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
      have hconv := hf_conv 0 (((k : ℝ) + 1) * t) (1 / ((k : ℝ) + 1)) hu_in
      have harg : (1 - 1 / ((k : ℝ) + 1)) * 0 + 1 / ((k : ℝ) + 1) * (((k : ℝ) + 1) * t) = t := by
        field_simp [hk_pos.ne']; ring
      rw [harg, hf0, mul_zero, zero_add] at hconv
      have h1 : f t ≤ dist y.1 (σ 0) / ((k : ℝ) + 1) := by
        have h2 := hf_bdd (((k : ℝ) + 1) * t)
        calc f t ≤ 1 / ((k : ℝ) + 1) * f (((k : ℝ) + 1) * t) := hconv
          _ ≤ 1 / ((k : ℝ) + 1) * dist y.1 (σ 0) := mul_le_mul_of_nonneg_left h2 hu_in.1
          _ = dist y.1 (σ 0) / ((k : ℝ) + 1) := by ring
      have h2 : dist y.1 (σ 0) / ((k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hk_pos]
        have := (div_lt_iff₀ hε).mp hk
        linarith
      linarith
    have hf_eq0 : f t = 0 := le_antisymm hf_le0 (hf_nn t)
    exact (hWinf_conv.1.mem_iff_infDist_zero hWinf_ne).mpr hf_eq0
  let W₂ : Set X := Y ∩ W_inf
  have hW₂_conv : IsClosedConvex W₂ :=
    ⟨hY_conv.1.inter hWinf_conv.1, fun a ha b hb γ hγ s hs =>
      ⟨hY_conv.2 a ha.1 b hb.1 γ hγ s hs, hWinf_conv.2 a ha.2 b hb.2 γ hγ s hs⟩⟩
  have hW₂_ne : W₂.Nonempty := ⟨σ 0, by rw [← hy₀_eq]; exact y₀.2, hσ_in 0⟩
  let e₂ : ℝ → W₂ → X := fun t y => e_amb t ⟨y.1, y.2.1⟩
  have he₂_in : ∀ (t : ℝ) (y : W₂), e₂ t y ∈ W_inf := fun t y => he_in_Winf ⟨y.1, y.2.1⟩ y.2.2 t
  have he₂_sq : ∀ (t₁ t₂ : ℝ) (y₁ y₂ : W₂),
      dist (e₂ t₁ y₁) (e₂ t₂ y₂) ^ 2 = (t₁ - t₂) ^ 2 + dist y₁.1 y₂.1 ^ 2 :=
    fun t₁ t₂ y₁ y₂ => he_sq t₁ t₂ ⟨y₁.1, y₁.2.1⟩ ⟨y₂.1, y₂.2.1⟩
  have hactY_Winf : ∀ (h : H') (y : W₂), (actY.smul h ⟨y.1, y.2.1⟩).1 ∈ W_inf := by
    intro h y
    have h1 := he_eq h (-(Multiplicative.toAdd (β h))) ⟨y.1, y.2.1⟩
    rw [neg_add_cancel, he_0] at h1
    rw [← h1]
    exact hH'_Winf h _ (he_in_Winf ⟨y.1, y.2.1⟩ y.2.2 _)
  let act₂ : MulAction H' W₂ :=
    { smul := fun h y => ⟨(actY.smul h ⟨y.1, y.2.1⟩).1, (actY.smul h ⟨y.1, y.2.1⟩).2, hactY_Winf h y⟩
      one_smul := fun y => Subtype.ext (congrArg (fun z : Y => z.1) (actY.one_smul ⟨y.1, y.2.1⟩))
      mul_smul := fun a b y => Subtype.ext (congrArg (fun z : Y => z.1) (actY.mul_smul a b ⟨y.1, y.2.1⟩)) }
  have he₂_eq : ∀ (h : H') (t : ℝ) (y : W₂),
      h.1 • e₂ t y = e₂ (t + Multiplicative.toAdd (β h)) (act₂.smul h y) :=
    fun h t y => he_eq h t ⟨y.1, y.2.1⟩
  -- Prove `HasAsymptoticConeCompactDimLE W₂ 1` from `hWinf_dim` + `prod_asymp_subset_of_embed` + Hurewicz!
  have hW₂_dim1 : HasAsymptoticConeCompactDimLE W₂ 1 := by
    intro ω hω r star Z _ cls hcone K₀ hK₀
    by_cases hKne : K₀.Nonempty
    · have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀
      have : Nonempty K₀ := hKne.to_subtype
      have hK₀_as : IsAsymptoticSubset W₂ K₀ :=
        hIn.kl20_cone_is_asymp_subset W₂ ω hω r star Z cls hcone K₀ hK₀
      let e₁ : EuclideanSpace ℝ (Fin 1) → W₂ → X := fun u y => e₂ (u 0) y
      have he₁_sq : ∀ u v (x y : W₂), dist (e₁ u x) (e₁ v y) ^ 2 = dist u v ^ 2 + dist x.1 y.1 ^ 2 := by
        intro u v x y
        dsimp only [e₁]
        rw [he₂_sq (u 0) (v 0) x y]
        congr 1
        have hsq : dist u v ^ 2 = ∑ i : Fin 1, dist (u i) (v i) ^ 2 := by
          rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.dist_eq, sq_abs] at hsq
        exact hsq.symm
      have hprod_as := prod_asymp_subset_of_embed 1 W₂ W_inf hW₂_ne e₁
        (fun u y => he₂_in (u 0) y) he₁_sq K₀ hK₀_as
      have hCube1_comp : IsCompact {v : EuclideanSpace ℝ (Fin 1) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} := by
        have hclosed : IsClosed {v : EuclideanSpace ℝ (Fin 1) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} := by
          have heq : {v : EuclideanSpace ℝ (Fin 1) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} =
              ⋂ i : Fin 1, {v : EuclideanSpace ℝ (Fin 1) | v i ∈ Set.Icc (0 : ℝ) 1} := by
            ext v; simp
          rw [heq]
          exact isClosed_iInter fun i => isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
        have hbdd : Bornology.IsBounded {v : EuclideanSpace ℝ (Fin 1) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} := by
          rw [Metric.isBounded_iff_subset_closedBall 0]
          refine ⟨1, fun v hv => ?_⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          have hsq : ‖v‖ ^ 2 = ∑ i : Fin 1, ‖v i‖ ^ 2 := EuclideanSpace.norm_sq_eq v
          have h0 := hv 0
          have habs : ‖v 0‖ ≤ 1 := by
            rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [h0.1], h0.2⟩
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsq
          nlinarith [norm_nonneg v, norm_nonneg (v 0)]
        exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
      have : CompactSpace {v : EuclideanSpace ℝ (Fin 1) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} :=
        isCompact_iff_compactSpace.mp hCube1_comp
      have : CompactSpace (ProdL2 {v : EuclideanSpace ℝ (Fin 1) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} K₀) :=
        (homeomorphProdL2 _ K₀).symm.compactSpace
      have hdim_l2 : HasCoveringDimLE
          (ProdL2 {v : EuclideanSpace ℝ (Fin 1) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} K₀) 2 :=
        hIn.kl20_dim_of_asymp_subset W_inf 2 _ hprod_as hWinf_dim
      have hdim_prod : HasCoveringDimLE
          ({v : EuclideanSpace ℝ (Fin 1) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} × K₀) 2 :=
        hasCoveringDimLE_of_homeomorph (homeomorphProdL2 _ K₀) hdim_l2
      simpa using hIn.hurewicz_prod 1 2 K₀ (by norm_num) hdim_prod
    · intro m U _ _
      refine ⟨0, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        fun x => absurd ⟨x.1, x.2⟩ hKne, fun j => Fin.elim0 j, fun x => absurd ⟨x.1, x.2⟩ hKne⟩
  have hF_H' : ContainsFreeSubgroup2 H' :=
    hIn.sta26_transverse_dim0_free H' W₂ e₂ β act₂ hH'fg hH'nonam hW₂_conv hW₂_ne hW₂_dim1
      he₂_sq he₂_eq
  exact containsFreeSubgroup2_of_injective eH.symm.toMonoidHom eH.symm.injective hF_H'

/-- Theorem 1.4 (`thm:intro_carrier`): Non-cocompact low-rank convex carrier strong Tits alternative. -/
theorem theorem_1_4_proof {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (W : Set X) (hW_conv : IsClosedConvex W) (hW_ne : W.Nonempty)
    (hW_dim : HasAsymptoticConeCompactDimLE W 2)
    (hIn : CarrierExternalInputs Γ X hact W) :
    ∀ H : Subgroup Γ, (∀ h : H, ∀ x ∈ W, h.1 • x ∈ W) →
      IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H := by
  intro H hHW
  by_cases ham : IsAmenableGroup H
  · exact Or.inl (hIn.hAB H ham)
  · right
    obtain ⟨H₀, hH₀fg, hH₀nonam⟩ := exists_fg_not_amenable ham
    let H₀Γ : Subgroup Γ := H₀.map H.subtype
    let eH₀ : H₀ ≃* H₀Γ := Subgroup.equivMapOfInjective H₀ H.subtype Subtype.val_injective
    have hH₀Γ_fg : Group.FG H₀Γ := by
      classical
      obtain ⟨F, hF⟩ := hH₀fg
      refine ⟨F.image eH₀, ?_⟩
      rw [eq_top_iff]
      intro x _
      have hy : eH₀.symm x ∈ Subsemigroup.closure (F : Set H₀) := by rw [hF]; trivial
      have hmap : ∀ z ∈ Subsemigroup.closure (F : Set H₀),
          eH₀ z ∈ Subsemigroup.closure ((F.image eH₀ : Finset H₀Γ) : Set H₀Γ) := by
        intro z hz
        refine Subsemigroup.closure_induction
          (p := fun w _ => eH₀ w ∈ Subsemigroup.closure ((F.image eH₀ : Finset H₀Γ) : Set H₀Γ))
          ?_ ?_ hz
        · intro w hw
          exact Subsemigroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem eH₀ hw))
        · intro a b _ _ ha hb
          rw [map_mul]; exact Subsemigroup.mul_mem _ ha hb
      simpa using hmap (eH₀.symm x) hy
    have hH₀Γ_nonam : ¬ IsAmenableGroup H₀Γ := fun h =>
      hH₀nonam (isAmenableGroup_of_mulEquiv eH₀.symm h)
    have hH₀Γ_W : ∀ h : H₀Γ, ∀ x ∈ W, h.1 • x ∈ W := by
      intro h x hx
      rcases h.2 with ⟨a, _, haeq⟩
      change (a : Γ) = h.1 at haeq
      rw [← haeq]
      exact hHW a x hx
    have hΛ := lemma_5_1_uniform_parallel_flats hW_ne hW_dim hIn
    have hfix : ∀ (o : X), o ∈ W →
        (∃ ξ : GeodesicRay o, (∀ t : NNReal, ξ t ∈ W) ∧ ∀ h : H₀Γ, BoundaryFixes h.1 ξ) →
        ContainsFreeSubgroup2 H₀Γ := by
      intro o hoW ⟨ξ, hξW, hξfix⟩
      exact lemma_5_3_carrier_fixed hact W hW_conv hW_ne hW_dim hIn H₀Γ hH₀Γ_fg hH₀Γ_nonam
        hH₀Γ_W o hoW ξ hξW hξfix
    have hF_H₀Γ : ContainsFreeSubgroup2 H₀Γ :=
      hIn.sta26_sec2_carrier_engine hW_conv hW_ne hW_dim
        (fun g W_inf hconv hne hLH K _ _ hcol =>
          lemma_5_1_tits_dim hW_ne hW_dim hIn g W_inf hconv hne hLH K hcol)
        (fun K _ _ A B hA hB hAB hA_as hB_as =>
          lemma_5_1_double_dim hW_dim hIn K A B hA hB hAB hA_as hB_as)
        hΛ
        (fun x₀ R => lemma_5_2_properness_packing x₀ R)
        H₀Γ hH₀Γ_fg hH₀Γ_nonam hH₀Γ_W hfix
    exact containsFreeSubgroup2_of_subgroup (K := H₀)
      (containsFreeSubgroup2_of_injective eH₀.symm.toMonoidHom eH₀.symm.injective hF_H₀Γ)

/-- Corollary 5.4 (`cor:carrier_splitting`): Let `Γ` act geometrically on a proper CAT(0)
space `X` of flat rank `n ≥ 2`. If `H ≤ Γ` preserves an isometrically embedded product
splitting `ℝ^{n-2} × W ⊆ X` with `W` nonempty, closed, convex, and acts on `ℝ^{n-2}` with
amenable image (`IsAmenableGroup (H ⧸ actionKernel H actE)`), then `H` is virtually abelian
or contains `F₂`. -/
theorem corollary_5_4_proof {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (n : ℕ) (hn : 2 ≤ n) (hX : HasFlatRankLE X n)
    (W : Set X) (hW_conv : IsClosedConvex W) (hW_ne : W.Nonempty)
    (hIn : CarrierExternalInputs Γ X hact W)
    (H : Subgroup Γ)
    (e : EuclideanSpace ℝ (Fin (n - 2)) → W → X)
    (he_zero : ∀ w : W, e 0 w = w.1)
    (he_dist_sq : ∀ u v (w₁ w₂ : W),
      dist (e u w₁) (e v w₂) ^ 2 = dist u v ^ 2 + dist w₁.1 w₂.1 ^ 2)
    (actE : MulAction H (EuclideanSpace ℝ (Fin (n - 2))))
    (actW : MulAction H W)
    (he_equivar : ∀ (h : H) u (w : W), h.1 • e u w = e (actE.smul h u) (actW.smul h w))
    (hE_amen : IsAmenableGroup (H ⧸ actionKernel H actE)) :
    IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H := by
  -- Step 1: Prove `HasAsymptoticConeCompactDimLE W 2` from `kleiner_thm_C`, `prod_asymp_subset_of_embed`,
  -- `kl20_dim_of_asymp_subset`, and `hurewicz_prod`!
  have hX_dim : HasAsymptoticConeCompactDimLE (Set.univ : Set X) n := hIn.kleiner_thm_C n hX
  have hCube_comp : IsCompact {v : EuclideanSpace ℝ (Fin (n - 2)) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} := by
    have hclosed : IsClosed {v : EuclideanSpace ℝ (Fin (n - 2)) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} := by
      have heq : {v : EuclideanSpace ℝ (Fin (n - 2)) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} =
          ⋂ i : Fin (n - 2), {v : EuclideanSpace ℝ (Fin (n - 2)) | v i ∈ Set.Icc (0 : ℝ) 1} := by
        ext v; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
    have hbdd : Bornology.IsBounded {v : EuclideanSpace ℝ (Fin (n - 2)) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨(n - 2 : ℕ) + 1, fun v hv => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖v‖ ^ 2 = ∑ i : Fin (n - 2), ‖v i‖ ^ 2 := EuclideanSpace.norm_sq_eq v
      have hsum : ∑ i : Fin (n - 2), ‖v i‖ ^ 2 ≤ ((n - 2 : ℕ) : ℝ) := by
        calc ∑ i : Fin (n - 2), ‖v i‖ ^ 2
            ≤ ∑ _i : Fin (n - 2), (1 : ℝ) := Finset.sum_le_sum fun i _ => by
              have habs : ‖v i‖ ≤ 1 := by
                rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hv i).1], (hv i).2⟩
              nlinarith [norm_nonneg (v i)]
          _ = ((n - 2 : ℕ) : ℝ) := by simp
      nlinarith [norm_nonneg v, Nat.cast_nonneg (α := ℝ) (n - 2)]
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hW_dim : HasAsymptoticConeCompactDimLE W 2 := by
    intro ω hω r star Z _ cls hcone K₀ hK₀
    by_cases hne : K₀.Nonempty
    · have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀
      have : Nonempty K₀ := hne.to_subtype
      have : CompactSpace {v : EuclideanSpace ℝ (Fin (n - 2)) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} :=
        isCompact_iff_compactSpace.mp hCube_comp
      have : CompactSpace (ProdL2 {v : EuclideanSpace ℝ (Fin (n - 2)) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} K₀) :=
        (homeomorphProdL2 _ K₀).symm.compactSpace
      have hK₀_as : IsAsymptoticSubset W K₀ :=
        hIn.kl20_cone_is_asymp_subset W ω hω r star Z cls hcone K₀ hK₀
      have hprod_as := prod_asymp_subset_of_embed (n - 2) W Set.univ hW_ne e
        (fun _ _ => Set.mem_univ _) he_dist_sq K₀ hK₀_as
      have hdim_l2 : HasCoveringDimLE
          (ProdL2 {v : EuclideanSpace ℝ (Fin (n - 2)) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} K₀) n :=
        hIn.kl20_dim_of_asymp_subset Set.univ n _ hprod_as hX_dim
      have hdim_prod : HasCoveringDimLE
          ({v : EuclideanSpace ℝ (Fin (n - 2)) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} × K₀) n :=
        hasCoveringDimLE_of_homeomorph (homeomorphProdL2 _ K₀) hdim_l2
      have hdim := hIn.hurewicz_prod (n - 2) n K₀ (Nat.sub_le n 2) hdim_prod
      have hsub2 : n - (n - 2) = 2 := by omega
      rwa [hsub2] at hdim
    · intro m U _ _
      refine ⟨0, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        fun x => absurd ⟨x.1, x.2⟩ hne, fun j => Fin.elim0 j, fun x => absurd ⟨x.1, x.2⟩ hne⟩
  -- Step 2: Apply Theorem 1.4 to `K = actionKernel H actE` preserving `{0} × W ⊆ X`!
  by_cases ham : IsAmenableGroup H
  · exact Or.inl (hIn.hAB H ham)
  · right
    let K : Subgroup H := actionKernel H actE
    let KΓ : Subgroup Γ := K.map H.subtype
    let eK : K ≃* KΓ := Subgroup.equivMapOfInjective K H.subtype Subtype.val_injective
    have hKΓ_W : ∀ c : KΓ, ∀ x ∈ W, c.1 • x ∈ W := by
      intro c x hx
      rcases c.2 with ⟨a, haK, haeq⟩
      change (a : Γ) = c.1 at haeq
      rw [← haeq]
      have h1 := he_equivar a 0 ⟨x, hx⟩
      rw [he_zero ⟨x, hx⟩, haK 0, he_zero] at h1
      rw [h1]
      exact (actW.smul a ⟨x, hx⟩).2
    rcases theorem_1_4_proof hact W hW_conv hW_ne hW_dim hIn KΓ hKΓ_W with hva | hF
    · have hKam : IsAmenableGroup K :=
        isAmenableGroup_of_mulEquiv eK.symm (isAmenableGroup_of_virtuallyAbelian hva)
      exact absurd (isAmenableGroup_of_extension K hKam hE_amen) ham
    · exact containsFreeSubgroup2_of_subgroup (K := K)
        (containsFreeSubgroup2_of_injective eK.symm.toMonoidHom eK.symm.injective hF)

end StrongTitsCAT0
