-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Defs
public import StrongTitsCAT0.Proofs.Amenability
public import StrongTitsCAT0.Proofs.CAT0Basics
public import StrongTitsCAT0.Proofs.ProductsIzeki

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Finite.Defs
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Section 4: Centralizers and Normalizers of Free Abelian Subgroups

Proves all results of Section 4.1 of the preprint:
- `parallel_set_stabilization` proves conjugacy stabilization and local uniform convergence
  of recentered rays to a line for a finitely generated subgroup fixing a boundary point.
- `lemma_4_1_fixed` & `lemma_4_1_inf_centralizer` (`lem:cocompact_D`): produces a hyperbolic
  centralizer element using `dist_geodesic_convex` and `pow_ne_one_of_near_geodesic`;
- `proposition_4_2_flat_rank`, `proposition_4_2_quotient_geometric`, and
  `proposition_4_2_normalizer_finiteIndex` (`prop:minset_quotient`);
- `theorem_1_3_proof` (`thm:intro_centralizers` / `thm:centralizers`).
-/

@[expose] public section

namespace StrongTitsCAT0

/-- The translation vector has length equal to the minimum displacement.
Evaluate the displacement at one point of the supplied minset. -/
theorem FlatTorusSplitting.vec_norm_eq_tau {Γ X : Type*} [Group Γ] [MetricSpace X]
    [ProperSpace X] [Nonempty X] [MulAction Γ X] {A : Subgroup Γ} {d : ℕ}
    (F : FlatTorusSplitting (X := X) A d) (a : A) :
    ‖F.vec a‖ = translationLength (fun x : X => a.val • x) := by
  let _ := F.instMetricY
  obtain ⟨y⟩ := F.instNonemptyY
  have hm : F.embed 0 y ∈ MinSet A := by
    rw [← F.embed_range]
    exact ⟨(0, y), rfl⟩
  rw [← hm a, F.A_action, zero_add]
  have hd := F.embed_dist_sq 0 (F.vec a) y y
  rw [dist_self, dist_zero_left] at hd
  nlinarith [norm_nonneg (F.vec a), dist_nonneg (x := F.embed 0 y) (y := F.embed (F.vec a) y)]

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [abs_le]
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
    exact ⟨neg_abs_le (a - b), le_abs_self (a - b)⟩
  · rw [max_eq_right ha, max_eq_left hb]
    have h1 : 0 ≤ a - b := by linarith
    rw [abs_of_nonneg h1]
    constructor <;> linarith
  · rw [max_eq_left ha, max_eq_right hb]
    have h1 : a - b ≤ 0 := by linarith
    rw [abs_of_nonpos h1]
    constructor <;> linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self]
    exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩

private lemma abs_min_one_sub_le (a b : ℝ) : |min 1 a - min 1 b| ≤ |a - b| := by
  rw [abs_le]
  rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
  · rw [min_eq_left ha, min_eq_left hb, sub_self]
    exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  · rw [min_eq_left ha, min_eq_right hb]
    have h1 : 0 ≤ a - b := by linarith
    rw [abs_of_nonneg h1]
    constructor <;> linarith
  · rw [min_eq_right ha, min_eq_left hb]
    have h1 : a - b ≤ 0 := by linarith
    rw [abs_of_nonpos h1]
    constructor <;> linarith
  · rw [min_eq_right ha, min_eq_right hb]
    exact ⟨neg_abs_le (a - b), le_abs_self (a - b)⟩

private lemma abs_clamp_sub_le (a b : ℝ) :
    |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| :=
  le_trans (abs_max_zero_sub_le (min 1 a) (min 1 b)) (abs_min_one_sub_le a b)

private def mkNNReal (x : ℝ) (hx : 0 ≤ x) : NNReal := ⟨x, hx⟩

private lemma mkNNReal_ext {x y : ℝ} {hx : 0 ≤ x} {hy : 0 ≤ y} (h : x = y) :
    mkNNReal x hx = mkNNReal y hy := by
  unfold mkNNReal
  exact Subtype.ext h

private lemma isom_ray_dist {Γ X : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]
    {o : X} (r₀ : GeodesicRay o) {g : Γ} (hg : Isometry (fun x : X => g • x))
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (g • r₀ (mkNNReal a ha)) (g • r₀ (mkNNReal b hb)) = |a - b| := by
  calc dist (g • r₀ (mkNNReal a ha)) (g • r₀ (mkNNReal b hb))
      = dist (r₀ (mkNNReal a ha)) (r₀ (mkNNReal b hb)) := hg.dist_eq _ _
    _ = |((mkNNReal a ha : NNReal) : ℝ) - ((mkNNReal b hb : NNReal) : ℝ)| := r₀.dist_eq _ _
    _ = |a - b| := rfl

/-- Lemma 4.1(1) (`lem:cocompact_D` part 1): If a finitely generated subgroup `H ≤ Γ` fixes
a point `ξ ∈ ∂X`, then its centralizer `C_Γ(H)` contains a hyperbolic element. -/
theorem lemma_4_1_fixed {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] {o : X} (hact : IsGeometricAction Γ X)
    (hBH : BridsonHaefligerGeometricBounds Γ X)
    (H : Subgroup Γ) (hfg : Group.FG H) (hfix : FixesBoundaryPoint H o) :
    ∃ c ∈ Subgroup.centralizer (H : Set Γ), IsHyperbolicIsometry (fun x : X => c • x) := by
  classical
  obtain ⟨r₀, hr₀⟩ := hfix
  obtain ⟨γ, g, t, σ, ht_nonneg, ht_top, hconj, hσ_line, hσ_unif⟩ :=
    parallel_set_stabilization hact H hfg r₀ hr₀
  rcases hBH with ⟨⟨k₀, _hk₀_pos, hk₀_ord⟩, hsemi⟩
  let K_real : ℝ := (k₀ : ℝ) + 1
  have hk₀_nn : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
  have hK_ge1 : (1 : ℝ) ≤ K_real := by dsimp [K_real]; linarith
  have hK_pos : 0 < K_real := by linarith
  have hK_sq_ge1 : (1 : ℝ) ≤ K_real ^ 2 := by nlinarith
  let R : ℝ := 40000 * K_real ^ 2
  have hR_ge : (40000 : ℝ) ≤ R := by dsimp [R]; nlinarith
  have hR_pos : 0 < R := by linarith
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  obtain ⟨N₀, hN₀⟩ := hσ_unif R 1 zero_lt_one
  let m : ℕ := N₀
  obtain ⟨N₁, hN₁⟩ :=
    Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp ht_top (t m + 2 * R))
  let n : ℕ := max (m + 1) N₁
  have hm_ge : N₀ ≤ m := le_rfl
  have hn_ge0 : N₀ ≤ n := le_trans (Nat.le_succ m) (le_max_left _ _)
  have hn_ge1 : N₁ ≤ n := le_max_right _ _
  let Δ : ℝ := t n - t m
  have hΔ_ge : 2 * R ≤ Δ := by
    have htm_n := hN₁ n hn_ge1
    dsimp [Δ]
    linarith
  have hΔ_pos : 0 < Δ := by linarith
  have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
  let u : Γ := g n * (g m)⁻¹
  let p : X := σ 0
  let x : X := g m • r₀ (mkNNReal (t m) (ht_nonneg m))
  let x' : X := g n • r₀ (mkNNReal (t n) (ht_nonneg n))
  let y : X := g n • r₀ (mkNNReal (t m) (ht_nonneg m))
  let z' : X := g m • r₀ (mkNNReal (t n) (ht_nonneg n))
  have hy_eq : u • x = y := by
    change (g n * (g m)⁻¹) • (g m • r₀ (mkNNReal (t m) (ht_nonneg m))) =
      g n • r₀ (mkNNReal (t m) (ht_nonneg m))
    rw [← mul_smul]
    congr 1
    group
  have hz'_eq : u⁻¹ • x' = z' := by
    change (g n * (g m)⁻¹)⁻¹ • (g n • r₀ (mkNNReal (t n) (ht_nonneg n))) =
      g m • r₀ (mkNNReal (t n) (ht_nonneg n))
    rw [← mul_smul]
    congr 1
    group
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
  have hx_p : dist x p < 1 := by
    have hnn : 0 ≤ t m + 0 := by linarith [ht_nonneg m]
    have h := (hN₀ m hm_ge 0 h0_mem).2 hnn
    have heq : (⟨t m + 0, hnn⟩ : NNReal) = mkNNReal (t m) (ht_nonneg m) := by
      ext
      exact add_zero (t m)
    have hpt : g m • r₀ ⟨t m + 0, hnn⟩ = x :=
      congr_arg (fun v : NNReal => g m • r₀ v) heq
    rw [hpt] at h
    exact h
  have hx'_p : dist x' p < 1 := by
    have hnn : 0 ≤ t n + 0 := by linarith [ht_nonneg n]
    have h := (hN₀ n hn_ge0 0 h0_mem).2 hnn
    have heq : (⟨t n + 0, hnn⟩ : NNReal) = mkNNReal (t n) (ht_nonneg n) := by
      ext
      exact add_zero (t n)
    have hpt : g n • r₀ ⟨t n + 0, hnn⟩ = x' :=
      congr_arg (fun v : NNReal => g n • r₀ v) heq
    rw [hpt] at h
    exact h
  have hx'x : dist x' x < 2 := by
    have htri := dist_triangle x' p x
    rw [dist_comm p x] at htri
    linarith
  have hy_up : dist y (u • p) < 1 := by
    rw [← hy_eq, (hact.2.1 u).dist_eq]
    exact hx_p
  have hz'_uinvp : dist z' (u⁻¹ • p) < 1 := by
    rw [← hz'_eq, (hact.2.1 u⁻¹).dist_eq]
    exact hx'_p
  have hx'y : dist x' y = Δ := by
    have hdist : dist x' y = |t n - t m| :=
      isom_ray_dist r₀ (hact.2.1 (g n)) (t n) (t m) (ht_nonneg n) (ht_nonneg m)
    rw [hdist]
    exact abs_of_pos hΔ_pos
  have hxz' : dist x z' = Δ := by
    have hdist : dist x z' = |t m - t n| :=
      isom_ray_dist r₀ (hact.2.1 (g m)) (t m) (t n) (ht_nonneg m) (ht_nonneg n)
    rw [hdist, abs_sub_comm]
    exact abs_of_pos hΔ_pos
  let L : ℝ := dist p (u • p)
  have hL_def : dist p (u • p) = L := rfl
  have hL_lt : L < Δ + 2 := by
    have ht1 := dist_triangle p x' (u • p)
    have ht2 := dist_triangle x' y (u • p)
    rw [dist_comm p x'] at ht1
    linarith
  have hL_gt : Δ - 2 < L := by
    have ht1 := dist_triangle x' p y
    have ht2 := dist_triangle p (u • p) y
    rw [dist_comm (u • p) y] at ht2
    linarith
  have hL_gt_R : R < L := by linarith
  have hL_pos : 0 < L := by linarith
  have hΔ_lt_2L : Δ < 2 * L := by linarith
  let c₁ : ℝ → X := fun α => g n • r₀ (mkNNReal (max 0 (t n - α * Δ)) (le_max_left 0 _))
  let c₂ : ℝ → X := fun α => g m • r₀ (mkNNReal (max 0 (t m + α * Δ)) (le_max_left 0 _))
  have hc₁ : IsGeodesicSegment x' y c₁ := by
    refine ⟨?_, ?_, fun s hs s' hs' => ?_⟩
    · refine congr_arg (fun v : NNReal => g n • r₀ v) (mkNNReal_ext ?_)
      rw [zero_mul, sub_zero, max_eq_right (ht_nonneg n)]
    · refine congr_arg (fun v : NNReal => g n • r₀ v) (mkNNReal_ext ?_)
      have hsub : t n - 1 * Δ = t m := by change t n - 1 * (t n - t m) = t m; ring
      rw [hsub, max_eq_right (ht_nonneg m)]
    · have hs_nn : 0 ≤ t n - s * Δ := by
        have htm : 0 ≤ t m := ht_nonneg m
        have hs1 : s * Δ ≤ 1 * Δ := mul_le_mul_of_nonneg_right hs.2 (le_of_lt hΔ_pos)
        have hΔ_def : Δ = t n - t m := rfl
        linarith
      have hs'_nn : 0 ≤ t n - s' * Δ := by
        have htm : 0 ≤ t m := ht_nonneg m
        have hs1 : s' * Δ ≤ 1 * Δ := mul_le_mul_of_nonneg_right hs'.2 (le_of_lt hΔ_pos)
        have hΔ_def : Δ = t n - t m := rfl
        linarith
      have hdist : dist (c₁ s) (c₁ s') = |max 0 (t n - s * Δ) - max 0 (t n - s' * Δ)| :=
        isom_ray_dist r₀ (hact.2.1 (g n)) (max 0 (t n - s * Δ)) (max 0 (t n - s' * Δ))
          (le_max_left 0 _) (le_max_left 0 _)
      rw [hdist, hx'y, max_eq_right hs_nn, max_eq_right hs'_nn]
      have hsub : (t n - s * Δ) - (t n - s' * Δ) = -(s - s') * Δ := by ring
      rw [hsub, abs_mul, abs_neg, abs_of_pos hΔ_pos]
  have hc₂ : IsGeodesicSegment x z' c₂ := by
    refine ⟨?_, ?_, fun s hs s' hs' => ?_⟩
    · refine congr_arg (fun v : NNReal => g m • r₀ v) (mkNNReal_ext ?_)
      rw [zero_mul, add_zero, max_eq_right (ht_nonneg m)]
    · refine congr_arg (fun v : NNReal => g m • r₀ v) (mkNNReal_ext ?_)
      have hadd : t m + 1 * Δ = t n := by change t m + 1 * (t n - t m) = t n; ring
      rw [hadd, max_eq_right (ht_nonneg n)]
    · have hs_nn : 0 ≤ t m + s * Δ :=
        add_nonneg (ht_nonneg m) (mul_nonneg hs.1 (le_of_lt hΔ_pos))
      have hs'_nn : 0 ≤ t m + s' * Δ :=
        add_nonneg (ht_nonneg m) (mul_nonneg hs'.1 (le_of_lt hΔ_pos))
      have hdist : dist (c₂ s) (c₂ s') = |max 0 (t m + s * Δ) - max 0 (t m + s' * Δ)| :=
        isom_ray_dist r₀ (hact.2.1 (g m)) (max 0 (t m + s * Δ)) (max 0 (t m + s' * Δ))
          (le_max_left 0 _) (le_max_left 0 _)
      rw [hdist, hxz', max_eq_right hs_nn, max_eq_right hs'_nn]
      have hsub : (t m + s * Δ) - (t m + s' * Δ) = (s - s') * Δ := by ring
      rw [hsub, abs_mul, abs_of_pos hΔ_pos]
  let α₀ : ℝ := R / Δ
  have hα₀_nn : 0 ≤ α₀ := div_nonneg (le_of_lt hR_pos) (le_of_lt hΔ_pos)
  have hα₀_le1 : α₀ ≤ 1 := by
    have hmul : α₀ * Δ ≤ 1 * Δ := by
      change (R / Δ) * Δ ≤ 1 * Δ
      rw [div_mul_cancel₀ R hΔ_ne]
      linarith
    exact le_of_mul_le_mul_right hmul hΔ_pos
  have hα₀_mem : α₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hα₀_nn, hα₀_le1⟩
  have hmR_mem : -R ∈ Set.Icc (-R) R := ⟨le_rfl, by linarith⟩
  have hR_mem : R ∈ Set.Icc (-R) R := ⟨by linarith, le_rfl⟩
  have hc₁_σ : dist (c₁ α₀) (σ (-R)) < 1 := by
    have hnn1 : 0 ≤ t n + (-R) := (hN₀ n hn_ge0 (-R) hmR_mem).1
    have h_tnR : t n - α₀ * Δ = t n + (-R) := by
      change t n - (R / Δ) * Δ = t n + (-R)
      rw [div_mul_cancel₀ R hΔ_ne]
      ring
    have heq : mkNNReal (max 0 (t n - α₀ * Δ)) (le_max_left 0 _) = ⟨t n + (-R), hnn1⟩ := by
      ext
      change max 0 (t n - α₀ * Δ) = t n + (-R)
      rw [h_tnR, max_eq_right hnn1]
    have hc₁_eq : c₁ α₀ = g n • r₀ ⟨t n + (-R), hnn1⟩ :=
      congr_arg (fun v : NNReal => g n • r₀ v) heq
    rw [hc₁_eq]
    exact (hN₀ n hn_ge0 (-R) hmR_mem).2 hnn1
  have hc₂_σ : dist (c₂ α₀) (σ R) < 1 := by
    have hnn2 : 0 ≤ t m + R := (hN₀ m hm_ge R hR_mem).1
    have h_tmR : t m + α₀ * Δ = t m + R := by
      change t m + (R / Δ) * Δ = t m + R
      rw [div_mul_cancel₀ R hΔ_ne]
    have heq : mkNNReal (max 0 (t m + α₀ * Δ)) (le_max_left 0 _) = ⟨t m + R, hnn2⟩ := by
      ext
      change max 0 (t m + α₀ * Δ) = t m + R
      rw [h_tmR, max_eq_right hnn2]
    have hc₂_eq : c₂ α₀ = g m • r₀ ⟨t m + R, hnn2⟩ :=
      congr_arg (fun v : NNReal => g m • r₀ v) heq
    rw [hc₂_eq]
    exact (hN₀ m hm_ge R hR_mem).2 hnn2
  have hσ_2R : dist (σ (-R)) (σ R) = 2 * R := by
    rw [hσ_line (-R) R]
    have hsub : -R - R = -(2 * R) := by ring
    rw [hsub, abs_neg, abs_of_pos (by linarith)]
  have hc₁c₂_gt : 2 * R - 2 < dist (c₁ α₀) (c₂ α₀) := by
    have ht1 := dist_triangle (σ (-R)) (c₁ α₀) (σ R)
    have ht2 := dist_triangle (c₁ α₀) (c₂ α₀) (σ R)
    rw [dist_comm (σ (-R)) (c₁ α₀)] at ht1
    linarith
  have hconv : dist (c₁ α₀) (c₂ α₀) ≤ (1 - α₀) * dist x' x + α₀ * dist y z' :=
    dist_geodesic_convex hact.1 hc₁ hc₂ hα₀_mem
  have hterm1 : (1 - α₀) * dist x' x ≤ 2 := by
    have h1 : (1 - α₀) * dist x' x ≤ (1 - α₀) * 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hx'x) (by linarith)
    linarith
  have h_α_yz : 2 * R - 4 < α₀ * dist y z' := by linarith
  have h_cancel_α : (α₀ * dist y z') * Δ = R * dist y z' := by
    calc (α₀ * dist y z') * Δ
        = (α₀ * Δ) * dist y z' := by ring
      _ = R * dist y z' := by
        change ((R / Δ) * Δ) * dist y z' = R * dist y z'
        rw [div_mul_cancel₀ R hΔ_ne]
  have hR_yz : (2 * R - 4) * Δ < R * dist y z' :=
    lt_of_lt_of_eq (mul_lt_mul_of_pos_right h_α_yz hΔ_pos) h_cancel_α
  have hu2_eq : dist p ((u ^ 2) • p) = dist (u • p) (u⁻¹ • p) := by
    calc dist p ((u ^ 2) • p)
        = dist (u⁻¹ • p) (u⁻¹ • ((u ^ 2) • p)) := ((hact.2.1 u⁻¹).dist_eq _ _).symm
      _ = dist (u⁻¹ • p) (u • p) := by
        congr 1
        rw [sq, ← mul_smul, ← mul_assoc, inv_mul_cancel, one_mul]
      _ = dist (u • p) (u⁻¹ • p) := dist_comm _ _
  have hyz'_le : dist y z' < dist p ((u ^ 2) • p) + 2 := by
    have ht1 := dist_triangle y (u • p) z'
    have ht2 := dist_triangle (u • p) (u⁻¹ • p) z'
    rw [dist_comm (u⁻¹ • p) z'] at ht2
    linarith
  have hR_u2 : (2 * R - 4) * Δ < R * dist p ((u ^ 2) • p) + 2 * R := by
    have hmul : R * dist y z' < R * (dist p ((u ^ 2) • p) + 2) :=
      mul_lt_mul_of_pos_left hyz'_le hR_pos
    have heq : R * (dist p ((u ^ 2) • p) + 2) = R * dist p ((u ^ 2) • p) + 2 * R := by ring
    linarith
  let δ : ℝ := 14 * L / R
  have hδ_pos : 0 < δ := div_pos (by linarith) hR_pos
  have hδ_nn : 0 ≤ δ := le_of_lt hδ_pos
  have hδ_mul_R : δ * R = 14 * L := div_mul_cancel₀ (14 * L) hR_ne
  have hδ_le_L : δ ≤ L := by
    have h1 : δ * 40000 ≤ δ * R := mul_le_mul_of_nonneg_left hR_ge hδ_nn
    linarith
  have h2L_sub_δ : 2 * L - δ ≤ dist p ((u ^ 2) • p) := by
    have hmul : (2 * L - δ) * R = 2 * (L * R) - 14 * L := by
      calc (2 * L - δ) * R
          = 2 * (L * R) - δ * R := by ring
        _ = 2 * (L * R) - 14 * L := by rw [hδ_mul_R]
    have hRL0 : L * R < (Δ + 2) * R := mul_lt_mul_of_pos_right hL_lt hR_pos
    have hRL_eq : (Δ + 2) * R = Δ * R + 2 * R := by ring
    have hu2_exp1 : (2 * R - 4) * Δ = 2 * (Δ * R) - 4 * Δ := by ring
    have hu2_exp2 : R * dist p ((u ^ 2) • p) = dist p ((u ^ 2) • p) * R := by ring
    have hineq : (2 * L - δ) * R ≤ dist p ((u ^ 2) • p) * R := by linarith
    exact le_of_mul_le_mul_right hineq hR_pos
  let B_sqrt : ℝ := L / (50 * K_real)
  have h50K_pos : 0 < 50 * K_real := by linarith
  have h50K_ne : 50 * K_real ≠ 0 := ne_of_gt h50K_pos
  have hB_nn : 0 ≤ B_sqrt := div_nonneg (le_of_lt hL_pos) (le_of_lt h50K_pos)
  have hB_mul : B_sqrt * (50 * K_real) = L := div_mul_cancel₀ L h50K_ne
  have hR_def : R = 40000 * K_real ^ 2 := rfl
  have hB_sq : B_sqrt ^ 2 * R = 16 * L ^ 2 := by
    calc B_sqrt ^ 2 * R
        = 16 * (B_sqrt * (50 * K_real)) * (B_sqrt * (50 * K_real)) := by rw [hR_def]; ring
      _ = 16 * L * L := by rw [hB_mul]
      _ = 16 * L ^ 2 := by ring
  have hLδ_mul : (L * δ) * R = 14 * L ^ 2 := by
    calc (L * δ) * R
        = L * (δ * R) := by ring
      _ = L * (14 * L) := by rw [hδ_mul_R]
      _ = 14 * L ^ 2 := by ring
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
  have hLδ_le : L * δ ≤ B_sqrt ^ 2 := by
    have hmul : (L * δ) * R ≤ B_sqrt ^ 2 * R := by linarith
    exact le_of_mul_le_mul_right hmul hR_pos
  have hsqrt_le : Real.sqrt (L * δ) ≤ B_sqrt := (Real.sqrt_le_left hB_nn).mpr hLδ_le
  have heps : 16 * (k₀ : ℝ) * L * Real.sqrt (L * δ) + 2 * L * δ < L ^ 2 := by
    have hk₀_le_K : (k₀ : ℝ) ≤ K_real := by
      have hK_def : K_real = (k₀ : ℝ) + 1 := rfl
      linarith
    have hsqrt_nn : 0 ≤ Real.sqrt (L * δ) := Real.sqrt_nonneg (L * δ)
    have ht1_le : 16 * (k₀ : ℝ) * L * Real.sqrt (L * δ) ≤ 16 * K_real * L * B_sqrt := by
      have h1 : 16 * (k₀ : ℝ) * L ≤ 16 * K_real * L :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hL_pos)
      have h16KL_nn : 0 ≤ 16 * K_real * L :=
        mul_nonneg (by linarith) (le_of_lt hL_pos)
      exact le_trans (mul_le_mul_of_nonneg_right h1 hsqrt_nn)
        (mul_le_mul_of_nonneg_left hsqrt_le h16KL_nn)
    have ht1_50 : 50 * (16 * K_real * L * B_sqrt) = 16 * L ^ 2 := by
      calc 50 * (16 * K_real * L * B_sqrt)
          = 16 * L * (B_sqrt * (50 * K_real)) := by ring
        _ = 16 * L * L := by rw [hB_mul]
        _ = 16 * L ^ 2 := by ring
    have ht2_50 : 50 * (2 * L * δ) ≤ L ^ 2 := by
      have hmulR : (50 * (2 * L * δ)) * R = 1400 * L ^ 2 := by
        calc (50 * (2 * L * δ)) * R
            = 100 * ((L * δ) * R) := by ring
          _ = 100 * (14 * L ^ 2) := by rw [hLδ_mul]
          _ = 1400 * L ^ 2 := by ring
      have hL2R : L ^ 2 * 40000 ≤ L ^ 2 * R :=
        mul_le_mul_of_nonneg_left hR_ge (le_of_lt hL2_pos)
      have hcmp : (50 * (2 * L * δ)) * R ≤ L ^ 2 * R := by linarith
      exact le_of_mul_le_mul_right hcmp hR_pos
    linarith
  have hu_pow_ne : ∀ k : ℕ, 1 ≤ k → k ≤ k₀ → u ^ k ≠ 1 :=
    pow_ne_one_of_near_geodesic (K := k₀) (u := u) (p := p)
      hact.1 hact.2.1 hL_pos hδ_nn hδ_le_L hL_def h2L_sub_δ heps
  have hu_inf_ord : ∀ k : ℕ, 0 < k → u ^ k ≠ 1 := by
    intro k hk hu_eq
    obtain ⟨m', hm'_pos, hm'_le, hm'_eq⟩ := hk₀_ord u ⟨k, hk, hu_eq⟩
    exact hu_pow_ne m' hm'_pos hm'_le hm'_eq
  have hu_pow_inj : Function.Injective (fun k : ℕ => u ^ k) := by
    intro a b hab
    have hab_eq : u ^ a = u ^ b := hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exfalso
      have hba : a + (b - a) = b := Nat.add_sub_of_le (le_of_lt hlt)
      have hpow : u ^ a * 1 = u ^ a * u ^ (b - a) := by
        rw [mul_one, ← pow_add, hba]
        exact hab_eq
      exact hu_inf_ord (b - a) (Nat.sub_pos_of_lt hlt) (mul_left_cancel hpow).symm
    · rfl
    · exfalso
      have hab' : b + (a - b) = a := Nat.add_sub_of_le (le_of_lt hgt)
      have hpow : u ^ b * u ^ (a - b) = u ^ b * 1 := by
        rw [mul_one, ← pow_add, hab']
        exact hab_eq
      exact hu_inf_ord (a - b) (Nat.sub_pos_of_lt hgt) (mul_left_cancel hpow)
  have hu_hyp : IsHyperbolicIsometry (fun z : X => u • z) := by
    rcases hsemi u with ⟨_, x₀, hx₀⟩ | hhyp
    · exfalso
      have hx₀_eq : u • x₀ = x₀ := hx₀
      have hfix_pow : ∀ k : ℕ, (u ^ k) • x₀ = x₀ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_smul, ih]
          exact hx₀_eq
      let T₀ : Set Γ :=
        {g' : Γ | ((fun z : X => g' • z) '' ({x₀} : Set X) ∩ ({x₀} : Set X)).Nonempty}
      have : Finite T₀ := (hact.2.2.1 ({x₀} : Set X) isCompact_singleton).to_subtype
      have hmem_T₀ : ∀ k : ℕ, u ^ k ∈ T₀ :=
        fun k => ⟨x₀, ⟨x₀, rfl, hfix_pow k⟩, rfl⟩
      let ι_pow : ℕ → T₀ := fun k => ⟨u ^ k, hmem_T₀ k⟩
      have hι_inj : Function.Injective ι_pow :=
        fun a b hab => hu_pow_inj (congr_arg Subtype.val hab)
      have : Finite ℕ := Finite.of_injective ι_pow hι_inj
      exact not_finite ℕ
    · exact hhyp
  let c : Γ := γ⁻¹ * u * γ
  have hc_def : c = γ⁻¹ * u * γ := rfl
  have hu_def : u = g n * (g m)⁻¹ := rfl
  have hc_cent : c ∈ Subgroup.centralizer (H : Set Γ) := by
    rw [Subgroup.mem_centralizer_iff]
    intro h_el hh
    have h_u_conj : u * (γ * h_el * γ⁻¹) * u⁻¹ = γ * h_el * γ⁻¹ := by
      have hm_c := hconj m ⟨h_el, hh⟩
      have hn_c := hconj n ⟨h_el, hh⟩
      calc u * (γ * h_el * γ⁻¹) * u⁻¹
          = (g n * (g m)⁻¹) * (g m * h_el * (g m)⁻¹) * (g n * (g m)⁻¹)⁻¹ := by
            rw [hu_def, ← hm_c]
        _ = g n * h_el * (g n)⁻¹ := by group
        _ = γ * h_el * γ⁻¹ := hn_c
    calc h_el * c
        = γ⁻¹ * (γ * h_el * γ⁻¹) * u * γ := by rw [hc_def]; group
      _ = γ⁻¹ * (u * (γ * h_el * γ⁻¹) * u⁻¹) * u * γ := by rw [h_u_conj]
      _ = c * h_el := by rw [hc_def]; group
  rcases hu_hyp with ⟨_, σ_u, τ, hσ_u_line, hτ_pos, hσ_u_trans⟩
  refine ⟨c, hc_cent, hact.2.1 c, fun s => γ⁻¹ • σ_u s, τ, ?_, hτ_pos, ?_⟩
  · intro s₁ s₂
    rw [(hact.2.1 γ⁻¹).dist_eq]
    exact hσ_u_line s₁ s₂
  · intro s
    have hu_trans : u • σ_u s = σ_u (s + τ) := hσ_u_trans s
    calc c • (γ⁻¹ • σ_u s)
        = (c * γ⁻¹) • σ_u s := (mul_smul c γ⁻¹ _).symm
      _ = (γ⁻¹ * u) • σ_u s := by
        congr 1
        rw [hc_def]
        group
      _ = γ⁻¹ • (u • σ_u s) := mul_smul γ⁻¹ u _
      _ = γ⁻¹ • σ_u (s + τ) := by rw [hu_trans]

/-- Lemma 4.1(2) (`lem:cocompact_D` part 2): If `H ≤ Γ` is finitely generated and its
centralizer `C_Γ(H)` is infinite, then `H` fixes a point in `∂X` and `C_Γ(H)` contains a
hyperbolic element. -/
theorem lemma_4_1_inf_centralizer {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] (o : X) (hact : IsGeometricAction Γ X)
    (hBH : BridsonHaefligerGeometricBounds Γ X)
    (H : Subgroup Γ) (hfg : Group.FG H)
    (hinf : (Subgroup.centralizer (H : Set Γ) : Set Γ).Infinite) :
    FixesBoundaryPoint H o ∧
    ∃ c ∈ Subgroup.centralizer (H : Set Γ), IsHyperbolicIsometry (fun x : X => c • x) := by
  classical
  obtain ⟨S, hS_cl, hS_fin⟩ := (Subgroup.fg_iff H).mp hfg
  have hSH : S ⊆ (H : Set Γ) := by
    rw [← hS_cl]
    exact Subgroup.subset_closure
  let F_set : Finset Γ := hS_fin.toFinset
  let R : ℝ := ∑ s ∈ F_set, dist o (s • o)
  have hR_le : ∀ s ∈ S, dist o (s • o) ≤ R := by
    intro s hs
    exact Finset.single_le_sum (f := fun s : Γ => dist o (s • o))
      (fun _ _ => dist_nonneg) (hS_fin.mem_toFinset.mpr hs)
  let D_set : Set X := {x : X | ∀ s ∈ S, dist x (s • x) ≤ R}
  have hD_cc : IsClosedConvex D_set :=
    isClosedConvex_displacement_sublevel hact.1 hact.2.1 S R
  have ho_D : o ∈ D_set := fun s hs => hR_le s hs
  have hcent_D : ∀ g ∈ Subgroup.centralizer (H : Set Γ), g • o ∈ D_set := by
    intro g hg s hs
    have hcomm : s * g = g * s := hg s (hSH hs)
    calc dist (g • o) (s • (g • o))
        = dist (g • o) ((s * g) • o) := by rw [mul_smul]
      _ = dist (g • o) ((g * s) • o) := by rw [hcomm]
      _ = dist (g • o) (g • (s • o)) := by rw [mul_smul]
      _ = dist o (s • o) := (hact.2.1 g).dist_eq _ _
      _ ≤ R := hR_le s hs
  have hD_unb : ∀ M : ℝ, ∃ x ∈ D_set, M ≤ dist o x := by
    intro M
    by_contra h_not
    have h_bdd : ∀ x ∈ D_set, dist o x < M :=
      fun x hx => lt_of_not_ge fun hge => h_not ⟨x, hx, hge⟩
    let B : Set X := Metric.closedBall o (max 0 M)
    have ho_B : o ∈ B := by
      rw [Metric.mem_closedBall, dist_self]
      exact le_max_left 0 M
    have hsub : (Subgroup.centralizer (H : Set Γ) : Set Γ) ⊆
        {g : Γ | ((fun x : X => g • x) '' B ∩ B).Nonempty} := by
      intro g hg
      have hgo_B : g • o ∈ B := by
        rw [Metric.mem_closedBall, dist_comm]
        exact le_trans (le_of_lt (h_bdd (g • o) (hcent_D g hg))) (le_max_right 0 M)
      exact ⟨g • o, ⟨o, ho_B, rfl⟩, hgo_B⟩
    have hfin := (hact.2.2.1 B (isCompact_closedBall o (max 0 M))).subset hsub
    exact hinf hfin
  choose x_seq hx_seq using fun n : ℕ => hD_unb ((n : ℝ) + 1)
  have hL_ge : ∀ n : ℕ, (n : ℝ) + 1 ≤ dist o (x_seq n) := fun n => (hx_seq n).2
  have hL_pos : ∀ n : ℕ, 0 < dist o (x_seq n) := by
    intro n
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith [hL_ge n]
  choose η hη using fun n : ℕ => hact.1.1 o (x_seq n)
  let F : ℕ → ℝ → X := fun n s => η n (max 0 (min 1 (s / dist o (x_seq n))))
  have hclamp_mem : ∀ x : ℝ, max 0 (min 1 x) ∈ Set.Icc (0 : ℝ) 1 :=
    fun x => ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
  have hF_D : ∀ (n : ℕ) (s : ℝ), F n s ∈ D_set :=
    fun n s => hD_cc.2 o ho_D (x_seq n) (hx_seq n).1 (η n) (hη n) _ (hclamp_mem _)
  have hF_zero : ∀ n : ℕ, F n 0 = o := by
    intro n
    change η n (max 0 (min 1 (0 / dist o (x_seq n)))) = o
    rw [zero_div, min_eq_right zero_le_one, max_eq_right le_rfl]
    exact (hη n).1
  have hF_lip : ∀ (n : ℕ) (s₁ s₂ : ℝ), dist (F n s₁) (F n s₂) ≤ |s₁ - s₂| := by
    intro n s₁ s₂
    let L_n : ℝ := dist o (x_seq n)
    have hLn_pos : 0 < L_n := hL_pos n
    change dist (η n (max 0 (min 1 (s₁ / L_n)))) (η n (max 0 (min 1 (s₂ / L_n)))) ≤ |s₁ - s₂|
    rw [(hη n).2.2 _ (hclamp_mem _) _ (hclamp_mem _)]
    calc |max 0 (min 1 (s₁ / L_n)) - max 0 (min 1 (s₂ / L_n))| * L_n
        ≤ |s₁ / L_n - s₂ / L_n| * L_n :=
          mul_le_mul_of_nonneg_right (abs_clamp_sub_le _ _) (le_of_lt hLn_pos)
      _ = |s₁ - s₂| := by
        rw [← sub_div, abs_div, abs_of_pos hLn_pos, div_mul_cancel₀ _ (ne_of_gt hLn_pos)]
  have hF_bdd : ∀ n : ℕ, dist (F n 0) o ≤ 0 := by
    intro n
    rw [hF_zero n, dist_self]
  obtain ⟨ψ, σ, hψ_mono, hσ_lim, _⟩ := extract_1lip_limit o F hF_lip 0 hF_bdd
  have hσ_zero : σ 0 = o := by
    have hconst : Filter.Tendsto (fun n : ℕ => F (ψ n) 0) Filter.atTop (nhds o) := by
      simp_rw [hF_zero]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hσ_lim 0) hconst
  have hσ_dist : ∀ s t : NNReal, dist (σ (s : ℝ)) (σ (t : ℝ)) = |(s : ℝ) - (t : ℝ)| := by
    intro s t
    obtain ⟨N, hN⟩ := exists_nat_ge (max (s : ℝ) (t : ℝ))
    have hev : (fun n : ℕ => dist (F (ψ n) (s : ℝ)) (F (ψ n) (t : ℝ))) =ᶠ[Filter.atTop]
        fun _ : ℕ => |(s : ℝ) - (t : ℝ)| := by
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      let L_n : ℝ := dist o (x_seq (ψ n))
      have hLn_pos : 0 < L_n := hL_pos (ψ n)
      have hψn_ge : (N : ℝ) ≤ (ψ n : ℝ) := by
        exact_mod_cast le_trans hn (hψ_mono.id_le n)
      have hLn_ge : max (s : ℝ) (t : ℝ) ≤ L_n := by
        have h1 := hL_ge (ψ n)
        linarith
      have hs_le : (s : ℝ) ≤ L_n := le_trans (le_max_left _ _) hLn_ge
      have ht_le : (t : ℝ) ≤ L_n := le_trans (le_max_right _ _) hLn_ge
      have hs_div1 : (s : ℝ) / L_n ≤ 1 := by
        have hmul : ((s : ℝ) / L_n) * L_n ≤ 1 * L_n := by
          rw [div_mul_cancel₀ _ (ne_of_gt hLn_pos), one_mul]
          exact hs_le
        nlinarith
      have ht_div1 : (t : ℝ) / L_n ≤ 1 := by
        have hmul : ((t : ℝ) / L_n) * L_n ≤ 1 * L_n := by
          rw [div_mul_cancel₀ _ (ne_of_gt hLn_pos), one_mul]
          exact ht_le
        nlinarith
      have hs_div0 : 0 ≤ (s : ℝ) / L_n := div_nonneg s.2 (le_of_lt hLn_pos)
      have ht_div0 : 0 ≤ (t : ℝ) / L_n := div_nonneg t.2 (le_of_lt hLn_pos)
      change dist (η (ψ n) (max 0 (min 1 ((s : ℝ) / L_n))))
        (η (ψ n) (max 0 (min 1 ((t : ℝ) / L_n)))) = |(s : ℝ) - (t : ℝ)|
      rw [(hη (ψ n)).2.2 _ (hclamp_mem _) _ (hclamp_mem _)]
      rw [min_eq_right hs_div1, max_eq_right hs_div0,
          min_eq_right ht_div1, max_eq_right ht_div0,
          ← sub_div, abs_div, abs_of_pos hLn_pos, div_mul_cancel₀ _ (ne_of_gt hLn_pos)]
    have hd : Filter.Tendsto (fun n : ℕ => dist (F (ψ n) (s : ℝ)) (F (ψ n) (t : ℝ))) Filter.atTop
        (nhds (dist (σ (s : ℝ)) (σ (t : ℝ)))) := (hσ_lim (s : ℝ)).dist (hσ_lim (t : ℝ))
    exact tendsto_nhds_unique (hd.congr' hev) tendsto_const_nhds
  let ξ : GeodesicRay o :=
    { toFun := fun t => σ (t : ℝ)
      map_zero' := by
        rw [NNReal.coe_zero]
        exact hσ_zero
      dist_eq := hσ_dist }
  have hξ_D : ∀ t : NNReal, ξ t ∈ D_set :=
    fun t => hD_cc.1.mem_of_tendsto (hσ_lim (t : ℝ))
      (Filter.Eventually.of_forall fun n => hF_D (ψ n) (t : ℝ))
  let BSub : Subgroup Γ :=
    { carrier := {g : Γ | BoundaryFixes g ξ}
      one_mem' := ⟨0, fun t => by simp⟩
      mul_mem' := fun {a b} ⟨Ca, hCa⟩ ⟨Cb, hCb⟩ =>
        ⟨Ca + Cb, fun t => by
          calc dist (ξ t) ((a * b) • ξ t)
              ≤ dist (ξ t) (a • ξ t) + dist (a • ξ t) ((a * b) • ξ t) := dist_triangle _ _ _
            _ = dist (ξ t) (a • ξ t) + dist (ξ t) (b • ξ t) := by
              rw [mul_smul, (hact.2.1 a).dist_eq]
            _ ≤ Ca + Cb := add_le_add (hCa t) (hCb t)⟩
      inv_mem' := fun {a} ⟨Ca, hCa⟩ =>
        ⟨Ca, fun t => by
          calc dist (ξ t) (a⁻¹ • ξ t)
              = dist (a • ξ t) (a • (a⁻¹ • ξ t)) := ((hact.2.1 a).dist_eq _ _).symm
            _ = dist (a • ξ t) (ξ t) := by rw [smul_inv_smul]
            _ = dist (ξ t) (a • ξ t) := dist_comm _ _
            _ ≤ Ca := hCa t⟩ }
  have hSB : S ⊆ (BSub : Set Γ) := fun s hs => ⟨R, fun t => hξ_D t s hs⟩
  have hHB : H ≤ BSub := by
    rw [← hS_cl]
    exact (Subgroup.closure_le BSub).mpr hSB
  have hfix : FixesBoundaryPoint H o := ⟨ξ, fun h => hHB h.2⟩
  exact ⟨hfix, lemma_4_1_fixed hact hBH H hfg hfix⟩

/-- Proposition 4.2(1) (`prop:minset_quotient` part 1): In a Flat Torus splitting
`Min(A) = ℝ^d × Y`, any `r`-flat in `Y` extends to a `(d + r)`-flat in `X`, so
`flat_rank(Y) ≤ flat_rank(X) - d`. -/
theorem proposition_4_2_flat_rank {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] {A : Subgroup Γ} {d n : ℕ}
    (FT : FlatTorusSplitting (X := X) A d) (hX : HasFlatRankLE X n) :
    ∀ r : ℕ, ∀ f : EuclideanSpace ℝ (Fin r) → FT.Y,
      @IsFlat FT.Y FT.instMetricY r f → d + r ≤ n := by
  intro r f hf
  let _ : MetricSpace FT.Y := FT.instMetricY
  let proj₁ : EuclideanSpace ℝ (Fin (d + r)) → EuclideanSpace ℝ (Fin d) :=
    fun w => WithLp.toLp 2 (fun i : Fin d => w (Fin.castAdd r i))
  let proj₂ : EuclideanSpace ℝ (Fin (d + r)) → EuclideanSpace ℝ (Fin r) :=
    fun w => WithLp.toLp 2 (fun j : Fin r => w (Fin.natAdd d j))
  let F : EuclideanSpace ℝ (Fin (d + r)) → X := fun w => FT.embed (proj₁ w) (f (proj₂ w))
  apply hX (d + r) F
  rw [IsFlat, isometry_iff_dist_eq]
  intro w₁ w₂
  have hf_isom : Isometry f := hf
  have hf_dist : dist (f (proj₂ w₁)) (f (proj₂ w₂)) = dist (proj₂ w₁) (proj₂ w₂) :=
    hf_isom.dist_eq (proj₂ w₁) (proj₂ w₂)
  have hsq : dist (F w₁) (F w₂) ^ 2 = dist w₁ w₂ ^ 2 := by
    calc dist (F w₁) (F w₂) ^ 2
        = dist (proj₁ w₁) (proj₁ w₂) ^ 2 + dist (f (proj₂ w₁)) (f (proj₂ w₂)) ^ 2 :=
          FT.embed_dist_sq _ _ _ _
      _ = dist (proj₁ w₁) (proj₁ w₂) ^ 2 + dist (proj₂ w₁) (proj₂ w₂) ^ 2 := by
          rw [hf_dist]
      _ = (∑ i : Fin d, dist (w₁ (Fin.castAdd r i)) (w₂ (Fin.castAdd r i)) ^ 2) +
            (∑ j : Fin r, dist (w₁ (Fin.natAdd d j)) (w₂ (Fin.natAdd d j)) ^ 2) := by
          rw [EuclideanSpace.dist_sq_eq (proj₁ w₁) (proj₁ w₂),
              EuclideanSpace.dist_sq_eq (proj₂ w₁) (proj₂ w₂)]
      _ = ∑ k : Fin (d + r), dist (w₁ k) (w₂ k) ^ 2 :=
          (Fin.sum_univ_add (fun k : Fin (d + r) => dist (w₁ k) (w₂ k) ^ 2)).symm
      _ = dist w₁ w₂ ^ 2 := (EuclideanSpace.dist_sq_eq w₁ w₂).symm
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

/-- Proposition 4.2(2) (`prop:minset_quotient` part 2): In a Flat Torus splitting
`Min(A) = ℝ^d × Y` for `A ≅ ℤ^d ≤ Γ`, the induced quotient action of `Q = C_Γ(A) / A` on
the transverse factor `Y` is geometric (CAT(0), isometric, properly discontinuous, cocompact). -/
theorem proposition_4_2_quotient_geometric {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] (hact : IsGeometricAction Γ X)
    {A : Subgroup Γ} {d : ℕ} (FT : FlatTorusSplitting (X := X) A d) :
    @IsGeometricAction
      ((Subgroup.centralizer (A : Set Γ)) ⧸ (A.subgroupOf (Subgroup.centralizer (A : Set Γ))))
      FT.Y _ FT.instMetricY FT.quotAction := by
  classical
  let _ := FT.instMetricY
  let _ := FT.instProperY
  let _ := FT.instNonemptyY
  let _ := FT.quotAction
  let C : Subgroup Γ := Subgroup.centralizer (A : Set Γ)
  let A_sub : Subgroup C := A.subgroupOf C
  let Q := C ⧸ A_sub
  -- `A` is abelian (since `A ≃* Multiplicative (Fin d → ℤ)`), so `A ≤ C`!
  have hA_comm : ∀ a b : A, a * b = b * a := fun a b =>
    FT.isoZ.injective (by rw [map_mul, map_mul, mul_comm])
  have hA_in_C : ∀ a : A, a.1 ∈ C := fun a b hb => by
    have h := congrArg Subtype.val (hA_comm ⟨b, hb⟩ a)
    exact h
  have hvec_one : FT.vec 1 = 0 := by
    have h := FT.vec_add 1 1
    rw [mul_one] at h
    have : FT.vec 1 + FT.vec 1 = FT.vec 1 + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel this
  have hvec_inv : ∀ a : A, FT.vec a⁻¹ = - FT.vec a := fun a => by
    have h := FT.vec_add a a⁻¹
    rw [mul_inv_cancel, hvec_one] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  -- `FT.embed` is continuous from `ℝ^d × FT.Y` to `X`
  have hembed_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × FT.Y => FT.embed p.1 p.2) := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => ?_).continuous
    have hsq := FT.embed_dist_sq p.1 q.1 p.2 q.2
    have h1 : dist p.1 q.1 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_left _ _
    have h2 : dist p.2 q.2 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_right _ _
    change dist (FT.embed p.1 p.2) (FT.embed q.1 q.2) ≤ 2 * max (dist p.1 q.1) (dist p.2 q.2)
    have hm : 0 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_trans dist_nonneg h1
    nlinarith [dist_nonneg (x := FT.embed p.1 p.2) (y := FT.embed q.1 q.2),
      dist_nonneg (x := p.1) (y := q.1), dist_nonneg (x := p.2) (y := q.2)]
  -- Part 1 & 2: `FT.Y` is CAT(0) and `Q` acts by isometries
  refine ⟨FT.cat0Y, ?_, ?_, ?_⟩
  · intro q
    refine Quotient.inductionOn' q fun g => FT.C_act_Y_isom g
  · -- Part 3: Proper discontinuity of `Q ↷ FT.Y`
    intro K hK
    obtain ⟨B, hB_comp, hB_cov⟩ := FT.lattice_fund_domain
    obtain ⟨_, x₀, hx₀B, _⟩ := hB_cov 0
    let BK : Set X := (fun p : EuclideanSpace ℝ (Fin d) × FT.Y => FT.embed p.1 p.2) '' (B ×ˢ K)
    have hBK_comp : IsCompact BK := (hB_comp.prod hK).image hembed_cont
    have hfin_Γ : {g : Γ | ((fun x : X => g • x) '' BK ∩ BK).Nonempty}.Finite :=
      hact.2.2.1 BK hBK_comp
    have hfin_C : {g : C | ((fun x : X => g.1 • x) '' BK ∩ BK).Nonempty}.Finite :=
      hfin_Γ.preimage (f := (Subtype.val : C → Γ)) Subtype.val_injective.injOn
    have hsub : {q : Q | ((fun y : FT.Y => q • y) '' K ∩ K).Nonempty} ⊆
        QuotientGroup.mk '' {g : C | ((fun x : X => g.1 • x) '' BK ∩ BK).Nonempty} := by
      intro q hq
      rcases hq with ⟨y₁, ⟨y₀, hy₀K, hqy⟩, hy₁K⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hgy : FT.C_act_Y.smul g y₀ = y₁ := hqy
      obtain ⟨a, b, hbB, hab⟩ := hB_cov (FT.C_act_E.smul g x₀)
      let g' : C := ⟨a⁻¹.1, hA_in_C a⁻¹⟩ * g
      refine ⟨g', ?_, ?_⟩
      · refine ⟨FT.embed b y₁, ⟨FT.embed x₀ y₀, ⟨(x₀, y₀), ⟨hx₀B, hy₀K⟩, rfl⟩, ?_⟩,
          ⟨(b, y₁), ⟨hbB, hy₁K⟩, rfl⟩⟩
        dsimp only
        rw [FT.C_action g' x₀ y₀]
        have hE : FT.C_act_E.smul g' x₀ = b := by
          have h1 : FT.C_act_E.smul g' x₀ =
              FT.C_act_E.smul ⟨a⁻¹.1, hA_in_C a⁻¹⟩ (FT.C_act_E.smul g x₀) :=
            FT.C_act_E.mul_smul ⟨a⁻¹.1, hA_in_C a⁻¹⟩ g x₀
          have h2 := FT.C_act_A_eq_E a⁻¹ (hA_in_C a⁻¹) (FT.C_act_E.smul g x₀)
          rw [h1, h2, hvec_inv a, ← hab]
          abel
        have hY : FT.C_act_Y.smul g' y₀ = y₁ := by
          have h1 : FT.C_act_Y.smul g' y₀ =
              FT.C_act_Y.smul ⟨a⁻¹.1, hA_in_C a⁻¹⟩ (FT.C_act_Y.smul g y₀) :=
            FT.C_act_Y.mul_smul ⟨a⁻¹.1, hA_in_C a⁻¹⟩ g y₀
          have h2 := FT.C_act_A_triv_Y a⁻¹ (hA_in_C a⁻¹) (FT.C_act_Y.smul g y₀)
          rw [h1, h2, hgy]
        rw [hE, hY]
      · apply QuotientGroup.eq.mpr
        change g'⁻¹ * g ∈ A_sub
        have hmul : g'⁻¹ * g = ⟨a.1, hA_in_C a⟩ := by
          ext; dsimp only [g']
          have hcomm : a.1 * g.1 = g.1 * a.1 := g.2 a.1 a.2
          change (a.1⁻¹ * g.1)⁻¹ * g.1 = a.1
          calc (a.1⁻¹ * g.1)⁻¹ * g.1 = g.1⁻¹ * (a.1 * g.1) := by group
            _ = g.1⁻¹ * (g.1 * a.1) := by rw [hcomm]
            _ = a.1 := by group
        rw [hmul]
        exact a.2
    exact (hfin_C.image QuotientGroup.mk).subset hsub
  · -- Part 4: Cocompactness of `Q ↷ FT.Y`
    obtain ⟨K₀, hK₀_comp, hK₀_cov⟩ := hact.2.2.2
    let basis : Fin d → A := fun i => FT.isoZ.symm (Multiplicative.ofAdd (Pi.single i 1))
    -- Every element `c ∈ Γ` commuting with `basis i` for all `i : Fin d` lies in `C = C_Γ(A)`!
    have hcomm_of_basis : ∀ c : Γ, (∀ i : Fin d, (basis i).1 * c = c * (basis i).1) → c ∈ C := by
      let _ : CommGroup A := { mul_comm := hA_comm }
      intro c hc a ha
      let v : Fin d → ℤ := Multiplicative.toAdd (FT.isoZ ⟨a, ha⟩)
      have ha_prod : (⟨a, ha⟩ : A) = ∏ i : Fin d, (basis i) ^ (v i) := by
        apply FT.isoZ.injective
        rw [map_prod]
        have h1 : ∀ i : Fin d, FT.isoZ ((basis i) ^ (v i)) =
            Multiplicative.ofAdd (v i • Pi.single (M := fun _ : Fin d => ℤ) i (1 : ℤ)) := by
          intro i
          rw [map_zpow]
          dsimp only [basis]
          rw [FT.isoZ.apply_symm_apply, ← ofAdd_zsmul]
        simp_rw [h1, ← ofAdd_sum]
        apply Multiplicative.toAdd.injective
        rw [toAdd_ofAdd]
        ext j
        simp [Pi.single_apply, v]
      have hcomm_sub : ∀ (a' : A), (a'.1 * c = c * a'.1) → ((a' ^ (0 : ℤ)).1 * c = c * (a' ^ (0 : ℤ)).1) := by
        intro _ _; simp
      -- Commuting elements form a subgroup `S_c` of `A` containing every `basis i`
      have hcomm_pow : ∀ (x : A) (k : ℤ), x.1 * c = c * x.1 → (x ^ k).1 * c = c * (x ^ k).1 := by
        intro x k hx
        have hcomm_z : Commute x.1 c := hx
        exact hcomm_z.zpow_left k
      have hcomm_finset : ∀ (s : Finset (Fin d)),
          ((∏ i ∈ s, (basis i) ^ (v i) : A) : Γ) * c = c * ((∏ i ∈ s, (basis i) ^ (v i) : A) : Γ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert i t hi ih =>
          rw [Finset.prod_insert hi]
          change ((basis i ^ v i : A).1 * (∏ j ∈ t, basis j ^ v j : A).1) * c =
            c * ((basis i ^ v i : A).1 * (∏ j ∈ t, basis j ^ v j : A).1)
          rw [mul_assoc, ih, ← mul_assoc, hcomm_pow (basis i) (v i) (hc i), mul_assoc]
      have hval : a = (∏ i : Fin d, (basis i) ^ (v i) : A).1 := congrArg Subtype.val ha_prod
      rw [hval]
      exact hcomm_finset Finset.univ
    -- Bound `K₀` inside a closed ball around some `p₀ : X`
    obtain ⟨p₀⟩ := ‹Nonempty X›
    obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall p₀).mp hK₀_comp.isBounded
    let R_tot : ℝ := max R₀ 0 + ∑ i : Fin d, ‖FT.vec (basis i)‖
    let B_big : Set X := Metric.closedBall p₀ R_tot
    have hB_big_comp : IsCompact B_big := isCompact_closedBall p₀ R_tot
    have hS_conj_fin : {u : Γ | ((fun x : X => u • x) '' B_big ∩ B_big).Nonempty}.Finite :=
      hact.2.2.1 B_big hB_big_comp
    -- For every `x ∈ MinSet A`, choose `h_x : Γ` with `h_x • x ∈ K₀`
    have hex_h : ∀ x : MinSet A, ∃ h : Γ, h • x.1 ∈ K₀ := by
      intro x
      obtain ⟨g, k, hkK₀, hgx⟩ := hK₀_cov x.1
      refine ⟨g⁻¹, ?_⟩
      rw [← hgx, inv_smul_smul]
      exact hkK₀
    choose h_of hh_of using hex_h
    -- The conjugacy tuple `i ↦ h_of x * (basis i).1 * (h_of x)⁻¹` takes values in a finite set!
    let tup : MinSet A → (Fin d → Γ) := fun x i => h_of x * (basis i).1 * (h_of x)⁻¹
    have htup_in : ∀ (x : MinSet A) (i : Fin d),
        tup x i ∈ {u : Γ | ((fun z : X => u • z) '' B_big ∩ B_big).Nonempty} := by
      intro x i
      let k : X := h_of x • x.1
      have hkK₀ : k ∈ K₀ := hh_of x
      have hk_R₀ : dist k p₀ ≤ max R₀ 0 := le_trans (Metric.mem_closedBall.mp (hR₀ hkK₀)) (le_max_left _ _)
      have hsum_nn : 0 ≤ ∑ j : Fin d, ‖FT.vec (basis j)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hk_big : k ∈ B_big := by
        rw [Metric.mem_closedBall]; dsimp only [R_tot]; linarith
      have hdist_step : dist k (tup x i • k) = ‖FT.vec (basis i)‖ := by
        have hstep : tup x i • k = h_of x • ((basis i).1 • x.1) := by
          dsimp only [tup, k]
          rw [← mul_smul, ← mul_smul]
          congr 1; group
        rw [hstep, (hact.2.1 (h_of x)).dist_eq, x.2 (basis i), FT.vec_norm_eq_tau (basis i)]
      have hstep_big : tup x i • k ∈ B_big := by
        rw [Metric.mem_closedBall]
        have hle_i : ‖FT.vec (basis i)‖ ≤ ∑ j : Fin d, ‖FT.vec (basis j)‖ :=
          Finset.single_le_sum (fun j _ => norm_nonneg (FT.vec (basis j))) (Finset.mem_univ i)
        have htri := dist_triangle (tup x i • k) k p₀
        rw [dist_comm (tup x i • k) k, hdist_step] at htri
        dsimp only [R_tot]; linarith
      exact ⟨tup x i • k, ⟨k, hk_big, rfl⟩, hstep_big⟩
    have hfin_tups : (Set.range tup).Finite := by
      have hfin_pi : {t : Fin d → Γ | ∀ i : Fin d, t i ∈ {u : Γ | ((fun z : X => u • z) '' B_big ∩ B_big).Nonempty}}.Finite :=
        Set.Finite.pi' fun _ => hS_conj_fin
      exact hfin_pi.subset (by rintro _ ⟨x, rfl⟩ i; exact htup_in x i)
    -- Pick a finite set of representatives `F_rep : Finset (MinSet A)` covering `Set.range tup`
    have hex_rep : ∀ t ∈ Set.range tup, ∃ x : MinSet A, tup x = t := fun _ ht => ht
    let F_img : Finset (Fin d → Γ) := hfin_tups.toFinset
    have hex_rep' : ∀ t : Fin d → Γ, ∃ x : Γ, t ∈ Set.range tup → ∃ y : MinSet A, h_of y = x ∧ tup y = t := by
      intro t
      by_cases ht : t ∈ Set.range tup
      · rcases ht with ⟨y, rfl⟩; exact ⟨h_of y, fun _ => ⟨y, rfl, rfl⟩⟩
      · exact ⟨1, fun h => absurd h ht⟩
    choose rep hrep using hex_rep'
    let F_rep : Finset Γ := F_img.image rep
    -- Compact set `K_min := ⋃ r ∈ F_rep, (r⁻¹ • ·) '' K₀` in `X`
    let K_min : Set X := ⋃ r ∈ F_rep, (fun z : X => r⁻¹ • z) '' K₀
    have hK_min_comp : IsCompact K_min :=
      F_rep.isCompact_biUnion fun r _ => hK₀_comp.image (hact.2.1 r⁻¹).continuous
    -- `MinSet A` is closed in `X`, so `K_min ∩ MinSet A` is compact!
    have hMin_closed : IsClosed (MinSet (X := X) A) := by
      have heq : MinSet (X := X) A = ⋂ a : A, {x : X | dist x (a.1 • x) = translationLength (fun y : X => a.1 • y)} := by
        ext x; simp [MinSet]
      rw [heq]
      exact isClosed_iInter fun a =>
        isClosed_eq (continuous_id.dist (hact.2.1 a.1).continuous) continuous_const
    have hK_inter_comp : IsCompact (K_min ∩ MinSet A) := hK_min_comp.inter_right hMin_closed
    -- Continuous projection `π_Y : MinSet A → FT.Y`
    have hex_pair : ∀ x : MinSet A, ∃ p : EuclideanSpace ℝ (Fin d) × FT.Y, FT.embed p.1 p.2 = x.1 := by
      intro x
      have hx : x.1 ∈ Set.range (fun p : EuclideanSpace ℝ (Fin d) × FT.Y => FT.embed p.1 p.2) := by
        rw [FT.embed_range]; exact x.2
      exact hx
    choose pair hpair using hex_pair
    let π_Y : MinSet A → FT.Y := fun x => (pair x).2
    have hπ_cont : Continuous π_Y := by
      refine (LipschitzWith.mk_one fun x₁ x₂ => ?_).continuous
      have hsq := FT.embed_dist_sq (pair x₁).1 (pair x₂).1 (pair x₁).2 (pair x₂).2
      rw [hpair x₁, hpair x₂] at hsq
      change dist (pair x₁).2 (pair x₂).2 ≤ dist x₁.1 x₂.1
      nlinarith [sq_nonneg (dist (pair x₁).1 (pair x₂).1),
        dist_nonneg (x := (pair x₁).2) (y := (pair x₂).2), dist_nonneg (x := x₁.1) (y := x₂.1)]
    have hπ_embed : ∀ (u : EuclideanSpace ℝ (Fin d)) (y : FT.Y) (hx : FT.embed u y ∈ MinSet A),
        π_Y ⟨FT.embed u y, hx⟩ = y := by
      intro u y hx
      have hsq := FT.embed_dist_sq (pair ⟨FT.embed u y, hx⟩).1 u (pair ⟨FT.embed u y, hx⟩).2 y
      rw [hpair ⟨FT.embed u y, hx⟩, dist_self, zero_pow (by norm_num)] at hsq
      have hd0 : dist (pair ⟨FT.embed u y, hx⟩).2 y = 0 := by
        nlinarith [sq_nonneg (dist (pair ⟨FT.embed u y, hx⟩).1 u),
          sq_nonneg (dist (pair ⟨FT.embed u y, hx⟩).2 y), dist_nonneg (x := (pair ⟨FT.embed u y, hx⟩).2) (y := y)]
      exact dist_eq_zero.mp hd0
    -- Image `K_Y` of `K_min ∩ MinSet A` under `π_Y` is compact in `FT.Y`!
    let S_sub : Set (MinSet A) := {x : MinSet A | x.1 ∈ K_min}
    have hS_sub_comp : IsCompact S_sub := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have heq : Subtype.val '' S_sub = K_min ∩ MinSet A := by
        ext z; constructor
        · rintro ⟨⟨z, hzM⟩, hzK, rfl⟩; exact ⟨hzK, hzM⟩
        · rintro ⟨hzK, hzM⟩; exact ⟨⟨z, hzM⟩, hzK, rfl⟩
      rw [heq]
      exact hK_inter_comp
    let K_Y : Set FT.Y := π_Y '' S_sub
    refine ⟨K_Y, hS_sub_comp.image hπ_cont, fun y => ?_⟩
    have hx_min : FT.embed 0 y ∈ MinSet A := by
      rw [← FT.embed_range]; exact ⟨(0, y), rfl⟩
    let x : MinSet A := ⟨FT.embed 0 y, hx_min⟩
    have ht_mem : tup x ∈ Set.range tup := ⟨x, rfl⟩
    obtain ⟨x_r, hr_eq, ht_eq⟩ := hrep (tup x) ht_mem
    let r : Γ := rep (tup x)
    have hr_in : r ∈ F_rep := Finset.mem_image_of_mem rep (hfin_tups.mem_toFinset.mpr ht_mem)
    -- `c := r⁻¹ * h_of x ∈ C = C_Γ(A)`!
    have hc_mem : r⁻¹ * h_of x ∈ C := by
      apply hcomm_of_basis
      intro i
      have hti : r * (basis i).1 * r⁻¹ = h_of x * (basis i).1 * (h_of x)⁻¹ := by
        have h1 : tup x_r i = tup x i := congrFun ht_eq i
        dsimp only [tup] at h1
        rw [hr_eq] at h1
        exact h1
      calc (basis i).1 * (r⁻¹ * h_of x)
          = r⁻¹ * (r * (basis i).1 * r⁻¹) * h_of x := by group
        _ = r⁻¹ * (h_of x * (basis i).1 * (h_of x)⁻¹) * h_of x := by rw [hti]
        _ = (r⁻¹ * h_of x) * (basis i).1 := by group
    let c : C := ⟨r⁻¹ * h_of x, hc_mem⟩
    have hcx_min : c.1 • x.1 ∈ MinSet (X := X) A := by
      have hmem : c.1 • x.1 ∈ Set.range (fun p : EuclideanSpace ℝ (Fin d) × FT.Y => FT.embed p.1 p.2) :=
        ⟨(FT.C_act_E.smul c 0, FT.C_act_Y.smul c y), (FT.C_action c 0 y).symm⟩
      exact (Set.ext_iff.mp FT.embed_range (c.1 • x.1)).mp hmem
    have hcx_K : c.1 • x.1 ∈ K_min := by
      refine Set.mem_biUnion hr_in ?_
      refine ⟨h_of x • x.1, hh_of x, ?_⟩
      change r⁻¹ • (h_of x • x.1) = (r⁻¹ * h_of x) • x.1
      rw [mul_smul]
    have hcy_mem : FT.C_act_Y.smul c y ∈ K_Y := by
      refine ⟨⟨c.1 • x.1, hcx_min⟩, hcx_K, ?_⟩
      have hce : c.1 • x.1 = FT.embed (FT.C_act_E.smul c 0) (FT.C_act_Y.smul c y) := FT.C_action c 0 y
      have hsub_eq : (⟨c.1 • x.1, hcx_min⟩ : MinSet A) =
          ⟨FT.embed (FT.C_act_E.smul c 0) (FT.C_act_Y.smul c y), by rwa [← hce]⟩ := Subtype.ext hce
      rw [hsub_eq]
      exact hπ_embed (FT.C_act_E.smul c 0) (FT.C_act_Y.smul c y) (by rwa [← hce])
    refine ⟨QuotientGroup.mk c⁻¹, FT.C_act_Y.smul c y, hcy_mem, ?_⟩
    change FT.C_act_Y.smul c⁻¹ (FT.C_act_Y.smul c y) = y
    have h1 : FT.C_act_Y.smul c⁻¹ (FT.C_act_Y.smul c y) = FT.C_act_Y.smul (c⁻¹ * c) y :=
      (FT.C_act_Y.mul_smul c⁻¹ c y).symm
    rw [h1, inv_mul_cancel]
    exact FT.C_act_Y.one_smul y

private lemma pi_int_eq_sum_single {d : ℕ} (z : Fin d → ℤ) :
    z = ∑ i : Fin d, z i • Pi.single (M := fun _ => ℤ) i (1 : ℤ) :=
  pi_eq_sum_univ' z

private lemma translationLength_conj {Γ X : Type*} [Group Γ] [MetricSpace X] [Nonempty X]
    [MulAction Γ X] (hiso : ∀ g : Γ, Isometry (fun x : X => g • x)) (g a : Γ) :
    translationLength (fun x : X => (g * a * g⁻¹) • x) =
      translationLength (fun x : X => a • x) := by
  unfold translationLength
  rw [iInf, iInf]
  congr 1
  ext r
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨g⁻¹ • x, ?_⟩
    have h_smul : g • (a • (g⁻¹ • x)) = (g * a * g⁻¹) • x := by
      rw [← mul_smul, ← mul_smul]
    calc dist (g⁻¹ • x) (a • (g⁻¹ • x))
        = dist (g • (g⁻¹ • x)) (g • (a • (g⁻¹ • x))) := ((hiso g).dist_eq _ _).symm
      _ = dist x ((g * a * g⁻¹) • x) := by
        rw [smul_inv_smul, h_smul]
  · rintro ⟨y, rfl⟩
    refine ⟨g • y, ?_⟩
    have h_grp : (g * a * g⁻¹) * g = g * a := by group
    calc dist (g • y) ((g * a * g⁻¹) • (g • y))
        = dist (g • y) (g • (a • y)) := by
          rw [← mul_smul, h_grp, mul_smul]
      _ = dist y (a • y) := (hiso g).dist_eq _ _

/-- Proposition 4.2(3) (`prop:minset_quotient` part 3): The centralizer `C_Γ(A)` has
finite index in the normalizer `N_Γ(A)` (proved via the positive-definite quadratic form
`Q_A(a) = τ(a)² = ‖vec a‖²` preserved by conjugation). -/
theorem proposition_4_2_normalizer_finiteIndex {Γ X : Type*} [Group Γ] [MetricSpace X]
    [ProperSpace X] [Nonempty X] [MulAction Γ X] (hact : IsGeometricAction Γ X)
    {A : Subgroup Γ} {d : ℕ} (FT : FlatTorusSplitting (X := X) A d) :
    ((Subgroup.centralizer (A : Set Γ)).subgroupOf (Subgroup.normalizer A)).FiniteIndex := by
  classical
  let N : Subgroup Γ := Subgroup.normalizer A
  let conjAut : N → MulAut A := fun g =>
    { toFun := fun a => ⟨g.1 * a.1 * g.1⁻¹, (g.2 a.1).mp a.2⟩
      invFun := fun a => ⟨g.1⁻¹ * a.1 * g.1, by
        have hinv := (N.inv_mem g.2 a.1).mp a.2
        simpa using hinv⟩
      left_inv := fun a => Subtype.ext (by
        change g.1⁻¹ * (g.1 * a.1 * g.1⁻¹) * g.1 = a.1
        group)
      right_inv := fun a => Subtype.ext (by
        change g.1 * (g.1⁻¹ * a.1 * g.1) * g.1⁻¹ = a.1
        group)
      map_mul' := fun a₁ a₂ => Subtype.ext (by
        change g.1 * (a₁.1 * a₂.1) * g.1⁻¹ = (g.1 * a₁.1 * g.1⁻¹) * (g.1 * a₂.1 * g.1⁻¹)
        group) }
  let φ : N →* MulAut A :=
    { toFun := conjAut
      map_one' := MulEquiv.ext fun a => Subtype.ext (by
        change (1 : Γ) * a.1 * (1 : Γ)⁻¹ = a.1
        group)
      map_mul' := fun g₁ g₂ => MulEquiv.ext fun a => Subtype.ext (by
        change (g₁.1 * g₂.1) * a.1 * (g₁.1 * g₂.1)⁻¹ = g₁.1 * (g₂.1 * a.1 * g₂.1⁻¹) * g₁.1⁻¹
        group) }
  have hker : φ.ker = (Subgroup.centralizer (A : Set Γ)).subgroupOf N := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
    constructor
    · intro hg m hm
      have h1 : g.1 * m * g.1⁻¹ = m := by
        change (φ g ⟨m, hm⟩).1 = ((1 : MulAut A) ⟨m, hm⟩).1
        rw [hg]
      calc m * g.1
          = (g.1 * m * g.1⁻¹) * g.1 := by rw [h1]
        _ = g.1 * m := by group
    · intro hg
      refine MulEquiv.ext fun a => Subtype.ext ?_
      change g.1 * a.1 * g.1⁻¹ = a.1
      have hcomm : a.1 * g.1 = g.1 * a.1 := hg a.1 a.2
      calc g.1 * a.1 * g.1⁻¹
          = (a.1 * g.1) * g.1⁻¹ := by rw [hcomm]
        _ = a.1 := by group
  let b : Fin d → A :=
    fun i => FT.isoZ.symm (Multiplicative.ofAdd (Pi.single (M := fun _ => ℤ) i (1 : ℤ)))
  have haut_ext : ∀ α₁ α₂ : MulAut A, (∀ i : Fin d, α₁ (b i) = α₂ (b i)) → α₁ = α₂ := by
    intro α₁ α₂ h_eq
    let mkAddHom : MulAut A → ((Fin d → ℤ) →+ (Fin d → ℤ)) := fun α =>
      { toFun := fun z => Multiplicative.toAdd (FT.isoZ (α (FT.isoZ.symm (Multiplicative.ofAdd z))))
        map_zero' := by
          rw [ofAdd_zero, map_one, map_one, map_one, toAdd_one]
        map_add' := fun z₁ z₂ => by
          rw [ofAdd_add, map_mul, map_mul, map_mul, toAdd_mul] }
    have hψ_eq : ∀ z : Fin d → ℤ, mkAddHom α₁ z = mkAddHom α₂ z := by
      intro z
      rw [pi_int_eq_sum_single z, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, map_zsmul]
      congr 1
      change Multiplicative.toAdd (FT.isoZ (α₁ (b i))) = Multiplicative.toAdd (FT.isoZ (α₂ (b i)))
      rw [h_eq i]
    refine MulEquiv.ext fun a => ?_
    have hz :
        Multiplicative.toAdd
            (FT.isoZ (α₁ (FT.isoZ.symm (Multiplicative.ofAdd (Multiplicative.toAdd (FT.isoZ a)))))) =
          Multiplicative.toAdd
            (FT.isoZ (α₂ (FT.isoZ.symm (Multiplicative.ofAdd (Multiplicative.toAdd (FT.isoZ a)))))) :=
      hψ_eq (Multiplicative.toAdd (FT.isoZ a))
    rw [ofAdd_toAdd, MulEquiv.symm_apply_apply] at hz
    exact FT.isoZ.injective (Multiplicative.toAdd.injective hz)
  have hvec_zero : FT.vec 1 = 0 := by
    calc FT.vec 1
        = (FT.vec 1 + FT.vec 1) - FT.vec 1 := (add_sub_cancel_right _ _).symm
      _ = FT.vec 1 - FT.vec 1 := by rw [← FT.vec_add, one_mul]
      _ = 0 := sub_self _
  let V : (Fin d → ℤ) →+ EuclideanSpace ℝ (Fin d) :=
    { toFun := fun z => FT.vec (FT.isoZ.symm (Multiplicative.ofAdd z))
      map_zero' := by
        rw [ofAdd_zero, map_one, hvec_zero]
      map_add' := fun z₁ z₂ => by
        rw [ofAdd_add, map_mul, FT.vec_add] }
  let L : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    Fintype.linearCombination ℝ (fun i : Fin d => FT.vec (b i))
  have hvec_eq_L : ∀ a : A,
      FT.vec a = L (fun i : Fin d => ((Multiplicative.toAdd (FT.isoZ a) i : ℤ) : ℝ)) := by
    intro a
    let z : Fin d → ℤ := Multiplicative.toAdd (FT.isoZ a)
    have ha_eq : FT.isoZ.symm (Multiplicative.ofAdd z) = a := by
      change FT.isoZ.symm (Multiplicative.ofAdd (Multiplicative.toAdd (FT.isoZ a))) = a
      rw [ofAdd_toAdd, MulEquiv.symm_apply_apply]
    have hVz : FT.vec a = V z := by
      change FT.vec a = FT.vec (FT.isoZ.symm (Multiplicative.ofAdd z))
      rw [ha_eq]
    calc FT.vec a
        = V z := hVz
      _ = V (∑ i : Fin d, z i • Pi.single (M := fun _ => ℤ) i (1 : ℤ)) := by
        rw [← pi_int_eq_sum_single z]
      _ = ∑ i : Fin d, V (z i • Pi.single (M := fun _ => ℤ) i (1 : ℤ)) := map_sum V _ _
      _ = ∑ i : Fin d, (z i : ℝ) • FT.vec (b i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
        rfl
      _ = L (fun i : Fin d => (z i : ℝ)) := rfl
  have hL_inj : Function.Injective L := FT.vec_basis_linIndep.fintypeLinearCombination_injective
  obtain ⟨K, _hK_pos, hK_anti⟩ := L.injective_iff_antilipschitz.mp hL_inj
  have hsublevel_fin : ∀ M_norm : ℝ, Finite {a : A // ‖FT.vec a‖ ≤ M_norm} := by
    intro M_norm
    obtain ⟨M_int, hM_int⟩ := exists_nat_ge ((K : ℝ) * M_norm)
    let I_box : Set ℤ := Set.Icc (-(M_int : ℤ)) (M_int : ℤ)
    have : Finite I_box := (Set.finite_Icc (-(M_int : ℤ)) (M_int : ℤ)).to_subtype
    have hcoord_mem : ∀ (a : {a : A // ‖FT.vec a‖ ≤ M_norm}) (i : Fin d),
        Multiplicative.toAdd (FT.isoZ a.1) i ∈ I_box := by
      intro a i
      let z : Fin d → ℤ := Multiplicative.toAdd (FT.isoZ a.1)
      let zR : Fin d → ℝ := fun j => (z j : ℝ)
      have h1 : |(z i : ℝ)| ≤ ‖zR‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm zR i
      have h2 : ‖zR‖ ≤ (K : ℝ) * ‖L zR‖ := ZeroHomClass.bound_of_antilipschitz L hK_anti zR
      have h3 : ‖L zR‖ ≤ M_norm := by
        have hLz : L zR = FT.vec a.1 := (hvec_eq_L a.1).symm
        rw [hLz]
        exact a.2
      have h4 : |(z i : ℝ)| ≤ ((M_int : ℤ) : ℝ) := by
        have hK_nn : (0 : ℝ) ≤ (K : ℝ) := K.2
        have hKM : (K : ℝ) * ‖L zR‖ ≤ (K : ℝ) * M_norm :=
          mul_le_mul_of_nonneg_left h3 hK_nn
        have hcast : ((M_int : ℤ) : ℝ) = (M_int : ℝ) := Int.cast_natCast M_int
        rw [hcast]
        linarith
      rw [abs_le] at h4
      refine ⟨?_, ?_⟩
      · exact_mod_cast h4.1
      · exact_mod_cast h4.2
    let emb : {a : A // ‖FT.vec a‖ ≤ M_norm} → (Fin d → I_box) :=
      fun a i => ⟨Multiplicative.toAdd (FT.isoZ a.1) i, hcoord_mem a i⟩
    have hemb_inj : Function.Injective emb := by
      intro a₁ a₂ h
      have hz : Multiplicative.toAdd (FT.isoZ a₁.1) = Multiplicative.toAdd (FT.isoZ a₂.1) := by
        ext i
        exact congr_arg Subtype.val (congr_fun h i)
      exact Subtype.ext (FT.isoZ.injective (Multiplicative.toAdd.injective hz))
    exact Finite.of_injective emb hemb_inj
  let T_i : Fin d → Type _ := fun i => {a : A // ‖FT.vec a‖ ≤ ‖FT.vec (b i)‖}
  have : ∀ i : Fin d, Finite (T_i i) := fun i => hsublevel_fin ‖FT.vec (b i)‖
  have hnorm_preserved : ∀ (y : φ.range) (i : Fin d), ‖FT.vec (y.1 (b i))‖ ≤ ‖FT.vec (b i)‖ := by
    intro y i
    rcases y.2 with ⟨g, hg⟩
    apply le_of_eq
    rw [← hg, FT.vec_norm_eq_tau, FT.vec_norm_eq_tau]
    exact translationLength_conj hact.2.1 g.1 (b i).1
  let range_emb : φ.range → ∀ i : Fin d, T_i i :=
    fun y i => ⟨y.1 (b i), hnorm_preserved y i⟩
  have hrange_inj : Function.Injective range_emb := by
    intro y₁ y₂ h
    refine Subtype.ext (haut_ext y₁.1 y₂.1 fun i => ?_)
    exact congr_arg Subtype.val (congr_fun h i)
  have : Finite φ.range := Finite.of_injective range_emb hrange_inj
  rw [← hker]
  exact Subgroup.finiteIndex_ker φ

/-- Theorem 1.3 / Theorem 4.3 (`thm:intro_centralizers` / `thm:centralizers`):
(1) Flat rank `≤ 3`, infinite centralizer or finite boundary orbit -> STA;
(2) Arbitrary flat rank `n`, normalizer of `A ≅ ℤ^d` with `Min(A) = ℝ^d × Y` where either
    `d ≥ n - 2` (`n ≤ d + 2`) or `C_Γ(A)/A ↷ Y` satisfies `ProductSplittingData` -> STA. -/
theorem theorem_1_3_proof.{u} {Γ : Type u} {X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] (o : X) (n : ℕ) (hact : IsGeometricAction Γ X)
    (hX : HasFlatRankLE X n)
    (hAB : AdamsBallmannCaprace Γ X hact)
    (hBH : BridsonHaefligerGeometricBounds Γ X)
    (hFT_cyc : FlatTorusTheoremExists Γ X)
    (hSTA2 : STA26FlatRankTwo.{u}) :
    (n ≤ 3 →
      ∀ H : Subgroup Γ,
        ((Subgroup.centralizer (H : Set Γ) : Set Γ).Infinite ∨ HasFiniteBoundaryOrbit H o) →
        IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H) ∧
    (∀ (d : ℕ) (_hd : 1 ≤ d) (A : Subgroup Γ) (FT : FlatTorusSplitting (X := X) A d),
      letI : MetricSpace FT.Y := FT.instMetricY
      letI : ProperSpace FT.Y := FT.instProperY
      letI : Nonempty FT.Y := FT.instNonemptyY
      letI : MulAction ((Subgroup.centralizer (A : Set Γ)) ⧸
        (A.subgroupOf (Subgroup.centralizer (A : Set Γ)))) FT.Y := FT.quotAction
      (n ≤ d + 2 ∨
        ∃ (S : ProductSplittingData ((Subgroup.centralizer (A : Set Γ)) ⧸
            (A.subgroupOf (Subgroup.centralizer (A : Set Γ)))) FT.Y),
          ∀ (hQ : IsGeometricAction ((Subgroup.centralizer (A : Set Γ)) ⧸
            (A.subgroupOf (Subgroup.centralizer (A : Set Γ)))) FT.Y),
            Nonempty (ProductTheoremInputs _ FT.Y hQ S)) →
      ∀ H : Subgroup Γ, H ≤ Subgroup.normalizer A →
        IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H) := by
  classical
  -- Prove Part 2 first so Part 1 can directly invoke Part 2 with `d = 1`!
  have hpart2 :
      ∀ (d : ℕ) (_hd : 1 ≤ d) (A : Subgroup Γ) (FT : FlatTorusSplitting (X := X) A d),
        letI : MetricSpace FT.Y := FT.instMetricY
        letI : ProperSpace FT.Y := FT.instProperY
        letI : Nonempty FT.Y := FT.instNonemptyY
        letI : MulAction ((Subgroup.centralizer (A : Set Γ)) ⧸
          (A.subgroupOf (Subgroup.centralizer (A : Set Γ)))) FT.Y := FT.quotAction
        (n ≤ d + 2 ∨
          ∃ (S : ProductSplittingData ((Subgroup.centralizer (A : Set Γ)) ⧸
              (A.subgroupOf (Subgroup.centralizer (A : Set Γ)))) FT.Y),
            ∀ (hQ : IsGeometricAction ((Subgroup.centralizer (A : Set Γ)) ⧸
              (A.subgroupOf (Subgroup.centralizer (A : Set Γ)))) FT.Y),
              Nonempty (ProductTheoremInputs _ FT.Y hQ S)) →
        ∀ H : Subgroup Γ, H ≤ Subgroup.normalizer A →
          IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H := by
    intro d _hd A FT hcrit H hHN
    let _ : MetricSpace FT.Y := FT.instMetricY
    let _ : ProperSpace FT.Y := FT.instProperY
    let _ : Nonempty FT.Y := FT.instNonemptyY
    let _ : MulAction ((Subgroup.centralizer (A : Set Γ)) ⧸
      (A.subgroupOf (Subgroup.centralizer (A : Set Γ)))) FT.Y := FT.quotAction
    let C : Subgroup Γ := Subgroup.centralizer (A : Set Γ)
    let A_sub : Subgroup C := A.subgroupOf C
    let Q := C ⧸ A_sub
    have hQ_geom : IsGeometricAction Q FT.Y := proposition_4_2_quotient_geometric hact FT
    have hQ_STA : SatisfiesSTA Q := by
      rcases hcrit with hnd | ⟨S, hIn⟩
      · have hfrY : HasFlatRankLE FT.Y 2 := by
          intro r f hf
          have hle := proposition_4_2_flat_rank FT hX r f hf
          omega
        exact hSTA2 Q FT.Y hQ_geom hfrY
      · obtain ⟨hIn'⟩ := hIn hQ_geom
        exact theorem_1_2_proof hQ_geom S hIn'
    -- `H₀ := H ∩ C` has finite index in `H` by `proposition_4_2_normalizer_finiteIndex`
    have hCN_fin : (C.subgroupOf (Subgroup.normalizer (A : Set Γ))).FiniteIndex :=
      proposition_4_2_normalizer_finiteIndex hact FT
    let H_in_N : Subgroup (Subgroup.normalizer (A : Set Γ)) := H.subgroupOf (Subgroup.normalizer (A : Set Γ))
    let eHN : H ≃* H_in_N :=
      { toFun := fun x => ⟨⟨x.1, hHN x.2⟩, x.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    let H₀_in_N : Subgroup H_in_N := (C.subgroupOf (Subgroup.normalizer (A : Set Γ))).subgroupOf H_in_N
    have hH₀N_fin : H₀_in_N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    let H₀ : Subgroup C := H.subgroupOf C
    let eH₀ : H₀_in_N ≃* H₀ :=
      { toFun := fun x => ⟨⟨x.1.1.1, x.2⟩, x.1.2⟩
        invFun := fun y => ⟨⟨⟨y.1.1, hHN y.2⟩, y.2⟩, y.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    let π : C →* Q := QuotientGroup.mk' A_sub
    let H₀Q : Subgroup Q := H₀.map π
    rcases hQ_STA H₀Q with hvaQ | hFQ
    · -- `H₀Q` is virtually abelian (hence amenable), `H₀ ∩ A_sub` is abelian (hence amenable) -> `H` is amenable!
      left
      let K : Subgroup H₀ := A_sub.subgroupOf H₀
      have hK_norm : K.Normal := Subgroup.normal_subgroupOf
      have hK_comm : ∀ x y : K, x * y = y * x := by
        intro x y
        have h1 : (⟨x.1.1.1, x.2⟩ : A) * ⟨y.1.1.1, y.2⟩ = ⟨y.1.1.1, y.2⟩ * ⟨x.1.1.1, x.2⟩ :=
          FT.isoZ.injective (by rw [map_mul, map_mul, mul_comm])
        exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun a : A => a.1) h1)))
      have hK_am : IsAmenableGroup K := isAmenableGroup_of_comm hK_comm
      let φ : H₀ →* H₀Q :=
        { toFun := fun x => ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
          map_one' := by ext; exact map_one π
          map_mul' := fun a b => by ext; exact map_mul π a.1 b.1 }
      have hφ_surj : Function.Surjective φ := by
        rintro ⟨q, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
      have hφ_ker : φ.ker = K := by
        ext x
        simp only [MonoidHom.mem_ker, Subtype.ext_iff, φ, MonoidHom.coe_mk, OneHom.coe_mk,
          Subgroup.coe_one, π]
        exact QuotientGroup.eq_one_iff x.1
      let eQ : (H₀ ⧸ K) ≃* H₀Q :=
        (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
      have hQ_am : IsAmenableGroup (H₀ ⧸ K) :=
        isAmenableGroup_of_mulEquiv eQ.symm (isAmenableGroup_of_virtuallyAbelian hvaQ)
      have hH₀_am : IsAmenableGroup H₀ := isAmenableGroup_of_extension K hK_am hQ_am
      have hH_in_N_am : IsAmenableGroup H_in_N :=
        isAmenableGroup_of_finiteIndex H₀_in_N (isAmenableGroup_of_mulEquiv eH₀.symm hH₀_am)
      exact hAB H (isAmenableGroup_of_mulEquiv eHN.symm hH_in_N_am)
    · -- Lift `F₂` from `H₀Q` to `H₀` and embed into `H`!
      right
      let φ : H₀ →* H₀Q :=
        { toFun := fun x => ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
          map_one' := by ext; exact map_one π
          map_mul' := fun a b => by ext; exact map_mul π a.1 b.1 }
      have hφ_surj : Function.Surjective φ := by
        rintro ⟨q, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
      have hFH₀ : ContainsFreeSubgroup2 H₀ := containsFreeSubgroup2_of_surjective φ hφ_surj hFQ
      let incl : H₀ →* H :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hinj : Function.Injective incl := fun a b hab =>
        Subtype.ext (Subtype.ext (congrArg (fun z : H => z.1) hab))
      exact containsFreeSubgroup2_of_injective incl hinj hFH₀
  refine ⟨?_, hpart2⟩
  -- Part 1: `n ≤ 3`, infinite centralizer or finite boundary orbit -> STA!
  intro hn3 H hcond
  by_cases hF : ContainsFreeSubgroup2 H
  · exact Or.inr hF
  · left
    apply hAB H
    -- Show every finitely generated subgroup `H₀ ≤ H` is amenable, then use `isAmenableGroup_of_fg_amenable`!
    apply isAmenableGroup_of_fg_amenable
    intro H₀ hH₀fg
    let H₀Γ : Subgroup Γ := H₀.map H.subtype
    let eH₀ : H₀ ≃* H₀Γ := Subgroup.equivMapOfInjective H₀ H.subtype Subtype.val_injective
    have hH₀Γ_fg : Group.FG H₀Γ := group_fg_of_mulEquiv eH₀ hH₀fg
    have hH₀Γ_noF : ¬ ContainsFreeSubgroup2 H₀Γ := fun hF0 =>
      hF (containsFreeSubgroup2_of_subgroup (K := H₀)
        (containsFreeSubgroup2_of_injective eH₀.symm.toMonoidHom eH₀.symm.injective hF0))
    rcases hcond with hinf | ⟨F_orb, hFne, hForb⟩
    · -- Subcase 1a: `C_Γ(H)` is infinite -> `C_Γ(H₀Γ)` is infinite -> Lemma 4.1(2) -> hyperbolic `c`
      have hinf0 : (Subgroup.centralizer (H₀Γ : Set Γ) : Set Γ).Infinite := by
        refine hinf.mono ?_
        intro g hg h hh
        rcases hh with ⟨a, _, rfl⟩
        exact hg a.1 a.2
      obtain ⟨_, c, hcC, hc_hyp⟩ := lemma_4_1_inf_centralizer o hact hBH H₀Γ hH₀Γ_fg hinf0
      obtain ⟨FT⟩ := hFT_cyc c hc_hyp
      have hH₀_le_N : H₀Γ ≤ Subgroup.normalizer (Subgroup.zpowers c : Set Γ) := by
        intro h hh z
        have hcomm_c : h * c = c * h := hcC h hh
        have hcomm_pow : ∀ k : ℤ, h * c ^ k * h⁻¹ = c ^ k := fun k => by
          have h1 : Commute h c := hcomm_c
          rw [(h1.zpow_right k).eq, mul_inv_cancel_right]
        have hcomm_pow' : ∀ k : ℤ, h⁻¹ * c ^ k * h = c ^ k := fun k => by
          have h1 : Commute h c := hcomm_c
          have h2 : Commute h⁻¹ c := h1.inv_left
          rw [(h2.zpow_right k).eq, inv_mul_cancel_right]
        constructor
        · rintro ⟨k, rfl⟩; exact ⟨k, (hcomm_pow k).symm⟩
        · rintro ⟨k, hk⟩
          dsimp only at hk
          have hz_eq : z = c ^ k := by
            calc z = h⁻¹ * (h * z * h⁻¹) * h := by group
              _ = h⁻¹ * c ^ k * h := by rw [← hk]
              _ = c ^ k := hcomm_pow' k
          exact ⟨k, hz_eq.symm⟩
      rcases hpart2 1 le_rfl (Subgroup.zpowers c) FT (Or.inl (by omega)) H₀Γ hH₀_le_N with hva | hF0
      · exact isAmenableGroup_of_mulEquiv eH₀.symm (isAmenableGroup_of_virtuallyAbelian hva)
      · exact absurd hF0 hH₀Γ_noF
    · -- Subcase 1b: `H` has a finite boundary orbit `F_orb` -> finite-index `H₁ ≤ H₀Γ` fixes a ray -> Lemma 4.1(1)
      obtain ⟨ξ₀, hξ₀⟩ := hFne
      -- Define equivalence on `F_orb` by asymptoticity (bounded distance) and act by `H₀Γ` on `F_orb`
      have hex_act : ∀ (h : H₀Γ) (ξ : F_orb),
          ∃ η : F_orb, ∃ C : ℝ, ∀ t : NNReal, dist (η.1 t) (h.1 • ξ.1 t) ≤ C := by
        intro h ξ
        rcases h.2 with ⟨a, _, haeq⟩
        have h1 := hForb a ξ.1 ξ.2
        rcases h1 with ⟨η, hηF, C, hC⟩
        refine ⟨⟨η, hηF⟩, C, fun t => ?_⟩
        change dist (η t) (h.1 • ξ.1 t) ≤ C
        rw [← haeq]
        exact hC t
      choose nextRay hnextRay using hex_act
      -- Two elements `g₁, g₂ ∈ H₀Γ` with `nextRay g₁ ⟨ξ₀, hξ₀⟩ = nextRay g₂ ⟨ξ₀, hξ₀⟩` have `g₁⁻¹ * g₂` fixing `ξ₀`!
      let H₁ : Subgroup H₀Γ :=
        { carrier := {h : H₀Γ | BoundaryFixes h.1 ξ₀}
          one_mem' := ⟨0, fun t => by simp⟩
          mul_mem' := fun {a b} ⟨Ca, hCa⟩ ⟨Cb, hCb⟩ =>
            ⟨Ca + Cb, fun t => by
              have h1 := dist_triangle (ξ₀ t) (a.1 • ξ₀ t) ((a * b).1 • ξ₀ t)
              have h2 : dist (a.1 • ξ₀ t) ((a * b).1 • ξ₀ t) = dist (ξ₀ t) (b.1 • ξ₀ t) := by
                change dist (a.1 • ξ₀ t) ((a.1 * b.1) • ξ₀ t) = _
                rw [mul_smul, (hact.2.1 a.1).dist_eq]
              linarith [hCa t, hCb t]⟩
          inv_mem' := fun {a} ⟨Ca, hCa⟩ =>
            ⟨Ca, fun t => by
              have h1 : dist (ξ₀ t) (a⁻¹.1 • ξ₀ t) = dist (a.1 • ξ₀ t) (ξ₀ t) := by
                change dist (ξ₀ t) (a.1⁻¹ • ξ₀ t) = _
                rw [← (hact.2.1 a.1).dist_eq, smul_inv_smul]
              rw [h1, dist_comm]
              exact hCa t⟩ }
      have hH₁_finIdx : H₁.FiniteIndex := by
        let f : H₀Γ ⧸ H₁ → F_orb := fun q => nextRay q.out ⟨ξ₀, hξ₀⟩
        have hf_inj : Function.Injective f := by
          intro q₁ q₂ hfeq
          have hq1 : QuotientGroup.mk q₁.out = q₁ := Quotient.out_eq' q₁
          have hq2 : QuotientGroup.mk q₂.out = q₂ := Quotient.out_eq' q₂
          rw [← hq1, ← hq2]
          apply QuotientGroup.eq.mpr
          change BoundaryFixes (q₁.out⁻¹ * q₂.out).1 ξ₀
          obtain ⟨C₁, hC₁⟩ := hnextRay q₁.out ⟨ξ₀, hξ₀⟩
          obtain ⟨C₂, hC₂⟩ := hnextRay q₂.out ⟨ξ₀, hξ₀⟩
          refine ⟨C₁ + C₂, fun t => ?_⟩
          have h1 : dist (ξ₀ t) ((q₁.out⁻¹ * q₂.out).1 • ξ₀ t) =
              dist (q₁.out.1 • ξ₀ t) (q₂.out.1 • ξ₀ t) := by
            change dist (ξ₀ t) ((q₁.out.1⁻¹ * q₂.out.1) • ξ₀ t) = _
            rw [← (hact.2.1 q₁.out.1).dist_eq, ← mul_smul, mul_inv_cancel_left]
          rw [h1]
          have htri := dist_triangle (q₁.out.1 • ξ₀ t) ((nextRay q₁.out ⟨ξ₀, hξ₀⟩).1 t) (q₂.out.1 • ξ₀ t)
          have h1' := hC₁ t
          rw [dist_comm] at h1'
          have h2 := hC₂ t
          dsimp only [f] at hfeq
          rw [← hfeq] at h2
          linarith [htri, h1', h2]
        have : Finite (H₀Γ ⧸ H₁) := Finite.of_injective f hf_inj
        exact Subgroup.finiteIndex_of_finite_quotient
      -- `H₁` is finite-index in f.g. `H₀Γ`, so we just show `H₁` is amenable (every f.g. subgroup of `H₁` is amenable)!
      have hH₁_am : IsAmenableGroup H₁ := by
        apply isAmenableGroup_of_fg_amenable
        intro K₁ hK₁fg
        let K₁Γ : Subgroup Γ := (K₁.map H₁.subtype).map H₀Γ.subtype
        let eK₁ : K₁ ≃* K₁Γ :=
          (Subgroup.equivMapOfInjective K₁ H₁.subtype Subtype.val_injective).trans
            (Subgroup.equivMapOfInjective (K₁.map H₁.subtype) H₀Γ.subtype Subtype.val_injective)
        have hK₁Γ_fg : Group.FG K₁Γ := group_fg_of_mulEquiv eK₁ hK₁fg
        have hK₁Γ_fix : FixesBoundaryPoint K₁Γ o := by
          refine ⟨ξ₀, fun k => ?_⟩
          rcases k.2 with ⟨x, ⟨y, _, hyx⟩, hxk⟩
          have heq : k.1 = y.1.1 := by
            have h1 : x.1 = k.1 := hxk
            have h2 : y.1 = x := hyx
            rw [← h1, ← h2]
          change BoundaryFixes k.1 ξ₀
          rw [heq]
          exact y.2
        obtain ⟨c, hcC, hc_hyp⟩ := lemma_4_1_fixed hact hBH K₁Γ hK₁Γ_fg hK₁Γ_fix
        obtain ⟨FT⟩ := hFT_cyc c hc_hyp
        have hK₁_le_N : K₁Γ ≤ Subgroup.normalizer (Subgroup.zpowers c : Set Γ) := by
          intro h hh z
          have hcomm_c : h * c = c * h := hcC h hh
          have hcomm_pow : ∀ k : ℤ, h * c ^ k * h⁻¹ = c ^ k := fun k => by
            have h1 : Commute h c := hcomm_c
            rw [(h1.zpow_right k).eq, mul_inv_cancel_right]
          have hcomm_pow' : ∀ k : ℤ, h⁻¹ * c ^ k * h = c ^ k := fun k => by
            have h1 : Commute h c := hcomm_c
            have h2 : Commute h⁻¹ c := h1.inv_left
            rw [(h2.zpow_right k).eq, inv_mul_cancel_right]
          constructor
          · rintro ⟨k, rfl⟩; exact ⟨k, (hcomm_pow k).symm⟩
          · rintro ⟨k, hk⟩
            dsimp only at hk
            have hz_eq : z = c ^ k := by
              calc z = h⁻¹ * (h * z * h⁻¹) * h := by group
                _ = h⁻¹ * c ^ k * h := by rw [← hk]
                _ = c ^ k := hcomm_pow' k
            exact ⟨k, hz_eq.symm⟩
        have hK₁Γ_noF : ¬ ContainsFreeSubgroup2 K₁Γ := fun hFK =>
          hH₀Γ_noF (containsFreeSubgroup2_of_le (Subgroup.map_subtype_le _) hFK)
        rcases hpart2 1 le_rfl (Subgroup.zpowers c) FT (Or.inl (by omega)) K₁Γ hK₁_le_N with hva | hFK
        · exact isAmenableGroup_of_mulEquiv eK₁.symm (isAmenableGroup_of_virtuallyAbelian hva)
        · exact absurd hFK hK₁Γ_noF
      exact isAmenableGroup_of_mulEquiv eH₀.symm (isAmenableGroup_of_finiteIndex H₁ hH₁_am)

end StrongTitsCAT0
