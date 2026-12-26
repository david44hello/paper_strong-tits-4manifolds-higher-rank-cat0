-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Defs
public import StrongTitsCAT0.Proofs.Amenability
public import StrongTitsCAT0.Proofs.CAT0Basics
public import StrongTitsCAT0.Proofs.CarrierBoundary
public import StrongTitsCAT0.Proofs.CarrierPeriod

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
# Fixed points and the alternative for non-cocompact carriers

Apply the same rank-two argument as in the product case. The global parallel
bound comes from the constant sequence in Lemma 5.1(4). The finite-branching
argument, in contrast, uses the bound on all translated limits.
-/

@[expose] public section
namespace StrongTitsCAT0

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
    sta26_transverse_dim0_free hIn.transverse
      (hIn.hurewicz_prod 1 1 (Set.Icc (0 : ℝ) 1) le_rfl) H' W₂ e₂ β act₂ hH'nonam hW₂_conv hW₂_ne hW₂_dim1
      he₂_sq he₂_eq
  exact containsFreeSubgroup2_of_injective eH.symm.toMonoidHom eH.symm.injective hF_H'

/-- The finitely generated, nonamenable case of Theorem 1.4.
Neither the isometries of W nor the subgroup need act cocompactly on W. -/
theorem free_in_carrier {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (ha : IsGeometricAction Γ X)
    (W : Set X) (hw : IsClosedConvex W) (hne : W.Nonempty)
    (hd : HasAsymptoticConeCompactDimLE W 2)
    (hIn : CarrierExternalInputs Γ X ha W)
    (H : Subgroup Γ) (hfg : Group.FG H) (hna : ¬ IsAmenableGroup H)
    (inv : ∀ h : H, ∀ x ∈ W, h.val • x ∈ W) : ContainsFreeSubgroup2 H := by
  let _ : ProperSpace W := ProperSpace.of_isClosed hw.1
  let _ : MulAction H W := carrierAction W H inv
  let o : W := ⟨hne.choose, hne.choose_spec⟩
  by_cases hfix : FixesBoundaryPoint H o
  · obtain ⟨ξ, hξ⟩ := hfix
    let ξ' : GeodesicRay o.val :=
      ⟨fun t => (ξ t).val, congrArg Subtype.val ξ.map_zero', fun s t => ξ.dist_eq s t⟩
    exact lemma_5_3_carrier_fixed ha W hw hne hd hIn H hfg hna inv o.val o.property
      ξ' (fun t => (ξ t).property) hξ
  obtain ⟨μ, hs, hg⟩ := exists_symm_gen_prob hfg
  have hp := kesten_pos_drift_of_spectral_estimate ha hIn.transverse.kesten H o.val μ hfg hna hs hg
  have hpW : HasPositiveDrift H W μ o :=
    Transverse.drift_of_equivariant_isometry (G := H) (o := o) (μ := μ)
      (Subtype.val : W → X) isometry_subtype_coe (fun _ _ => rfl) hp
  have haxis : ∃ g : H, IsHyperbolicIsometry (fun y : W => g • y) :=
    exists_axis_in_carrier ha hIn.hBH hIn.orbit_duality hw hne H inv o.val μ hfg hna hs hg hp
  have hdim := Transverse.carrier_boundary_dimension hIn
    (Transverse.isCAT0_subtype ha.1 hw) (hIn.boundary hne hw) hd o
  obtain ⟨Λ, hΛ, hsep⟩ := lemma_5_1_uniform_parallel_flats hne hd hIn
  have hconst : LocalHausdorffTendsto (fun _ : ℕ => (fun x : X => (1 : Γ) • x) '' W) W := by
    intro p R ε hε
    exact ⟨0, fun _ _ _ _ => by simpa using hε⟩
  have hb := CarrierPeriod.intrinsic_bound (hsep (fun _ => 1) W hw hne hconst)
  have hiso (h : H) : Isometry (fun y : W => h • y) :=
    Isometry.of_dist_eq fun y z => (ha.2.1 h.val).dist_eq y.val z.val
  exact RankTwo.free_of_axis (hIn.boundary hne hw) (hIn.support hne hw H) hdim ⟨Λ, hΛ, hb⟩
    (lemma_5_2_carrier_period hIn (carrierPeriodInputs X) hw hne hd)
    hfg hiso μ hs hg hpW hfix haxis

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
    have hH₀Γ_fg := group_fg_of_mulEquiv eH₀ hH₀fg
    have hH₀Γ_nonam : ¬ IsAmenableGroup H₀Γ := fun h =>
      hH₀nonam (isAmenableGroup_of_mulEquiv eH₀.symm h)
    have hH₀Γ_W : ∀ h : H₀Γ, ∀ x ∈ W, h.1 • x ∈ W := by
      intro h x hx
      rcases h.2 with ⟨a, _, haeq⟩
      change (a : Γ) = h.1 at haeq
      rw [← haeq]
      exact hHW a x hx
    have hF_H₀Γ := free_in_carrier hact W hW_conv hW_ne hW_dim hIn H₀Γ hH₀Γ_fg hH₀Γ_nonam hH₀Γ_W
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
