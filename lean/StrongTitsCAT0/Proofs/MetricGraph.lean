-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Defs
public import StrongTitsCAT0.Proofs.CAT0Basics
public import StrongTitsCAT0.Proofs.Busemann

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 2: One-Dimensional Discrete-Branching Tits Components

Geometric deductions for Sections 2.1–2.2
- `geodesicRay_t2`, `isClosed_titsAngle_le` (`[BH99, Prop. II.9.5]`),
  `titsAngle_eq_pi_of_geodesicLine`, `boundaryFixes_iff_smul_eq` (using `IsCAT0 Y`);
- `lemma_2_1_realized` & `lemma_2_1` (`lem:diam_pi`): full proof that `E_r(M) = S × S`,
  `E_r(S) = S × S`, and `diam_T(S) = π` from cone compactness, lower semicontinuity, and
  density;
- `diam_M_le_half_pi_of_dense`: lower-semicontinuity bound when `θ_M = π / 2`;
- `exists_vertex_free_subinterval` & `dist_edge_min_formula`: derived from `vertices_sep`,
  `is_length_space`, and `open_edge`;
- `lemma_2_2_tripod` & `lemma_2_2_fixed` (`lem:graph_tripod`): geodesic triangles of perimeter
  `< 2π` in a complete CAT(1) metric graph are tripods. A group preserving a nonempty
  set of diameter at most π/2 has a fixed point under the stated action hypotheses.
- `compact_ball_line_loci_empty_interior` & `proposition_2_3` (`prop:graph_arcs`): proves
  empty interior of `A_k` in `(embed '' S) ×ˢ (embed '' S)` and constructs length-`π` Tits
  geodesics in `S` with central segment in `M`;
- `theorem_2_4_proof` (`thm:metric_graph`): elementary 3-point tent-function contradiction
  proving that `H` fixes a point in `C` or contains `F₂`.
-/

@[expose] public section

namespace StrongTitsCAT0

/-! ### Cone Topology & Tits Angle Foundations (`[BH99, Prop. II.9.5]`) -/

/-- Evaluation `ξ ↦ ξ t` is continuous in the cone topology on `GeodesicRay o`. -/
lemma continuous_geodesicRay_eval {Y : Type*} [MetricSpace Y] {o : Y} (t : NNReal) :
    Continuous (fun ξ : GeodesicRay o => ξ t) :=
  (continuous_eval_const (F := C(NNReal, Y)) t).comp
    (continuous_induced_dom (f := @GeodesicRay.toContinuousMap Y _ o))

/-- Distance from basepoint `o` to `ξ t` equals `t`. -/
lemma dist_geodesicRay_base {Y : Type*} [MetricSpace Y] {o : Y} (ξ : GeodesicRay o) (t : NNReal) :
    dist (ξ t) o = (t : ℝ) :=
  ray_dist_base ξ t

/-- Normalized chordal ratio `dist (ξ t) (η t) / (2 * t)` lies in `[0, 1]` for every `t > 0`. -/
lemma chordal_ratio_mem_Icc {Y : Type*} [MetricSpace Y] {o : Y}
    (ξ η : GeodesicRay o) (t : Set.Ioi (0 : ℝ)) :
    dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1) ∈ Set.Icc (0 : ℝ) 1 := by
  have ht : 0 < t.1 := t.2
  have h1 : dist (ξ ⟨t.1, t.2.le⟩) o = t.1 := dist_geodesicRay_base ξ ⟨t.1, t.2.le⟩
  have h2 : dist o (η ⟨t.1, t.2.le⟩) = t.1 := by
    rw [dist_comm]; exact dist_geodesicRay_base η ⟨t.1, t.2.le⟩
  have htri : dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) ≤ 2 * t.1 := by
    have := dist_triangle (ξ ⟨t.1, t.2.le⟩) o (η ⟨t.1, t.2.le⟩)
    linarith
  exact ⟨div_nonneg dist_nonneg (by linarith), (div_le_one (by linarith)).mpr htri⟩

/-- `titsAngle ξ η ≥ 0`. -/
lemma titsAngle_nonneg {Y : Type*} [MetricSpace Y] {o : Y} (ξ η : GeodesicRay o) :
    0 ≤ titsAngle ξ η := by
  unfold titsAngle
  have hbdd : BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) =>
      dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact (chordal_ratio_mem_Icc ξ η t).2⟩
  have hge0 : 0 ≤ ⨆ t : Set.Ioi (0 : ℝ),
      dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1) :=
    le_ciSup_of_le hbdd ⟨1, zero_lt_one⟩ (chordal_ratio_mem_Icc ξ η ⟨1, zero_lt_one⟩).1
  have : 0 ≤ Real.arcsin (⨆ t : Set.Ioi (0 : ℝ),
      dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) := by
    rw [Real.arcsin_nonneg]; exact hge0
  linarith

/-- `[BH99, Prop. II.9.5]`: The sublevel set `{(ξ, η) | titsAngle ξ η ≤ r}` is closed in
`GeodesicRay o × GeodesicRay o` (joint lower semicontinuity of the Tits angle in the cone
topology). -/
theorem isClosed_titsAngle_le {Y : Type*} [MetricSpace Y] {o : Y} (r : ℝ) :
    IsClosed {p : GeodesicRay o × GeodesicRay o | titsAngle p.1 p.2 ≤ r} := by
  by_cases hr0 : r < 0
  · have hempty : {p : GeodesicRay o × GeodesicRay o | titsAngle p.1 p.2 ≤ r} = ∅ := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hr0 (titsAngle_nonneg p.1 p.2)
    rw [hempty]; exact isClosed_empty
  · push Not at hr0
    have heq : {p : GeodesicRay o × GeodesicRay o | titsAngle p.1 p.2 ≤ r} =
        ⋂ t : Set.Ioi (0 : ℝ), {p : GeodesicRay o × GeodesicRay o |
          2 * Real.arcsin (dist (p.1 ⟨t.1, t.2.le⟩) (p.2 ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤ r} := by
      ext ⟨ξ, η⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      have hbdd : BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) =>
          dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) :=
        ⟨1, by rintro _ ⟨t, rfl⟩; exact (chordal_ratio_mem_Icc ξ η t).2⟩
      have hsup_le1 : (⨆ t : Set.Ioi (0 : ℝ),
          dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤ 1 :=
        ciSup_le fun t => (chordal_ratio_mem_Icc ξ η t).2
      have hsup_ge0 : 0 ≤ ⨆ t : Set.Ioi (0 : ℝ),
          dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1) :=
        le_ciSup_of_le hbdd ⟨1, zero_lt_one⟩ (chordal_ratio_mem_Icc ξ η ⟨1, zero_lt_one⟩).1
      constructor
      · intro h t
        have hle : dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1) ≤
            ⨆ s : Set.Ioi (0 : ℝ), dist (ξ ⟨s.1, s.2.le⟩) (η ⟨s.1, s.2.le⟩) / (2 * s.1) :=
          le_ciSup hbdd t
        have harc := Real.arcsin_le_arcsin hle
        unfold titsAngle at h
        linarith
      · intro hall
        unfold titsAngle
        by_cases hpi : Real.pi ≤ r
        · have h1 : Real.arcsin (⨆ t : Set.Ioi (0 : ℝ),
              dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤ Real.pi / 2 :=
            Real.arcsin_le_pi_div_two _
          linarith
        · push Not at hpi
          have hsin_le : (⨆ t : Set.Ioi (0 : ℝ),
              dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤ Real.sin (r / 2) := by
            refine ciSup_le fun t => ?_
            have ht := hall t
            have hmem := chordal_ratio_mem_Icc ξ η t
            have h1 : Real.arcsin (dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤ r / 2 := by
              linarith
            have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
              (Real.neg_pi_div_two_le_arcsin _) (by linarith) h1
            rwa [Real.sin_arcsin (by linarith [hmem.1]) hmem.2] at hsin
          have harc := Real.arcsin_le_arcsin hsin_le
          rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)] at harc
          linarith
    rw [heq]
    refine isClosed_iInter fun t => ?_
    have hcont : Continuous (fun p : GeodesicRay o × GeodesicRay o =>
        2 * Real.arcsin (dist (p.1 ⟨t.1, t.2.le⟩) (p.2 ⟨t.1, t.2.le⟩) / (2 * t.1))) :=
      continuous_const.mul (Real.continuous_arcsin.comp
        (((continuous_geodesicRay_eval ⟨t.1, t.2.le⟩).comp continuous_fst).dist
          ((continuous_geodesicRay_eval ⟨t.1, t.2.le⟩).comp continuous_snd) |>.div_const _))
    exact isClosed_le hcont continuous_const

/-- If two rays `ξ, η` stay within bounded distance of opposite ends of a geodesic line `σ`,
then `titsAngle ξ η = π`. -/
theorem titsAngle_eq_pi_of_geodesicLine {Y : Type*} [MetricSpace Y] {o : Y}
    {ξ η : GeodesicRay o} {σ : ℝ → Y} (hσ : IsGeodesicLine σ)
    (h1 : ∃ B : ℝ, ∀ t : NNReal, dist (ξ t) (σ t) ≤ B)
    (h2 : ∃ B : ℝ, ∀ t : NNReal, dist (η t) (σ (-t)) ≤ B) :
    titsAngle ξ η = Real.pi := by
  obtain ⟨B₁, hB₁⟩ := h1
  obtain ⟨B₂, hB₂⟩ := h2
  have hbdd : BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) =>
      dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact (chordal_ratio_mem_Icc ξ η t).2⟩
  have hsup_eq1 : (⨆ t : Set.Ioi (0 : ℝ),
      dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) = 1 := by
    apply le_antisymm (ciSup_le fun t => (chordal_ratio_mem_Icc ξ η t).2)
    by_contra hlt
    push Not at hlt
    let δ : ℝ := 1 - ⨆ t : Set.Ioi (0 : ℝ),
      dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    let T : ℝ := max 1 ((|B₁| + |B₂| + 1) / δ)
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let t₀ : Set.Ioi (0 : ℝ) := ⟨T, hT_pos⟩
    have hle := le_ciSup hbdd t₀
    have hline : dist (σ T) (σ (-T)) = 2 * T := by
      rw [hσ T (-T), show T - (-T) = 2 * T by ring, abs_of_pos (by linarith)]
    have htri1 := dist_triangle (σ T) (ξ ⟨T, hT_pos.le⟩) (σ (-T))
    have htri2 := dist_triangle (ξ ⟨T, hT_pos.le⟩) (η ⟨T, hT_pos.le⟩) (σ (-T))
    rw [dist_comm (σ T) (ξ ⟨T, hT_pos.le⟩)] at htri1
    have hd_ge : 2 * T - (|B₁| + |B₂|) ≤ dist (ξ ⟨T, hT_pos.le⟩) (η ⟨T, hT_pos.le⟩) := by
      have ha : dist (ξ ⟨T, hT_pos.le⟩) (σ T) ≤ |B₁| := le_trans (hB₁ ⟨T, hT_pos.le⟩) (le_abs_self B₁)
      have hb : dist (η ⟨T, hT_pos.le⟩) (σ (-T)) ≤ |B₂| := le_trans (hB₂ ⟨T, hT_pos.le⟩) (le_abs_self B₂)
      linarith
    have hrat : 1 - (|B₁| + |B₂|) / (2 * T) ≤
        dist (ξ ⟨T, hT_pos.le⟩) (η ⟨T, hT_pos.le⟩) / (2 * T) := by
      have hrewrite : (2 * T - (|B₁| + |B₂|)) / (2 * T) = 1 - (|B₁| + |B₂|) / (2 * T) := by
        field_simp [hT_pos.ne']
      rw [← hrewrite]
      exact div_le_div_of_nonneg_right hd_ge (by linarith)
    have hT_ge : (|B₁| + |B₂| + 1) / δ ≤ T := le_max_right _ _
    have hsmall : (|B₁| + |B₂|) / (2 * T) < δ := by
      have h1 : |B₁| + |B₂| + 1 ≤ T * δ := (div_le_iff₀ hδ).mp hT_ge
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [abs_nonneg B₁, abs_nonneg B₂]
    dsimp only [t₀, δ] at hle hsmall
    linarith
  unfold titsAngle
  rw [hsup_eq1, Real.arcsin_one]
  ring

/-- In a CAT(0) space, two rays from `o` at bounded distance from each other are identical
(`titsAngle ξ η = 0`). -/
theorem geodesicRay_eq_of_bounded_dist {Y : Type*} [MetricSpace Y] {o : Y}
    (hY : IsCAT0 Y) {ξ η : GeodesicRay o}
    (hbdd : ∃ B : ℝ, ∀ t : NNReal, dist (ξ t) (η t) ≤ B) :
    ξ = η := by
  obtain ⟨B, hB⟩ := hbdd
  ext t
  by_cases ht0 : (t : ℝ) = 0
  · have ht : t = 0 := NNReal.eq ht0
    subst ht; rw [ξ.map_zero', η.map_zero']
  · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2 (Ne.symm ht0)
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    by_contra hpos
    push Not at hpos
    let T : ℝ := max (t : ℝ) ((|B| + 1) * (t : ℝ) / dist (ξ t) (η t))
    have hT_ge_t : (t : ℝ) ≤ T := le_max_left _ _
    have hT_pos : 0 < T := lt_of_lt_of_le ht_pos hT_ge_t
    let Tnn : NNReal := Real.toNNReal T
    have hTnn_coe : (Tnn : ℝ) = T := Real.coe_toNNReal T hT_pos.le
    have hdo_ξ : dist o (ξ Tnn) = T := by rw [dist_comm, dist_geodesicRay_base, hTnn_coe]
    have hdo_η : dist o (η Tnn) = T := by rw [dist_comm, dist_geodesicRay_base, hTnn_coe]
    let γ : ℝ → Y := fun u => ξ (Real.toNNReal (u * T))
    let η' : ℝ → Y := fun u => η (Real.toNNReal (u * T))
    have hγ : IsGeodesicSegment o (ξ Tnn) γ := by
      refine ⟨by simp [γ, ξ.map_zero'], by simp [γ, Tnn], fun s hs u hu => ?_⟩
      change dist (ξ (Real.toNNReal (s * T))) (ξ (Real.toNNReal (u * T))) = |s - u| * dist o (ξ Tnn)
      rw [ξ.dist_eq, hdo_ξ, Real.coe_toNNReal _ (mul_nonneg hs.1 hT_pos.le),
        Real.coe_toNNReal _ (mul_nonneg hu.1 hT_pos.le), ← sub_mul, abs_mul, abs_of_pos hT_pos]
    have hη' : IsGeodesicSegment o (η Tnn) η' := by
      refine ⟨by simp [η', η.map_zero'], by simp [η', Tnn], fun s hs u hu => ?_⟩
      change dist (η (Real.toNNReal (s * T))) (η (Real.toNNReal (u * T))) = |s - u| * dist o (η Tnn)
      rw [η.dist_eq, hdo_η, Real.coe_toNNReal _ (mul_nonneg hs.1 hT_pos.le),
        Real.coe_toNNReal _ (mul_nonneg hu.1 hT_pos.le), ← sub_mul, abs_mul, abs_of_pos hT_pos]
    have hu_mem : (t : ℝ) / T ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht_pos.le hT_pos.le, (div_le_one hT_pos).mpr hT_ge_t⟩
    have hconv := dist_geodesic_le_of_same_origin hY hγ hη' hu_mem
    have hnn_t : Real.toNNReal ((t : ℝ) / T * T) = t := by
      rw [div_mul_cancel₀ _ hT_pos.ne', Real.toNNReal_coe]
    have hγ_val : γ ((t : ℝ) / T) = ξ t := by change ξ _ = ξ t; rw [hnn_t]
    have hη_val : η' ((t : ℝ) / T) = η t := by change η _ = η t; rw [hnn_t]
    rw [hγ_val, hη_val] at hconv
    have hBT : dist (ξ Tnn) (η Tnn) ≤ |B| := le_trans (hB Tnn) (le_abs_self B)
    have h1 : dist (ξ t) (η t) ≤ (t : ℝ) / T * |B| :=
      le_trans hconv (mul_le_mul_of_nonneg_left hBT hu_mem.1)
    have hT_ge2 : (|B| + 1) * (t : ℝ) / dist (ξ t) (η t) ≤ T := le_max_right _ _
    have h2 : (|B| + 1) * (t : ℝ) ≤ T * dist (ξ t) (η t) := (div_le_iff₀ hpos).mp hT_ge2
    have h3 : T * dist (ξ t) (η t) ≤ (t : ℝ) * |B| := by
      have := mul_le_mul_of_nonneg_left h1 hT_pos.le
      have hmul : T * ((t : ℝ) / T * |B|) = (t : ℝ) * |B| := by field_simp [hT_pos.ne']
      linarith
    nlinarith [ht_pos]

/-! ### Helper Lemmas on Unit Geodesics -/

/-- Continuity of a unit-speed geodesic on `[0, dist x y]`. -/
lemma continuousOn_isUnitGeodesic {C : Type*} [MetricSpace C] {x y : C} {γ : ℝ → C}
    (hγ : IsUnitGeodesic x y γ) : ContinuousOn γ (Set.Icc (0 : ℝ) (dist x y)) := by
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  refine ⟨ε, hε, fun t ht hst => ?_⟩
  rw [hγ.2.2 t ht s hs]
  simpa [Real.dist_eq] using hst

/-- Distance from `γ 0 = x` to `γ t` along a unit-speed geodesic equals `t`. -/
lemma dist_isUnitGeodesic_left {C : Type*} [MetricSpace C] {x y : C} {γ : ℝ → C}
    (hγ : IsUnitGeodesic x y γ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (dist x y)) :
    dist x (γ t) = t := by
  rw [← hγ.1, hγ.2.2 0 ⟨le_rfl, dist_nonneg⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]

/-- Distance from `γ t` to `γ (dist x y) = y` along a unit-speed geodesic equals `dist x y - t`. -/
lemma dist_isUnitGeodesic_right {C : Type*} [MetricSpace C] {x y : C} {γ : ℝ → C}
    (hγ : IsUnitGeodesic x y γ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (dist x y)) :
    dist (γ t) y = dist x y - t := by
  have h1 : dist (γ t) (γ (dist x y)) = |t - dist x y| :=
    hγ.2.2 t ht (dist x y) ⟨dist_nonneg, le_rfl⟩
  rw [hγ.2.1] at h1
  have hle : t - dist x y ≤ 0 := by linarith [ht.2]
  rw [abs_of_nonpos hle] at h1
  linarith

/-- Concatenation of two unit-speed geodesics `α` (from `x` to `m`) and `β` (from `m` to `z`)
when `dist x z = dist x m + dist m z` is a unit-speed geodesic from `x` to `z`. -/
lemma isUnitGeodesic_concat {C : Type*} [MetricSpace C] {x m z : C} {α β : ℝ → C}
    (hα : IsUnitGeodesic x m α) (hβ : IsUnitGeodesic m z β)
    (hadd : dist x z = dist x m + dist m z) :
    IsUnitGeodesic x z (fun t => if t ≤ dist x m then α t else β (t - dist x m)) := by
  let δ : ℝ → C := fun t => if t ≤ dist x m then α t else β (t - dist x m)
  refine ⟨by simp [dist_nonneg, hα.1], ?_, fun s hs t ht => ?_⟩
  · by_cases h0 : dist x z ≤ dist x m
    · have hmz0 : dist m z = 0 := by linarith [dist_nonneg (x := m) (y := z)]
      have hmz : m = z := dist_eq_zero.mp hmz0
      have hxz : dist x z = dist x m := by linarith
      simp [hxz, hα.2.1, hmz]
    · simp [h0, show dist x z - dist x m = dist m z by linarith, hβ.2.1]
  · have hdist_le : ∀ u ∈ Set.Icc (0 : ℝ) (dist x z), ∀ v ∈ Set.Icc (0 : ℝ) (dist x z),
        u ≤ v → dist (δ u) (δ v) = v - u := by
      intro u hu v hv huv
      by_cases hu' : u ≤ dist x m
      · by_cases hv' : v ≤ dist x m
        · simp only [δ, hu', hv', ↓reduceIte]
          rw [hα.2.2 u ⟨hu.1, hu'⟩ v ⟨hv.1, hv'⟩, abs_of_nonpos (by linarith)]; ring
        · simp only [δ, hu', hv', ↓reduceIte]
          have hdu : dist (α u) m = dist x m - u := dist_isUnitGeodesic_right hα ⟨hu.1, hu'⟩
          have hdv : dist m (β (v - dist x m)) = v - dist x m :=
            dist_isUnitGeodesic_left hβ ⟨by have := not_le.mp hv'; linarith, by linarith [hv.2, hadd]⟩
          have hdu0 : dist x (α u) = u := dist_isUnitGeodesic_left hα ⟨hu.1, hu'⟩
          have hdv1 : dist (β (v - dist x m)) z = dist x z - v := by
            have := dist_isUnitGeodesic_right hβ (t := v - dist x m)
              ⟨by have := not_le.mp hv'; linarith, by linarith [hv.2, hadd]⟩
            linarith
          have hup : dist (α u) (β (v - dist x m)) ≤ v - u := by
            calc dist (α u) (β (v - dist x m))
                ≤ dist (α u) m + dist m (β (v - dist x m)) := dist_triangle _ _ _
              _ = v - u := by linarith
          have hlo : dist x z ≤ dist x (α u) + dist (α u) (β (v - dist x m)) +
              dist (β (v - dist x m)) z := by
            have t1 := dist_triangle x (α u) z
            have t2 := dist_triangle (α u) (β (v - dist x m)) z
            linarith
          linarith
      · have hv' : ¬ v ≤ dist x m := by linarith
        simp only [δ, hu', hv', ↓reduceIte]
        rw [hβ.2.2 (u - dist x m) ⟨by linarith, by linarith [hu.2]⟩
                   (v - dist x m) ⟨by linarith, by linarith [hv.2]⟩]
        have : (u - dist x m) - (v - dist x m) = -(v - u) := by ring
        rw [this, abs_neg, abs_of_nonneg (by linarith)]
    rcases le_total s t with hst | hts
    · rw [hdist_le s hs t ht hst, abs_of_nonpos (by linarith)]; ring
    · rw [dist_comm, hdist_le t ht s hs hts, abs_of_nonneg (by linarith)]

/-- If `dist x z < π` and `dist x z = dist x m + dist m z`, then the unique unit geodesic `γ`
from `x` to `z` passes through `m` at time `dist x m`. -/
lemma unique_geod_passes_through {C : Type*} [MetricSpace C] (hG : CompleteCAT1MetricGraph C)
    {x m z : C} {γ : ℝ → C} (hγ : IsUnitGeodesic x z γ) (hlt : dist x z < Real.pi)
    (hadd : dist x z = dist x m + dist m z) :
    γ (dist x m) = m := by
  have hxm_lt : dist x m < Real.pi := by linarith [dist_nonneg (x := m) (y := z)]
  have hmz_lt : dist m z < Real.pi := by linarith [dist_nonneg (x := x) (y := m)]
  obtain ⟨α, hα⟩ := (hG.unique_geod x m hxm_lt).1
  obtain ⟨β, hβ⟩ := (hG.unique_geod m z hmz_lt).1
  have hδ := isUnitGeodesic_concat hα hβ hadd
  have huniq := (hG.unique_geod x z hlt).2 γ _ hγ hδ (dist x m)
    ⟨dist_nonneg, by linarith [dist_nonneg (x := m) (y := z)]⟩
  rw [huniq]
  simp [hα.2.1]

/-- Derived from `CompleteCAT1MetricGraph.vertices_sep`: every nondegenerate geodesic segment
contains a vertex-free subinterval `p : [0, len] → C` of length `0 < len < π / 2`. -/
theorem exists_vertex_free_subinterval {C : Type*} [MetricSpace C]
    (hG : CompleteCAT1MetricGraph C) {x y : C} {γ : ℝ → C}
    (hγ : IsUnitGeodesic x y γ) (hpos : 0 < dist x y) :
    ∃ (p : ℝ → C) (len : ℝ),
      0 < len ∧ len < Real.pi / 2 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) len, p t ∈ γ '' Set.Icc (0 : ℝ) (dist x y)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) len, ∀ t ∈ Set.Icc (0 : ℝ) len, dist (p s) (p t) = |s - t|) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) len, p t ∉ hG.vertices) := by
  let M : ℝ := min (dist x y) (min (hG.alphaMin / 2) (Real.pi / 4))
  have hM_pos : 0 < M :=
    lt_min hpos (lt_min (by linarith [hG.alphaMin_pos]) (by linarith [Real.pi_pos]))
  have hM_le_d : M ≤ dist x y := min_le_left _ _
  have hM_lt_alpha : M < hG.alphaMin := by
    have h1 : M ≤ hG.alphaMin / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith [hG.alphaMin_pos]
  have hM_lt_pi2 : M / 2 < Real.pi / 2 := by
    have h1 : M ≤ Real.pi / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith [Real.pi_pos]
  by_cases hfirst : ∀ t ∈ Set.Ioo (0 : ℝ) (M / 2), γ t ∉ hG.vertices
  · refine ⟨γ, M / 2, by linarith, hM_lt_pi2,
      fun t ht => ⟨t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩,
      fun s hs t ht => hγ.2.2 s ⟨hs.1, by linarith [hs.2]⟩ t ⟨ht.1, by linarith [ht.2]⟩,
      hfirst⟩
  · push Not at hfirst
    obtain ⟨t₀, ht₀, ht₀_v⟩ := hfirst
    refine ⟨fun t => γ (M / 2 + t), M / 2, by linarith, hM_lt_pi2,
      fun t ht => ⟨M / 2 + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩,
      fun s hs t ht => ?_, fun t ht hv => ?_⟩
    · rw [hγ.2.2 (M / 2 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
                 (M / 2 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      congr 1; ring
    · have hdist : dist (γ t₀) (γ (M / 2 + t)) = |(t₀) - (M / 2 + t)| :=
        hγ.2.2 t₀ ⟨ht₀.1.le, by linarith [ht₀.2]⟩ (M / 2 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hne : γ t₀ ≠ γ (M / 2 + t) := by
        intro heq
        rw [heq, dist_self] at hdist
        have : 0 < (M / 2 + t) - t₀ := by linarith [ht₀.2, ht.1]
        have habs : |t₀ - (M / 2 + t)| = (M / 2 + t) - t₀ := by
          rw [abs_sub_comm, abs_of_pos this]
        linarith
      have hsep := hG.vertices_sep (γ t₀) ht₀_v (γ (M / 2 + t)) hv hne
      have habs : |t₀ - (M / 2 + t)| < M := by
        rw [abs_sub_comm, abs_of_pos (by linarith [ht₀.2, ht.1])]
        linarith [ht₀.1, ht.2]
      linarith

/-- Derived from `CompleteCAT1MetricGraph.is_length_space`, `CompleteCAT1MetricGraph.open_edge`,
and the triangle inequality: for any vertex-free geodesic subarc `p : [0, len] → C`
(`0 < len < π / 2`), any `ζ ∉ p([0, len])`, and any `t ∈ (0, len)`,
`dist ζ (p t) = min (dist ζ (p 0) + t) (dist ζ (p len) + (len - t))`. -/
theorem dist_edge_min_formula {C : Type*} [MetricSpace C]
    (hG : CompleteCAT1MetricGraph C) {p : ℝ → C} {len : ℝ}
    (hlen_pos : 0 < len) (hlen_lt : len < Real.pi / 2)
    (hp_isom : ∀ s ∈ Set.Icc (0 : ℝ) len, ∀ t ∈ Set.Icc (0 : ℝ) len, dist (p s) (p t) = |s - t|)
    (hp_novert : ∀ t ∈ Set.Ioo (0 : ℝ) len, p t ∉ hG.vertices)
    (ζ : C) (hζ : ∀ t ∈ Set.Icc (0 : ℝ) len, ζ ≠ p t)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) len) :
    dist ζ (p t) = min (dist ζ (p 0) + t) (dist ζ (p len) + (len - t)) := by
  have h1 : dist ζ (p t) ≤ dist ζ (p 0) + t := by
    have h0t : dist (p 0) (p t) = t := by
      rw [hp_isom 0 ⟨le_rfl, hlen_pos.le⟩ t ⟨ht.1.le, ht.2.le⟩, zero_sub, abs_neg, abs_of_pos ht.1]
    linarith [dist_triangle ζ (p 0) (p t)]
  have h2 : dist ζ (p t) ≤ dist ζ (p len) + (len - t) := by
    have htl : dist (p len) (p t) = len - t := by
      rw [hp_isom len ⟨hlen_pos.le, le_rfl⟩ t ⟨ht.1.le, ht.2.le⟩, abs_of_pos (by linarith [ht.2])]
    linarith [dist_triangle ζ (p len) (p t)]
  apply le_antisymm (le_min h1 h2)
  have hJ_open : IsOpen (p '' Set.Ioo (0 : ℝ) len) :=
    hG.open_edge p len hlen_pos hlen_lt hp_isom hp_novert
  have hp_cont : ContinuousOn p (Set.Icc (0 : ℝ) len) := by
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    refine ⟨ε, hε, fun u hu hus => ?_⟩
    rw [hp_isom u hu s hs]
    simpa [Real.dist_eq] using hus
  have hK_closed : IsClosed (p '' Set.Icc (0 : ℝ) len) :=
    (isCompact_Icc.image_of_continuousOn hp_cont).isClosed
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨α, hα_cont, hα0, hα1, hα_len⟩ := hG.is_length_space ζ (p t) ε hε
  let J : Set C := p '' Set.Ioo (0 : ℝ) len
  let A : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ α ⁻¹' Jᶜ
  have h0A : (0 : ℝ) ∈ A := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [Set.mem_preimage, Set.mem_compl_iff, hα0]
    rintro ⟨u, hu, hu_eq⟩
    exact hζ u ⟨hu.1.le, hu.2.le⟩ hu_eq.symm
  have hA_closed : IsClosed A := hα_cont.preimage_isClosed_of_isClosed isClosed_Icc hJ_open.isClosed_compl
  have hA_bdd : BddAbove A := ⟨1, fun s hs => hs.1.2⟩
  let s₀ : ℝ := sSup A
  have hs₀_A : s₀ ∈ A := hA_closed.csSup_mem ⟨0, h0A⟩ hA_bdd
  have hs₀_lt1 : s₀ < 1 := by
    refine lt_of_le_of_ne hs₀_A.1.2 fun h1eq => ?_
    have hmem : α 1 ∈ J := by rw [hα1]; exact ⟨t, ht, rfl⟩
    have hnot : α 1 ∉ J := by rw [← h1eq]; exact hs₀_A.2
    exact hnot hmem
  have hu_seq : ∀ n : ℕ, s₀ + (1 - s₀) / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 ∧
      α (s₀ + (1 - s₀) / ((n : ℝ) + 2)) ∈ p '' Set.Icc (0 : ℝ) len := by
    intro n
    have hpos : 0 < (1 - s₀) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
    have hle : (1 - s₀) / ((n : ℝ) + 2) ≤ 1 - s₀ :=
      div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hu_in : s₀ + (1 - s₀) / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hs₀_A.1.1], by linarith⟩
    refine ⟨hu_in, ?_⟩
    have hnotA : s₀ + (1 - s₀) / ((n : ℝ) + 2) ∉ A := fun hA => by
      have := le_csSup hA_bdd hA; linarith
    have hinJ : α (s₀ + (1 - s₀) / ((n : ℝ) + 2)) ∈ J := by
      by_contra hnotJ; exact hnotA ⟨hu_in, hnotJ⟩
    rcases hinJ with ⟨r, hr, hreq⟩
    exact ⟨r, ⟨hr.1.le, hr.2.le⟩, hreq⟩
  have hu_tend : Filter.Tendsto (fun n : ℕ => s₀ + (1 - s₀) / ((n : ℝ) + 2))
      Filter.atTop (nhds s₀) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (1 - s₀) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.add h0
  have hα_tend : Filter.Tendsto (fun n : ℕ => α (s₀ + (1 - s₀) / ((n : ℝ) + 2)))
      Filter.atTop (nhds (α s₀)) :=
    (hα_cont s₀ hs₀_A.1).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
        (Filter.Eventually.of_forall fun n => (hu_seq n).1))
  have hαs₀_K : α s₀ ∈ p '' Set.Icc (0 : ℝ) len :=
    hK_closed.mem_of_tendsto hα_tend (Filter.Eventually.of_forall fun n => (hu_seq n).2)
  rcases hαs₀_K with ⟨r, hr_Icc, hr_eq⟩
  have hr_bdry : r = 0 ∨ r = len := by
    by_contra hne; push Not at hne
    have hr_oo : r ∈ Set.Ioo (0 : ℝ) len :=
      ⟨lt_of_le_of_ne hr_Icc.1 (Ne.symm hne.1), lt_of_le_of_ne hr_Icc.2 hne.2⟩
    exact hs₀_A.2 ⟨r, hr_oo, hr_eq⟩
  have hlen_s₀ := hα_len s₀ hs₀_A.1
  rw [← hr_eq] at hlen_s₀
  rcases hr_bdry with rfl | hrl
  · have h0t : dist (p 0) (p t) = t := by
      rw [hp_isom 0 ⟨le_rfl, hlen_pos.le⟩ t ⟨ht.1.le, ht.2.le⟩, zero_sub, abs_neg, abs_of_pos ht.1]
    rw [h0t] at hlen_s₀
    exact le_trans (min_le_left _ _) hlen_s₀
  · rw [hrl] at hlen_s₀
    have hlt : dist (p len) (p t) = len - t := by
      rw [hp_isom len ⟨hlen_pos.le, le_rfl⟩ t ⟨ht.1.le, ht.2.le⟩, abs_of_pos (by linarith [ht.2])]
    rw [hlt] at hlen_s₀
    exact le_trans (min_le_right _ _) hlen_s₀

/-- Equivalence between `BoundaryFixes h (embed x)` and `h • x = x` derived from
`IsCAT0 Y` and `embed_equivar`. -/
theorem boundaryFixes_iff_smul_eq {Y C H : Type*} [MetricSpace Y] [ProperSpace Y] [MetricSpace C]
    [Group H] [MulAction H Y] [MulAction H C] {o : Y}
    (hY : IsCAT0 Y) (hB : MetricGraphBoundaryInput (Y := Y) (C := C) (H := H) o)
    (h : H) (x : C) :
    BoundaryFixes h (hB.embed x) ↔ h • x = x := by
  constructor
  · rintro ⟨B₁, hB₁⟩
    obtain ⟨B₂, hB₂⟩ := hB.embed_equivar h x
    have hbdd : ∃ B : ℝ, ∀ t : NNReal, dist (hB.embed (h • x) t) (hB.embed x t) ≤ B :=
      ⟨B₁ + B₂, fun t => by
        have t1 := dist_triangle (hB.embed (h • x) t) (h • hB.embed x t) (hB.embed x t)
        rw [dist_comm (h • hB.embed x t) (hB.embed x t)] at t1
        linarith [hB₁ t, hB₂ t]⟩
    exact hB.embed_inj (geodesicRay_eq_of_bounded_dist hY hbdd)
  · intro hfix
    obtain ⟨B, hB'⟩ := hB.embed_equivar h x
    rw [hfix] at hB'
    exact ⟨B, hB'⟩

/-- Translating two ideal points by the same ambient isometry preserves
their angular distance. Only bounded distance to the translated rays is needed. -/
lemma angle_of_translation {Y H : Type*} [MetricSpace Y] [Group H] [MulAction H Y] {o : Y}
    (hY : IsCAT0 Y) (hiso : ∀ h : H, Isometry (fun y : Y => h • y))
    (h : H) {x y u v : GeodesicRay o}
    (hu : ∃ B : ℝ, ∀ t : NNReal, dist (u t) (h • x t) ≤ B)
    (hv : ∃ B : ℝ, ∀ t : NNReal, dist (v t) (h • y t) ≤ B) :
    titsAngle u v = titsAngle x y := by
  have hle_dir : ∀ (ξ₁ ξ₂ η₁ η₂ : GeodesicRay o),
      (∃ B : ℝ, ∀ t : NNReal, dist (ξ₁ t) (ξ₂ t) ≤ dist (η₁ t) (η₂ t) + B) →
      titsAngle ξ₁ ξ₂ ≤ titsAngle η₁ η₂ := by
    intro ξ₁ ξ₂ η₁ η₂ ⟨B, hB_dist⟩
    -- Monotonicity of `t ↦ dist (ξ₁ t) (ξ₂ t) / (2 * t)` by `dist_geodesic_le_of_same_origin`!
    have hmono : ∀ (s t : Set.Ioi (0 : ℝ)), s.1 ≤ t.1 →
        dist (ξ₁ ⟨s.1, s.2.le⟩) (ξ₂ ⟨s.1, s.2.le⟩) / (2 * s.1) ≤
        dist (ξ₁ ⟨t.1, t.2.le⟩) (ξ₂ ⟨t.1, t.2.le⟩) / (2 * t.1) := by
      intro s t hst
      have hs : 0 < s.1 := s.2
      have ht : 0 < t.1 := t.2
      let γ₁ : ℝ → Y := fun u => ξ₁ (Real.toNNReal (u * t.1))
      let γ₂ : ℝ → Y := fun u => ξ₂ (Real.toNNReal (u * t.1))
      have hdo1 : dist o (ξ₁ ⟨t.1, ht.le⟩) = t.1 := by rw [dist_comm]; exact ray_dist_base ξ₁ ⟨t.1, ht.le⟩
      have hdo2 : dist o (ξ₂ ⟨t.1, ht.le⟩) = t.1 := by rw [dist_comm]; exact ray_dist_base ξ₂ ⟨t.1, ht.le⟩
      have hγ₁ : IsGeodesicSegment o (ξ₁ ⟨t.1, ht.le⟩) γ₁ := by
        refine ⟨by simp [γ₁, ξ₁.map_zero'], ?_, fun a ha b hb => ?_⟩
        · change ξ₁ (Real.toNNReal (1 * t.1)) = ξ₁ ⟨t.1, ht.le⟩
          exact congrArg ξ₁ (NNReal.eq (by rw [one_mul, Real.coe_toNNReal _ ht.le]; rfl))
        · change dist (ξ₁ (Real.toNNReal (a * t.1))) (ξ₁ (Real.toNNReal (b * t.1))) =
            |a - b| * dist o (ξ₁ ⟨t.1, ht.le⟩)
          rw [ξ₁.dist_eq, hdo1, Real.coe_toNNReal _ (mul_nonneg ha.1 ht.le),
            Real.coe_toNNReal _ (mul_nonneg hb.1 ht.le), ← sub_mul, abs_mul, abs_of_pos ht]
      have hγ₂ : IsGeodesicSegment o (ξ₂ ⟨t.1, ht.le⟩) γ₂ := by
        refine ⟨by simp [γ₂, ξ₂.map_zero'], ?_, fun a ha b hb => ?_⟩
        · change ξ₂ (Real.toNNReal (1 * t.1)) = ξ₂ ⟨t.1, ht.le⟩
          exact congrArg ξ₂ (NNReal.eq (by rw [one_mul, Real.coe_toNNReal _ ht.le]; rfl))
        · change dist (ξ₂ (Real.toNNReal (a * t.1))) (ξ₂ (Real.toNNReal (b * t.1))) =
            |a - b| * dist o (ξ₂ ⟨t.1, ht.le⟩)
          rw [ξ₂.dist_eq, hdo2, Real.coe_toNNReal _ (mul_nonneg ha.1 ht.le),
            Real.coe_toNNReal _ (mul_nonneg hb.1 ht.le), ← sub_mul, abs_mul, abs_of_pos ht]
      have hu_in : s.1 / t.1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.le ht.le, (div_le_one ht).mpr hst⟩
      have hconv := dist_geodesic_le_of_same_origin hY hγ₁ hγ₂ hu_in
      have h1 : γ₁ (s.1 / t.1) = ξ₁ ⟨s.1, hs.le⟩ := by
        change ξ₁ (Real.toNNReal (s.1 / t.1 * t.1)) = ξ₁ ⟨s.1, hs.le⟩
        rw [div_mul_cancel₀ _ ht.ne']
        exact congrArg ξ₁ (Subtype.ext (Real.coe_toNNReal _ hs.le))
      have h2 : γ₂ (s.1 / t.1) = ξ₂ ⟨s.1, hs.le⟩ := by
        change ξ₂ (Real.toNNReal (s.1 / t.1 * t.1)) = ξ₂ ⟨s.1, hs.le⟩
        rw [div_mul_cancel₀ _ ht.ne']
        exact congrArg ξ₂ (Subtype.ext (Real.coe_toNNReal _ hs.le))
      rw [h1, h2] at hconv
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hmul := mul_le_mul_of_nonneg_right hconv (show 0 ≤ 2 * t.1 by linarith)
      have hsimp : s.1 / t.1 * dist (ξ₁ ⟨t.1, ht.le⟩) (ξ₂ ⟨t.1, ht.le⟩) * (2 * t.1) =
          dist (ξ₁ ⟨t.1, ht.le⟩) (ξ₂ ⟨t.1, ht.le⟩) * (2 * s.1) := by field_simp [ht.ne']
      linarith
    have hbdd_η : BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) =>
        dist (η₁ ⟨t.1, t.2.le⟩) (η₂ ⟨t.1, t.2.le⟩) / (2 * t.1)) :=
      ⟨1, by rintro _ ⟨t, rfl⟩; exact (chordal_ratio_mem_Icc η₁ η₂ t).2⟩
    have hsup_le : (⨆ s : Set.Ioi (0 : ℝ),
        dist (ξ₁ ⟨s.1, s.2.le⟩) (ξ₂ ⟨s.1, s.2.le⟩) / (2 * s.1)) ≤
        (⨆ t : Set.Ioi (0 : ℝ),
        dist (η₁ ⟨t.1, t.2.le⟩) (η₂ ⟨t.1, t.2.le⟩) / (2 * t.1)) := by
      refine ciSup_le fun s => ?_
      refine le_of_forall_pos_le_add fun ε hε => ?_
      let T : ℝ := max s.1 ((max B 0 + 1) / (2 * ε))
      have hT_pos : 0 < T := lt_of_lt_of_le s.2 (le_max_left _ _)
      have h1 := hmono s ⟨T, hT_pos⟩ (le_max_left _ _)
      have h2 := hB_dist ⟨T, hT_pos.le⟩
      have h3 := le_ciSup hbdd_η ⟨T, hT_pos⟩
      have h4 : B / (2 * T) ≤ ε := by
        have hT2 : (max B 0 + 1) / (2 * ε) ≤ T := le_max_right _ _
        have hT3 : max B 0 + 1 ≤ T * (2 * ε) := (div_le_iff₀ (by linarith)).mp hT2
        rw [div_le_iff₀ (by linarith)]
        linarith [le_max_left B 0]
      have h5 : dist (ξ₁ ⟨T, hT_pos.le⟩) (ξ₂ ⟨T, hT_pos.le⟩) / (2 * T) ≤
          dist (η₁ ⟨T, hT_pos.le⟩) (η₂ ⟨T, hT_pos.le⟩) / (2 * T) + B / (2 * T) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right h2 (by linarith)
      linarith
    unfold titsAngle
    have harc := Real.arcsin_le_arcsin hsup_le
    linarith
  obtain ⟨Bx, hBx⟩ := hu
  obtain ⟨By, hBy⟩ := hv
  apply le_antisymm
  · refine hle_dir _ _ _ _ ⟨Bx + By, fun t => ?_⟩
    have h1 := dist_triangle (u t) (h • x t) (v t)
    have h2 := dist_triangle (h • x t) (h • y t) (v t)
    rw [(hiso h).dist_eq, dist_comm (h • y t) (v t)] at h2
    linarith [hBx t, hBy t]
  · refine hle_dir _ _ _ _ ⟨Bx + By, fun t => ?_⟩
    have h1 := dist_triangle (h • x t) (u t) (h • y t)
    have h2 := dist_triangle (u t) (v t) (h • y t)
    rw [(hiso h).dist_eq, dist_comm (h • x t) (u t)] at h1
    linarith [hBx t, hBy t]

/-- Invariance of `titsAngle` under an isometry `h` of `Y` via `embed_equivar`, derived from
`hiso h` and `IsCAT0 Y` (monotonicity of chordal comparison ratios). -/
lemma titsAngle_embed_smul {Y C H : Type*} [MetricSpace Y] [ProperSpace Y] [MetricSpace C]
    [Group H] [MulAction H Y] [MulAction H C] {o : Y}
    (hY : IsCAT0 Y) (hiso : ∀ h : H, Isometry (fun y : Y => h • y))
    (hB : MetricGraphBoundaryInput (Y := Y) (C := C) (H := H) o)
    (h : H) (x y : C) :
    titsAngle (hB.embed (h • x)) (hB.embed (h • y)) = titsAngle (hB.embed x) (hB.embed y) := by
  exact angle_of_translation hY hiso h (hB.embed_equivar h x) (hB.embed_equivar h y)

/-- Derived from `hiso` + `embed_equivar`: the induced `H`-action on `C` preserves all
distances `< π`. -/
lemma dist_smul_eq_of_lt_pi {Y C H : Type*} [MetricSpace Y] [ProperSpace Y] [MetricSpace C]
    [Group H] [MulAction H Y] [MulAction H C] {o : Y}
    (hY : IsCAT0 Y) (hiso : ∀ h : H, Isometry (fun y : Y => h • y))
    (hB : MetricGraphBoundaryInput (Y := Y) (C := C) (H := H) o)
    (h : H) (x y : C) (hlt : dist x y < Real.pi) :
    dist (h • x) (h • y) = dist x y := by
  have hang_lt : titsAngle (hB.embed x) (hB.embed y) < Real.pi :=
    lt_of_le_of_lt (hB.angle_le_tits x y) hlt
  have hang_eq := titsAngle_embed_smul hY hiso hB h x y
  rw [hB.tits_eq_angle_of_lt_pi (h • x) (h • y) (by rwa [hang_eq]),
    hang_eq, hB.tits_eq_angle_of_lt_pi x y hang_lt]

/-! ### Lemma 2.1 (`lem:diam_pi`): Realized Angles, Single-Component Containment, & Tits Diameter -/

/-- Lemma 2.1(1) (`lem:diam_pi` part 1): From cone compactness of `M` and `S`, joint lower
semicontinuity of `titsAngle` (`isClosed_titsAngle_le`), and `[STA26]` cone-density of realized
angles, every pair in S × S admits angle upper bounds r and π − r for witnesses
in M on the central interval and in S on the whole interval. For antipodal
pairs the two upper bounds are equalities by the triangle inequality. -/
theorem lemma_2_1_realized {Y C H : Type*} [MetricSpace Y] [ProperSpace Y] [MetricSpace C]
    [Group H] [MulAction H Y] [MulAction H C] {o : Y}
    (hB : MetricGraphBoundaryInput (Y := Y) (C := C) (H := H) o)
    (hnoF : ¬ ContainsFreeSubgroup2 H) :
    (∀ u ∈ hB.S, ∀ v ∈ hB.S, ∀ r ∈ Set.Icc (Real.pi - hB.thetaM) hB.thetaM,
      ∃ q ∈ hB.M, titsAngle u q ≤ r ∧ titsAngle q v ≤ Real.pi - r) ∧
    (∀ u ∈ hB.S, ∀ v ∈ hB.S, ∀ r ∈ Set.Icc (0 : ℝ) Real.pi,
      ∃ q ∈ hB.S, titsAngle u q ≤ r ∧ titsAngle q v ≤ Real.pi - r) := by
  have hproj : ∀ (K : Set (GeodesicRay o)) (hK : IsCompact K) (r : ℝ),
      hB.S ×ˢ hB.S ⊆ closure
        {p : GeodesicRay o × GeodesicRay o | p.1 ∈ hB.S ∧ p.2 ∈ hB.S ∧
          ∃ q ∈ K, titsAngle p.1 q ≤ r ∧ titsAngle q p.2 ≤ Real.pi - r} →
      ∀ u ∈ hB.S, ∀ v ∈ hB.S,
        ∃ q ∈ K, titsAngle u q ≤ r ∧ titsAngle q v ≤ Real.pi - r := by
    intro K hK r hdense u hu v hv
    let F : Set ((GeodesicRay o × GeodesicRay o) × GeodesicRay o) :=
      ((hB.S ×ˢ hB.S) ×ˢ K) ∩
      {t | titsAngle t.1.1 t.2 ≤ r} ∩
      {t | titsAngle t.2 t.1.2 ≤ Real.pi - r}
    have hF_comp : IsCompact F := by
      have hprod : IsCompact ((hB.S ×ˢ hB.S) ×ˢ K) := (hB.S_compact.prod hB.S_compact).prod hK
      have hc1 : IsClosed {t : (GeodesicRay o × GeodesicRay o) × GeodesicRay o |
          titsAngle t.1.1 t.2 ≤ r} :=
        (isClosed_titsAngle_le r).preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
      have hc2 : IsClosed {t : (GeodesicRay o × GeodesicRay o) × GeodesicRay o |
          titsAngle t.2 t.1.2 ≤ Real.pi - r} :=
        (isClosed_titsAngle_le (Real.pi - r)).preimage
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
      exact (hprod.inter_right hc1).inter_right hc2
    have hE_closed : IsClosed (Prod.fst '' F) := (hF_comp.image continuous_fst).isClosed
    have hsub : {p : GeodesicRay o × GeodesicRay o | p.1 ∈ hB.S ∧ p.2 ∈ hB.S ∧
          ∃ q ∈ K, titsAngle p.1 q ≤ r ∧ titsAngle q p.2 ≤ Real.pi - r} ⊆ Prod.fst '' F := by
      rintro ⟨ξ, η⟩ ⟨hξ, hη, q, hqK, h1, h2⟩
      exact ⟨((ξ, η), q), ⟨⟨⟨⟨hξ, hη⟩, hqK⟩, h1⟩, h2⟩, rfl⟩
    have huv_mem : (u, v) ∈ Prod.fst '' F :=
      (hE_closed.closure_subset_iff.mpr hsub) (hdense ⟨hu, hv⟩)
    rcases huv_mem with ⟨⟨⟨_, _⟩, q⟩, ⟨⟨⟨_, hqK⟩, h1⟩, h2⟩, heq⟩
    cases heq
    exact ⟨q, hqK, h1, h2⟩
  refine ⟨fun u hu v hv r hr => hproj hB.M hB.M_compact r ((hB.dense_realized_angles hnoF).1 r hr) u hu v hv,
    fun u hu v hv r hr => hproj hB.S hB.S_compact r ((hB.dense_realized_angles hnoF).2 r hr) u hu v hv⟩

/-- Lemma 2.1(2a) (`lem:diam_pi` part 2, single-component containment): Because the supplied
boundary set `S` meets `C` at some `p₀` and every pair `(p₀, u) ∈ S × S` admits `q ∈ M` with
`∠_T(p₀, q) ≤ π/2 < π` and `∠_T(q, u) ≤ π/2 < π`, the entire set `S` lies inside `C`. -/
theorem lemma_2_1_sub_component {Y C H : Type*} [MetricSpace Y] [ProperSpace Y] [MetricSpace C]
    [Group H] [MulAction H Y] [MulAction H C] {o : Y}
    (hB : MetricGraphBoundaryInput (Y := Y) (C := C) (H := H) o)
    (hnoF : ¬ ContainsFreeSubgroup2 H) :
    hB.S ⊆ Set.range hB.embed := by
  obtain ⟨p₀, hp₀S, ⟨x₀, hx₀_eq⟩⟩ := hB.meets_C
  intro u huS
  have hhalf : Real.pi / 2 ∈ Set.Icc (Real.pi - hB.thetaM) hB.thetaM :=
    ⟨by linarith [hB.thetaM_ge], hB.thetaM_ge⟩
  obtain ⟨q, _, hp₀q, hqu⟩ := (lemma_2_1_realized hB hnoF).1 p₀ hp₀S u huS (Real.pi / 2) hhalf
  have hq_C : q ∈ Set.range hB.embed :=
    hB.component_closed x₀ q (by rw [hx₀_eq]; linarith [Real.pi_pos])
  rcases hq_C with ⟨xq, hxq_eq⟩
  exact hB.component_closed xq u (by rw [hxq_eq]; linarith [Real.pi_pos])

/-- Triangle inequality for `titsAngle` on `Set.range hB.embed`. -/
lemma titsAngle_triangle_on_component {Y C H : Type*} [MetricSpace Y] [ProperSpace Y]
    [MetricSpace C] [Group H] [MulAction H Y] [MulAction H C] {o : Y}
    (hB : MetricGraphBoundaryInput (Y := Y) (C := C) (H := H) o)
    {u v q : GeodesicRay o}
    (hu : u ∈ Set.range hB.embed) (hv : v ∈ Set.range hB.embed) (hq : q ∈ Set.range hB.embed) :
    titsAngle u v ≤ titsAngle u q + titsAngle q v := by
  have hle_pi : titsAngle u v ≤ Real.pi := by
    unfold titsAngle
    linarith [Real.arcsin_le_pi_div_two (⨆ t : Set.Ioi (0 : ℝ),
      dist (u ⟨t.1, t.2.le⟩) (v ⟨t.1, t.2.le⟩) / (2 * t.1))]
  by_cases h1 : Real.pi ≤ titsAngle u q
  · linarith [titsAngle_nonneg q v]
  by_cases h2 : Real.pi ≤ titsAngle q v
  · linarith [titsAngle_nonneg u q]
  push Not at h1 h2
  rcases hu with ⟨xu, rfl⟩
  rcases hv with ⟨xv, rfl⟩
  rcases hq with ⟨xq, rfl⟩
  calc titsAngle (hB.embed xu) (hB.embed xv)
      ≤ dist xu xv := hB.angle_le_tits xu xv
    _ ≤ dist xu xq + dist xq xv := dist_triangle xu xq xv
    _ = titsAngle (hB.embed xu) (hB.embed xq) + titsAngle (hB.embed xq) (hB.embed xv) := by
        rw [hB.tits_eq_angle_of_lt_pi xu xq h1, hB.tits_eq_angle_of_lt_pi xq xv h2]

/-- Existence of an antipodal pair in `S × S` derived from `dense_antipodal_in_S` and `S_nonempty`. -/
lemma exists_antipodal_in_S {Y C H : Type*} [MetricSpace Y] [ProperSpace Y] [MetricSpace C]
    [Group H] [MulAction H Y] [MulAction H C] {o : Y}
    (hB : MetricGraphBoundaryInput (Y := Y) (C := C) (H := H) o) :
    ∃ p q : GeodesicRay o, p ∈ hB.S ∧ q ∈ hB.S ∧ titsAngle p q = Real.pi := by
  obtain ⟨x₀, hx₀⟩ := hB.S_nonempty
  have hmem := hB.dense_antipodal_in_S (show (x₀, x₀) ∈ hB.S ×ˢ hB.S from ⟨hx₀, hx₀⟩)
  obtain ⟨⟨p, q⟩, _, ⟨hp, hq, hpq⟩⟩ :=
    mem_closure_iff.mp hmem Set.univ isOpen_univ (Set.mem_univ _)
  exact ⟨p, q, hp, hq, hpq⟩

/-- Lemma 2.1(2) (`lem:diam_pi` part 2): Suppose `H` contains no `F₂`. Then `S ⊆ Set.range embed`,
for every `u, v ∈ C` with `embed u, embed v ∈ S` we have `dist u v ≤ π`, and there exist
`p, q ∈ C` with `embed p, embed q ∈ S` and `dist p q = π` (so `diam_T(S) = π`). -/
theorem lemma_2_1 {Y C H : Type*} [MetricSpace Y] [ProperSpace Y] [MetricSpace C]
    [Group H] [MulAction H Y] [MulAction H C] {o : Y}
    (hB : MetricGraphBoundaryInput (Y := Y) (C := C) (H := H) o)
    (hnoF : ¬ ContainsFreeSubgroup2 H) :
    (∀ u v : C, hB.embed u ∈ hB.S → hB.embed v ∈ hB.S → dist u v ≤ Real.pi) ∧
    (∃ p q : C, hB.embed p ∈ hB.S ∧ hB.embed q ∈ hB.S ∧ dist p q = Real.pi) := by
  have hS_sub := lemma_2_1_sub_component hB hnoF
  have hle : ∀ u v : C, hB.embed u ∈ hB.S → hB.embed v ∈ hB.S → dist u v ≤ Real.pi := by
    intro u v hu hv
    have hhalf : Real.pi / 2 ∈ Set.Icc (Real.pi - hB.thetaM) hB.thetaM :=
      ⟨by linarith [hB.thetaM_ge], hB.thetaM_ge⟩
    obtain ⟨q, hqM, huq, hqv⟩ :=
      (lemma_2_1_realized hB hnoF).1 (hB.embed u) hu (hB.embed v) hv (Real.pi / 2) hhalf
    obtain ⟨xq, hxq_eq⟩ := hS_sub (hB.M_sub_S hqM)
    rw [← hxq_eq] at huq hqv
    have hlt1 : titsAngle (hB.embed u) (hB.embed xq) < Real.pi := by linarith [Real.pi_pos]
    have hlt2 : titsAngle (hB.embed xq) (hB.embed v) < Real.pi := by linarith [Real.pi_pos]
    calc dist u v
        ≤ dist u xq + dist xq v := dist_triangle u xq v
      _ = titsAngle (hB.embed u) (hB.embed xq) + titsAngle (hB.embed xq) (hB.embed v) := by
          rw [hB.tits_eq_angle_of_lt_pi u xq hlt1, hB.tits_eq_angle_of_lt_pi xq v hlt2]
      _ ≤ Real.pi / 2 + (Real.pi - Real.pi / 2) := add_le_add huq hqv
      _ = Real.pi := by ring
  refine ⟨hle, ?_⟩
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_antipodal_in_S hB
  obtain ⟨xp, hxp_eq⟩ := hS_sub hp
  obtain ⟨xq, hxq_eq⟩ := hS_sub hq
  rw [← hxp_eq] at hp hpq
  rw [← hxq_eq] at hq hpq
  refine ⟨xp, xq, hp, hq, le_antisymm (hle xp xq hp hq) ?_⟩
  linarith [hB.angle_le_tits xp xq]

/-- Derived from `[STA26, Lem. 3.4(2)]` (`dense_thetaM_in_S`) and lower semicontinuity
(`isClosed_titsAngle_le`): when `θ_M = π / 2`, every `p, q ∈ M` satisfy `∠_T(p, q) ≤ π / 2`. -/
theorem diam_M_le_half_pi_of_dense {Y C H : Type*} [MetricSpace Y] [ProperSpace Y] [MetricSpace C]
    [Group H] [MulAction H Y] [MulAction H C] {o : Y}
    (hB : MetricGraphBoundaryInput (Y := Y) (C := C) (H := H) o)
    (hhalf : hB.thetaM = Real.pi / 2) :
    ∀ p ∈ hB.M, ∀ q ∈ hB.M, titsAngle p q ≤ Real.pi / 2 := by
  intro p hp q hq
  have hcl : IsClosed {ξ : GeodesicRay o | titsAngle ξ q ≤ Real.pi / 2} :=
    (isClosed_titsAngle_le (Real.pi / 2)).preimage (continuous_id.prodMk continuous_const)
  have hsub : {ζ : GeodesicRay o | ζ ∈ hB.S ∧ titsAngle ζ q = hB.thetaM} ⊆
      {ξ : GeodesicRay o | titsAngle ξ q ≤ Real.pi / 2} := by
    rintro ζ ⟨_, hang⟩
    rw [Set.mem_ofPred_eq, hang, hhalf]
  exact (hcl.closure_subset_iff.mpr hsub) (hB.dense_thetaM_in_S q hq (hB.M_sub_S hp))

/-- `embed ⁻¹' M` is closed in `C`, derived from `M_compact` and `embed_cont`. -/
lemma isClosed_preimage_M {Y C H : Type*} [MetricSpace Y] [ProperSpace Y] [MetricSpace C]
    [Group H] [MulAction H Y] [MulAction H C] {o : Y}
    (hB : MetricGraphBoundaryInput (Y := Y) (C := C) (H := H) o) :
    IsClosed (hB.embed ⁻¹' hB.M) :=
  hB.M_compact.isClosed.preimage hB.embed_cont

/-! ### Lemma 2.2 (`lem:graph_tripod`): Tripods and Fixed Points in CAT(1) Metric Graphs -/

namespace CompleteCAT1MetricGraph

variable {C : Type*} [MetricSpace C]

/-- A sufficiently short initial arc is open with both ends removed.
There is at most one marked vertex in the candidate interval. If there is
one, cut the interval at that vertex. -/
private lemma open_initial_arc (G : CompleteCAT1MetricGraph C) {p : ℝ → C} {L : ℝ}
    (hL : 0 < L)
    (hp : ∀ s ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Icc (0 : ℝ) L, dist (p s) (p t) = |s - t|) :
    ∃ r ∈ Set.Ioc (0 : ℝ) L, IsOpen (p '' Set.Ioo (0 : ℝ) r) := by
  obtain ⟨d, hd, hd'⟩ := exists_between
    (lt_min hL (lt_min G.alphaMin_pos (half_pos Real.pi_pos)))
  obtain ⟨hdL, hda, hdπ⟩ := (lt_min_iff.mp hd').imp_right lt_min_iff.mp
  have cut : ∀ r ∈ Set.Ioc (0 : ℝ) d, (∀ t ∈ Set.Ioo (0 : ℝ) r, p t ∉ G.vertices) →
      IsOpen (p '' Set.Ioo (0 : ℝ) r) := by
    intro r hr
    have hsub : Set.Icc (0 : ℝ) r ⊆ Set.Icc (0 : ℝ) L :=
      Set.Icc_subset_Icc_right (hr.2.trans hdL.le)
    exact G.open_edge p r hr.1 (hr.2.trans_lt hdπ)
      (fun s hs t ht => hp s (hsub hs) t (hsub ht))
  by_cases h : ∀ t ∈ Set.Ioo (0 : ℝ) d, p t ∉ G.vertices
  · exact ⟨d, ⟨hd, hdL.le⟩, cut d ⟨hd, le_rfl⟩ h⟩
  push Not at h
  obtain ⟨r, hr, hv⟩ := h
  refine ⟨r, ⟨hr.1, (hr.2.trans hdL).le⟩, cut r ⟨hr.1, hr.2.le⟩ ?_⟩
  intro t ht hvt
  have hdist : dist (p r) (p t) = r - t := by
    rw [hp r ⟨hr.1.le, (hr.2.trans hdL).le⟩ t
      ⟨ht.1.le, (ht.2.trans (hr.2.trans hdL)).le⟩, abs_of_pos (sub_pos.mpr ht.2)]
  have hne : p r ≠ p t := dist_pos.mp (hdist.symm ▸ sub_pos.mpr ht.2)
  linarith [G.vertices_sep _ hv _ hvt hne, ht.1, hr.2]

/-- If the distance to `c` is maximal at the start of an arc, then some
positive initial subarc goes directly towards `c`. When `c` is outside the
open initial arc, a geodesic from an interior point to `c` must leave at
an endpoint. Going via the start violates maximality. -/
private lemma initial_descent (G : CompleteCAT1MetricGraph C) {p : ℝ → C} {L : ℝ} {c : C}
    (hL : 0 < L)
    (hp : ∀ s ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Icc (0 : ℝ) L, dist (p s) (p t) = |s - t|)
    (hπ : dist (p 0) c < Real.pi)
    (hmax : ∀ t ∈ Set.Icc (0 : ℝ) L, dist (p t) c ≤ dist (p 0) c) :
    ∃ r ∈ Set.Ioc (0 : ℝ) L, dist (p 0) c = r + dist (p r) c := by
  obtain ⟨d, hd, hopen⟩ := G.open_initial_arc hL hp
  have hsub : Set.Icc (0 : ℝ) d ⊆ Set.Icc (0 : ℝ) L := Set.Icc_subset_Icc_right hd.2
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) L := ⟨le_rfl, hL.le⟩
  have hstart : ∀ u ∈ Set.Icc (0 : ℝ) d, dist (p 0) (p u) = u := by
    intro u hu
    rw [hp 0 h0 u (hsub hu), zero_sub, abs_neg, abs_of_nonneg hu.1]
  by_cases hc : c ∈ p '' Set.Ioo (0 : ℝ) d
  · obtain ⟨r, hr, rfl⟩ := hc
    exact ⟨r, ⟨hr.1, hr.2.le.trans hd.2⟩, by
      rw [hstart r ⟨hr.1.le, hr.2.le⟩, dist_self, add_zero]⟩
  refine ⟨d, hd, le_antisymm ?_ ?_⟩
  · simpa only [hstart d ⟨hd.1.le, le_rfl⟩] using dist_triangle (p 0) (p d) c
  by_contra! hgap
  -- Choose t closer to the start than the excess of the route through p d.
  -- Even after saving t, this route would still violate maximality.
  obtain ⟨t, ht, ht'⟩ := exists_between
    (lt_min hd.1 (sub_pos.mpr hgap))
  have htd := (lt_min_iff.mp ht').1
  have hmt := hmax t (hsub ⟨ht.le, htd.le⟩)
  obtain ⟨γ, hγ⟩ := (G.unique_geod (p t) c (hmt.trans_lt hπ)).1
  have hconn := isPreconnected_Icc.image γ (continuousOn_isUnitGeodesic hγ)
  have hcont : ContinuousOn p (Set.Icc (0 : ℝ) d) := by
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    refine ⟨ε, hε, fun u hu hus => ?_⟩
    rw [hp u (hsub hu) s (hsub hs)]
    simpa only [Real.dist_eq] using hus
  have hclosed := (isCompact_Icc.image_of_continuousOn hcont).isClosed
  -- Cover the geodesic by the closed arc and the complement of the open arc.
  -- A point in both sets can only be p 0 or p d.
  obtain ⟨_, ⟨u, hu, rfl⟩, ⟨r, hr, he⟩, hout⟩ :=
    isPreconnected_closed_iff.mp hconn _ _ hclosed hopen.isClosed_compl
      (fun x _ => or_iff_not_imp_right.mpr fun h =>
        Set.image_mono Set.Ioo_subset_Icc_self (not_not.mp h))
      ⟨p t, ⟨0, ⟨le_rfl, dist_nonneg⟩, hγ.1⟩, t, ⟨ht.le, htd.le⟩, rfl⟩
      ⟨c, ⟨dist (p t) c, ⟨dist_nonneg, le_rfl⟩, hγ.2.1⟩, hc⟩
  have heq : dist (p t) c = dist (p t) (p r) + dist (p r) c := by
    rw [he, dist_isUnitGeodesic_left hγ hu, dist_isUnitGeodesic_right hγ hu]
    linarith
  rcases hr.1.eq_or_lt with h | h
  · rw [← h, dist_comm (p t) (p 0), hstart t ⟨ht.le, htd.le⟩] at heq
    linarith
  have hrd := hr.2.eq_or_lt.resolve_right fun hrd => hout ⟨r, ⟨h, hrd⟩, he⟩
  rw [hrd, hp t (hsub ⟨ht.le, htd.le⟩) d ⟨hd.1.le, hd.2⟩,
    abs_of_neg (sub_neg.mpr htd)] at heq
  linarith [(lt_min_iff.mp ht').2]

/-- Two points between `x` and `c` at positive distances from `x` cannot
lie on opposite sides of `x` on a geodesic. -/
private lemma no_peak (G : CompleteCAT1MetricGraph C) {x y z c : C}
    (hπ : dist x c < Real.pi)
    (hxy : 0 < dist x y) (hxz : 0 < dist x z)
    (hy : dist x c = dist x y + dist y c)
    (hz : dist x c = dist x z + dist z c)
    (hop : dist y z = dist x y + dist x z) : False := by
  obtain ⟨γ, hγ⟩ := (G.unique_geod x c hπ).1
  have hd := hγ.2.2 (dist x y) ⟨hxy.le, by linarith [dist_nonneg (x := y) (y := c)]⟩
    (dist x z) ⟨hxz.le, by linarith [dist_nonneg (x := z) (y := c)]⟩
  rw [unique_geod_passes_through G hγ hπ hy, unique_geod_passes_through G hγ hπ hz] at hd
  exact (abs_lt.mpr ⟨by linarith, by linarith⟩ : |dist x y - dist x z| <
    dist x y + dist x z).ne (hd.symm.trans hop)

/-- On every nontrivial subinterval of a side of a short triangle, one
endpoint starts towards the opposite vertex along the interval. -/
private lemma endpoint_descent (G : CompleteCAT1MetricGraph C) {a b c : C} {γ : ℝ → C}
    (hγ : IsUnitGeodesic a b γ) (hperim : dist a b + dist b c + dist c a < 2 * Real.pi)
    {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ dist a b) :
    (∃ u ∈ Set.Ioc l r, dist (γ l) c = u - l + dist (γ u) c) ∨
    (∃ u ∈ Set.Ico l r, dist (γ r) c = r - u + dist (γ u) c) := by
  have sub : Set.Icc l r ⊆ Set.Icc (0 : ℝ) (dist a b) := Set.Icc_subset_Icc hl hr
  have hcont : ContinuousOn (fun u => dist (γ u) c) (Set.Icc l r) :=
    fun t ht => (((continuousOn_isUnitGeodesic hγ).mono sub) t ht).tendsto.dist tendsto_const_nhds
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hlr.le) hcont
  have hbound : ∀ t ∈ Set.Icc l r, dist (γ t) c ≤ dist (γ m) c := fun _ ht => hmax ht
  have hπ : dist (γ m) c < Real.pi := by
    have ha := dist_triangle c a (γ m)
    rw [dist_comm c (γ m), dist_isUnitGeodesic_left hγ (sub hm)] at ha
    have hb := dist_triangle (γ m) b c
    rw [dist_isUnitGeodesic_right hγ (sub hm)] at hb
    linarith
  have left : l < m → ∃ u ∈ Set.Ico l m, dist (γ m) c = m - u + dist (γ u) c := by
    intro h
    have mem : ∀ t ∈ Set.Icc (0 : ℝ) (m - l), m - t ∈ Set.Icc l r := by
      rintro t ⟨ht, ht'⟩
      exact ⟨by linarith, by linarith [hm.2]⟩
    obtain ⟨t, ht, he⟩ := G.initial_descent (p := fun t => γ (m - t)) (c := c)
      (sub_pos.mpr h) (by
        intro s hs t ht
        rw [hγ.2.2 _ (sub (mem s hs)) _ (sub (mem t ht)), sub_sub_sub_cancel_left,
          abs_sub_comm]) (by simpa only [sub_zero] using hπ)
      (fun u hu => by simpa only [sub_zero] using hbound _ (mem u hu))
    refine ⟨m - t, ⟨(mem t ⟨ht.1.le, ht.2⟩).1, sub_lt_self _ ht.1⟩, ?_⟩
    simpa only [sub_zero, sub_sub_cancel] using he
  have right : m < r → ∃ u ∈ Set.Ioc m r, dist (γ m) c = u - m + dist (γ u) c := by
    intro h
    have mem : ∀ t ∈ Set.Icc (0 : ℝ) (r - m), m + t ∈ Set.Icc l r := by
      rintro t ⟨ht, ht'⟩
      exact ⟨by linarith [hm.1], by linarith⟩
    obtain ⟨t, ht, he⟩ := G.initial_descent (p := fun t => γ (m + t)) (c := c)
      (sub_pos.mpr h) (by
        intro s hs t ht
        rw [hγ.2.2 _ (sub (mem s hs)) _ (sub (mem t ht)), add_sub_add_left_eq_sub])
      (by simpa only [add_zero] using hπ)
      (fun u hu => by simpa only [add_zero] using hbound _ (mem u hu))
    refine ⟨m + t, ⟨lt_add_of_pos_right _ ht.1, (mem t ⟨ht.1.le, ht.2⟩).2⟩, ?_⟩
    simpa only [add_zero, add_sub_cancel_left] using he
  rcases hm.1.eq_or_lt with h | hlm
  · subst m
    exact Or.inl (right hlr)
  rcases hm.2.eq_or_lt with h | hmr
  · subst m
    exact Or.inr (left hlr)
  obtain ⟨u, hu, hu'⟩ := left hlm
  obtain ⟨v, hv, hv'⟩ := right hmr
  have huI := sub (show u ∈ Set.Icc l r from ⟨hu.1, hu.2.le.trans hm.2⟩)
  have hvI := sub (show v ∈ Set.Icc l r from ⟨hm.1.trans hv.1.le, hv.2⟩)
  have hmu := hγ.2.2 m (sub hm) u huI
  have hmv := hγ.2.2 m (sub hm) v hvI
  have huv := hγ.2.2 u huI v hvI
  rw [abs_of_pos (sub_pos.mpr hu.2)] at hmu
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hv.1)] at hmv
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hu.2.trans hv.1))] at huv
  exact (G.no_peak (y := γ u) (z := γ v) hπ
    (by linarith [hu.2]) (by linarith [hv.1]) (by rw [hmu, hu']) (by rw [hmv, hv'])
    (by linarith)).elim

/-- The no-short-cycle property follows from `unique_geod`, `vertices_sep`,
`alphaMin_pos` and `open_edge`. Only the overlaps at `a` and `b` are needed.
If they leave a gap on `[a,b]`, endpoint descent extends one of the overlaps
into the gap, contrary to its maximality. -/
theorem no_short_cycle (G : CompleteCAT1MetricGraph C) :
    ∀ (a b c : C) (γ_ab γ_bc γ_ca : ℝ → C),
    IsUnitGeodesic a b γ_ab → IsUnitGeodesic b c γ_bc → IsUnitGeodesic c a γ_ca →
    dist a b + dist b c + dist c a < 2 * Real.pi →
    ∀ s₁ ∈ Set.Icc (0 : ℝ) (dist a b), ∀ s₂ ∈ Set.Icc (0 : ℝ) (dist b c),
    ∀ s₃ ∈ Set.Icc (0 : ℝ) (dist c a),
      s₁ ≤ dist c a → s₂ ≤ dist a b → s₃ ≤ dist b c →
      γ_ab s₁ = γ_ca (dist c a - s₁) →
      γ_bc s₂ = γ_ab (dist a b - s₂) →
      γ_ca s₃ = γ_bc (dist b c - s₃) →
      (∀ t ∈ Set.Ioc s₁ (dist a b), γ_ab t ∉ γ_ca '' Set.Icc (0 : ℝ) (dist c a)) →
      (∀ t ∈ Set.Ioc s₂ (dist b c), γ_bc t ∉ γ_ab '' Set.Icc (0 : ℝ) (dist a b)) →
      (∀ t ∈ Set.Ioc s₃ (dist c a), γ_ca t ∉ γ_bc '' Set.Icc (0 : ℝ) (dist b c)) →
      γ_ab s₁ = γ_bc s₂ := by
  intro a b c α β γ hα hβ hγ hperim s hs t ht _ _ hsca htab _ he₁ he₂ _ hdisj₁ hdisj₂ _
  have hr : dist a b - t ∈ Set.Icc (0 : ℝ) (dist a b) :=
    ⟨sub_nonneg.mpr htab, sub_le_self _ ht.1⟩
  have hsc : dist (α s) c = dist c a - s := by
    rw [he₁, dist_comm]
    exact dist_isUnitGeodesic_left hγ ⟨sub_nonneg.mpr hsca, sub_le_self _ hs.1⟩
  have hrc : dist (α (dist a b - t)) c = dist b c - t := by
    rw [← he₂]
    exact dist_isUnitGeodesic_right hβ ht
  -- The triangle inequalities place the two overlap endpoints in order.
  have hle : s ≤ dist a b - t := by
    have hb := dist_triangle b (α s) c
    rw [dist_comm b (α s), dist_isUnitGeodesic_right hα hs, hsc] at hb
    have ha := dist_triangle c (α (dist a b - t)) a
    rw [dist_comm c (α _), hrc, dist_comm (α _) a, dist_isUnitGeodesic_left hα hr] at ha
    linarith
  rcases hle.eq_or_lt with h | h
  · rw [h, he₂]
  rcases G.endpoint_descent hα hperim hs.1 h hr.2 with ⟨u, hu, hd⟩ | ⟨u, hu, hd⟩
  · have huI : u ∈ Set.Icc (0 : ℝ) (dist a b) :=
      ⟨hs.1.trans hu.1.le, hu.2.trans hr.2⟩
    have hca : dist c a < Real.pi := by
      have htri := dist_triangle c b a
      rw [dist_comm c b, dist_comm b a] at htri
      linarith
    have hadd : dist c a = dist c (α u) + dist (α u) a := by
      rw [dist_comm c (α u), dist_comm (α u) a, dist_isUnitGeodesic_left hα huI]
      linarith
    exact (hdisj₁ u ⟨hu.1, huI.2⟩ ⟨dist c (α u),
      ⟨dist_nonneg, by linarith [dist_nonneg (x := α u) (y := a)]⟩,
      unique_geod_passes_through G hγ hca hadd⟩).elim
  · have huI : u ∈ Set.Icc (0 : ℝ) (dist a b) :=
      ⟨hs.1.trans hu.1, hu.2.le.trans hr.2⟩
    have hbc : dist b c < Real.pi := by
      have htri := dist_triangle b a c
      rw [dist_comm b a, dist_comm a c] at htri
      linarith
    have hbu : dist b (α u) = dist a b - u := by
      rw [dist_comm, dist_isUnitGeodesic_right hα huI]
    have hadd : dist b c = dist b (α u) + dist (α u) c := by linarith
    exact (hdisj₂ (dist b (α u))
      ⟨by linarith [hu.2], by linarith [dist_nonneg (x := α u) (y := c)]⟩
      ⟨u, huI, (unique_geod_passes_through G hβ hbc hadd).symm⟩).elim

end CompleteCAT1MetricGraph

/-- Lemma 2.2(1) (`lem:graph_tripod` part 1): Every geodesic triangle `(a, b, c)` of perimeter
`< 2π` in a complete CAT(1) metric graph `C` is a tripod. -/
theorem lemma_2_2_tripod {C : Type*} [MetricSpace C] (hG : CompleteCAT1MetricGraph C)
    (a b c : C) (hperim : dist a b + dist b c + dist c a < 2 * Real.pi) :
    ∃ m : C,
      dist a b = dist a m + dist m b ∧
      dist b c = dist b m + dist m c ∧
      dist c a = dist c m + dist m a := by
  have hab_lt : dist a b < Real.pi := by
    have t := dist_triangle a c b; rw [dist_comm a c, dist_comm c b] at t; linarith
  have hbc_lt : dist b c < Real.pi := by
    have t := dist_triangle b a c; rw [dist_comm b a, dist_comm a c] at t; linarith
  have hca_lt : dist c a < Real.pi := by
    have t := dist_triangle c b a; rw [dist_comm c b, dist_comm b a] at t; linarith
  obtain ⟨γ_ab, hγ_ab⟩ := (hG.unique_geod a b hab_lt).1
  obtain ⟨γ_bc, hγ_bc⟩ := (hG.unique_geod b c hbc_lt).1
  obtain ⟨γ_ca, hγ_ca⟩ := (hG.unique_geod c a hca_lt).1
  have hmax : ∀ (x y z : C) (α β : ℝ → C),
      IsUnitGeodesic x y α → IsUnitGeodesic z x β →
      ∃ s ∈ Set.Icc (0 : ℝ) (dist x y),
        s ≤ dist z x ∧
        α s = β (dist z x - s) ∧
        ∀ t ∈ Set.Ioc s (dist x y), α t ∉ β '' Set.Icc (0 : ℝ) (dist z x) := by
    intro x y z α β hα hβ
    let K : Set ℝ := Set.Icc (0 : ℝ) (dist x y) ∩ α ⁻¹' (β '' Set.Icc (0 : ℝ) (dist z x))
    have h0K : (0 : ℝ) ∈ K := by
      refine ⟨⟨le_rfl, dist_nonneg⟩, ⟨dist z x, ⟨dist_nonneg, le_rfl⟩, ?_⟩⟩
      rw [hβ.2.1, hα.1]
    have hK_ne : K.Nonempty := ⟨0, h0K⟩
    have hK_bdd : BddAbove K := ⟨dist x y, fun t ht => ht.1.2⟩
    have hβ_comp : IsCompact (β '' Set.Icc (0 : ℝ) (dist z x)) :=
      isCompact_Icc.image_of_continuousOn (continuousOn_isUnitGeodesic hβ)
    have hK_closed : IsClosed K := by
      rw [← isSeqClosed_iff_isClosed]
      intro u t hu hlim
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) (dist x y) :=
        isClosed_Icc.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n => (hu n).1)
      have hα_lim : Filter.Tendsto (fun n => α (u n)) Filter.atTop (nhds (α t)) :=
        ((continuousOn_isUnitGeodesic hα) t ht_Icc).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
            (Filter.Eventually.of_forall fun n => (hu n).1))
      exact ⟨ht_Icc, hβ_comp.isClosed.mem_of_tendsto hα_lim
        (Filter.Eventually.of_forall fun n => (hu n).2)⟩
    have hs_mem : sSup K ∈ K := hK_closed.csSup_mem hK_ne hK_bdd
    rcases hs_mem.2 with ⟨u, hu, hu_eq⟩
    have hdist_x : dist x (α (sSup K)) = sSup K := dist_isUnitGeodesic_left hα hs_mem.1
    have hdist_u : dist x (β u) = dist z x - u := by
      rw [dist_comm]; exact dist_isUnitGeodesic_right hβ hu
    have hu_val : u = dist z x - sSup K := by rw [hu_eq] at hdist_u; linarith
    have hs_le : sSup K ≤ dist z x := by linarith [hu.1]
    refine ⟨sSup K, hs_mem.1, hs_le, ?_, fun t ht htin => ?_⟩
    · rw [← hu_val, hu_eq]
    · have hmemK : t ∈ K := ⟨⟨le_trans hs_mem.1.1 ht.1.le, ht.2⟩, htin⟩
      linarith [le_csSup hK_bdd hmemK, ht.1]
  obtain ⟨s₁, hs₁, hs₁_le, heq₁, hdisj₁⟩ := hmax a b c γ_ab γ_ca hγ_ab hγ_ca
  obtain ⟨s₂, hs₂, hs₂_le, heq₂, hdisj₂⟩ := hmax b c a γ_bc γ_ab hγ_bc hγ_ab
  obtain ⟨s₃, hs₃, hs₃_le, heq₃, hdisj₃⟩ := hmax c a b γ_ca γ_bc hγ_ca hγ_bc
  have hmeet : γ_ab s₁ = γ_bc s₂ :=
    hG.no_short_cycle a b c γ_ab γ_bc γ_ca hγ_ab hγ_bc hγ_ca hperim
      s₁ hs₁ s₂ hs₂ s₃ hs₃ hs₁_le hs₂_le hs₃_le heq₁ heq₂ heq₃ hdisj₁ hdisj₂ hdisj₃
  refine ⟨γ_ab s₁, ?_, ?_, ?_⟩
  · have hd1 := dist_isUnitGeodesic_left hγ_ab hs₁
    have hd2 := dist_isUnitGeodesic_right hγ_ab hs₁
    linarith
  · rw [hmeet]
    have hd1 := dist_isUnitGeodesic_left hγ_bc hs₂
    have hd2 := dist_isUnitGeodesic_right hγ_bc hs₂
    linarith
  · rw [heq₁]
    have hu : dist c a - s₁ ∈ Set.Icc (0 : ℝ) (dist c a) := ⟨by linarith, by linarith [hs₁.1]⟩
    have hd1 := dist_isUnitGeodesic_left hγ_ca hu
    have hd2 := dist_isUnitGeodesic_right hγ_ca hu
    linarith

/-- Tripod midpoint distance identity: in a tripod `(x, y, z)` of perimeter `< 2π`, the midpoint
`e` of `[y, z]` satisfies `d(x, e) = max(d(x, y), d(x, z)) - d(y, z) / 2`. -/
lemma tripod_midpoint_dist {C : Type*} [MetricSpace C] (hG : CompleteCAT1MetricGraph C)
    (x y z e : C) (hperim : dist x y + dist y z + dist z x < 2 * Real.pi)
    (hey : dist y e = dist y z / 2) (hez : dist e z = dist y z / 2) :
    dist x e = max (dist x y) (dist x z) - dist y z / 2 := by
  have hyz_lt : dist y z < Real.pi := by
    have t := dist_triangle y x z; rw [dist_comm y x, dist_comm x z] at t; linarith
  obtain ⟨m, hxy, hyz, hzx⟩ := lemma_2_2_tripod hG x y z hperim
  obtain ⟨γ, hγ⟩ := (hG.unique_geod y z hyz_lt).1
  have hγ_e : γ (dist y z / 2) = e := by
    have := unique_geod_passes_through hG hγ hyz_lt (by linarith : dist y z = dist y e + dist e z)
    rwa [hey] at this
  have hγ_m : γ (dist y m) = m := unique_geod_passes_through hG hγ hyz_lt hyz
  have hd_me : dist m e = |dist y m - dist y z / 2| := by
    calc dist m e = dist (γ (dist y m)) (γ (dist y z / 2)) := by rw [hγ_m, hγ_e]
      _ = |dist y m - dist y z / 2| :=
          hγ.2.2 (dist y m) ⟨dist_nonneg, by linarith [dist_nonneg (x := m) (y := z)]⟩
            (dist y z / 2) ⟨by linarith [dist_nonneg (x := y) (y := z)],
                            by linarith [dist_nonneg (x := y) (y := z)]⟩
  have hup : dist x e ≤ dist x m + dist m e := dist_triangle x m e
  have hxy' : dist x y = dist x m + dist y m := by rw [dist_comm y m]; exact hxy
  have hxz' : dist x z = dist x m + dist m z := by rw [dist_comm x z, dist_comm m z, dist_comm x m]; linarith
  have hmax_eq : max (dist x y) (dist x z) - dist y z / 2 = dist x m + |dist y m - dist y z / 2| := by
    rcases le_total (dist y m) (dist y z / 2) with hle | hge
    · have hmax1 : max (dist x y) (dist x z) = dist x z := max_eq_right (by linarith)
      rw [hmax1, abs_of_nonpos (by linarith)]; linarith
    · have hmax1 : max (dist x y) (dist x z) = dist x y := max_eq_left (by linarith)
      rw [hmax1, abs_of_nonneg (by linarith)]; linarith
  have hlo : max (dist x y) (dist x z) - dist y z / 2 ≤ dist x e := by
    have t1 : dist x y ≤ dist x e + dist e y := dist_triangle x e y
    have t2 : dist x z ≤ dist x e + dist e z := dist_triangle x e z
    rw [dist_comm e y] at t1
    rcases le_total (dist x y) (dist x z) with hle | hge
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hge]; linarith
  linarith

/-- Lemma 2.2(2) (`lem:graph_tripod` part 2): If a nonempty `H`-invariant subset `M ⊆ C` of a
complete CAT(1) metric graph `C` has Tits diameter `≤ π/2`, and `H` preserves all distances `< π`,
then `H` fixes a point in `C`. -/
theorem lemma_2_2_fixed {C H : Type*} [MetricSpace C] [Group H] [MulAction H C]
    (hG : CompleteCAT1MetricGraph C)
    (hiso : ∀ (h : H) (x y : C), dist x y < Real.pi → dist (h • x) (h • y) = dist x y)
    (M : Set C) (hM_ne : M.Nonempty) (hM_inv : ∀ (h : H) (x : C), x ∈ M → h • x ∈ M)
    (hM_diam : ∀ x ∈ M, ∀ y ∈ M, dist x y ≤ Real.pi / 2) :
    ∃ e : C, ∀ h : H, h • e = e := by
  have hiso_cont : ∀ h : H, Continuous (fun x : C => h • x) := fun h => by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨min ε (Real.pi / 2), lt_min hε (by linarith [Real.pi_pos]), fun y hy => ?_⟩
    have hlt : dist y x < Real.pi := lt_trans (lt_of_lt_of_le hy (min_le_right _ _)) (by linarith [Real.pi_pos])
    rw [hiso h y x hlt]
    exact lt_of_lt_of_le hy (min_le_left _ _)
  have : CompleteSpace C := hG.complete
  let dists : Set ℝ := {r : ℝ | ∃ x ∈ M, ∃ y ∈ M, r = dist x y}
  have hd_ne : dists.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hM_ne
    exact ⟨0, x₀, hx₀, x₀, hx₀, (dist_self x₀).symm⟩
  have hd_bdd : BddAbove dists := ⟨Real.pi / 2, fun r ⟨x, hx, y, hy, hr⟩ => by rw [hr]; exact hM_diam x hx y hy⟩
  let D : ℝ := sSup dists
  have hD_le : D ≤ Real.pi / 2 := csSup_le hd_ne fun r ⟨x, hx, y, hy, hr⟩ => by rw [hr]; exact hM_diam x hx y hy
  have hD_ge : ∀ x ∈ M, ∀ y ∈ M, dist x y ≤ D := fun x hx y hy =>
    le_csSup hd_bdd ⟨x, hx, y, hy, rfl⟩
  have hD_nn : 0 ≤ D := by
    obtain ⟨x₀, hx₀⟩ := hM_ne
    have := hD_ge x₀ hx₀ x₀ hx₀
    simpa using this
  by_cases hD0 : D = 0
  · obtain ⟨x₀, hx₀⟩ := hM_ne
    refine ⟨x₀, fun h => ?_⟩
    have hle := hD_ge (h • x₀) (hM_inv h x₀ hx₀) x₀ hx₀
    rw [hD0] at hle
    exact dist_eq_zero.mp (le_antisymm hle dist_nonneg)
  · have hex_pair : ∀ k : ℕ, ∃ p : C × C, p.1 ∈ M ∧ p.2 ∈ M ∧ D - 1 / ((k : ℝ) + 1) < dist p.1 p.2 := by
      intro k
      have hlt : D - 1 / ((k : ℝ) + 1) < D := by
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      obtain ⟨r, ⟨x, hx, y, hy, hr⟩, hgt⟩ := exists_lt_of_lt_csSup hd_ne hlt
      exact ⟨(x, y), hx, hy, by linarith⟩
    choose mk hmk1 hmk2 hmkD using hex_pair
    have hex_mid : ∀ k : ℕ, ∃ e : C,
        dist (mk k).1 e = dist (mk k).1 (mk k).2 / 2 ∧
        dist e (mk k).2 = dist (mk k).1 (mk k).2 / 2 := by
      intro k
      have hlt : dist (mk k).1 (mk k).2 < Real.pi := by
        have := hD_ge _ (hmk1 k) _ (hmk2 k)
        linarith [Real.pi_pos]
      obtain ⟨γ, hγ⟩ := (hG.unique_geod (mk k).1 (mk k).2 hlt).1
      refine ⟨γ (dist (mk k).1 (mk k).2 / 2), ?_, ?_⟩
      · exact dist_isUnitGeodesic_left hγ ⟨by linarith [dist_nonneg (x := (mk k).1) (y := (mk k).2)],
          by linarith [dist_nonneg (x := (mk k).1) (y := (mk k).2)]⟩
      · have := dist_isUnitGeodesic_right hγ (t := dist (mk k).1 (mk k).2 / 2)
          ⟨by linarith [dist_nonneg (x := (mk k).1) (y := (mk k).2)],
           by linarith [dist_nonneg (x := (mk k).1) (y := (mk k).2)]⟩
        linarith
    choose ek hek1 hek2 using hex_mid
    have hdist_x_ek : ∀ (x : C), x ∈ M → ∀ k : ℕ,
        dist x (ek k) ≤ D - dist (mk k).1 (mk k).2 / 2 := by
      intro x hx k
      have h1 := hD_ge x hx (mk k).1 (hmk1 k)
      have h2 := hD_ge (mk k).1 (hmk1 k) (mk k).2 (hmk2 k)
      have h3 := hD_ge (mk k).2 (hmk2 k) x hx
      have hperim : dist x (mk k).1 + dist (mk k).1 (mk k).2 + dist (mk k).2 x < 2 * Real.pi := by
        linarith [Real.pi_pos, hD_le]
      have hmid := tripod_midpoint_dist hG x (mk k).1 (mk k).2 (ek k) hperim (hek1 k) (hek2 k)
      rw [hmid]
      have hmax_le : max (dist x (mk k).1) (dist x (mk k).2) ≤ D :=
        max_le h1 (by rw [dist_comm]; exact h3)
      linarith
    have hdist_ek_el : ∀ (h : H) (k l : ℕ),
        dist (h • ek k) (ek l) ≤ D - (dist (mk k).1 (mk k).2 + dist (mk l).1 (mk l).2) / 2 := by
      intro h k l
      have ha : dist (h • ek k) (mk l).1 ≤ D - dist (mk k).1 (mk k).2 / 2 := by
        have hlt : dist (ek k) (h⁻¹ • (mk l).1) < Real.pi := by
          have := hdist_x_ek (h⁻¹ • (mk l).1) (hM_inv h⁻¹ _ (hmk1 l)) k
          rw [dist_comm] at this
          linarith [Real.pi_pos, hD_le, dist_nonneg (x := (mk k).1) (y := (mk k).2)]
        have h1 : dist (h • ek k) (mk l).1 = dist (ek k) (h⁻¹ • (mk l).1) := by
          have := hiso h (ek k) (h⁻¹ • (mk l).1) hlt
          rwa [smul_inv_smul] at this
        rw [h1, dist_comm]
        exact hdist_x_ek (h⁻¹ • (mk l).1) (hM_inv h⁻¹ _ (hmk1 l)) k
      have hb : dist (h • ek k) (mk l).2 ≤ D - dist (mk k).1 (mk k).2 / 2 := by
        have hlt : dist (ek k) (h⁻¹ • (mk l).2) < Real.pi := by
          have := hdist_x_ek (h⁻¹ • (mk l).2) (hM_inv h⁻¹ _ (hmk2 l)) k
          rw [dist_comm] at this
          linarith [Real.pi_pos, hD_le, dist_nonneg (x := (mk k).1) (y := (mk k).2)]
        have h1 : dist (h • ek k) (mk l).2 = dist (ek k) (h⁻¹ • (mk l).2) := by
          have := hiso h (ek k) (h⁻¹ • (mk l).2) hlt
          rwa [smul_inv_smul] at this
        rw [h1, dist_comm]
        exact hdist_x_ek (h⁻¹ • (mk l).2) (hM_inv h⁻¹ _ (hmk2 l)) k
      have hc := hD_ge (mk l).1 (hmk1 l) (mk l).2 (hmk2 l)
      have hperim : dist (h • ek k) (mk l).1 + dist (mk l).1 (mk l).2 + dist (mk l).2 (h • ek k) <
          2 * Real.pi := by
        rw [dist_comm (mk l).2 (h • ek k)]
        linarith [Real.pi_pos, dist_nonneg (x := (mk k).1) (y := (mk k).2)]
      have hmid := tripod_midpoint_dist hG (h • ek k) (mk l).1 (mk l).2 (ek l) hperim (hek1 l) (hek2 l)
      rw [hmid]
      have hmax_le : max (dist (h • ek k) (mk l).1) (dist (h • ek k) (mk l).2) ≤
          D - dist (mk k).1 (mk k).2 / 2 := max_le ha hb
      linarith
    have hcauchy : CauchySeq ek := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk l hl => ?_⟩
      have h1 := hdist_ek_el 1 k l
      rw [one_smul] at h1
      have hk' := hmkD k
      have hl' := hmkD l
      have hkinv : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      have hlinv : 1 / ((l : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hl 1)
      linarith
    obtain ⟨e, he⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨e, fun h => ?_⟩
    have hhe : Filter.Tendsto (fun k => h • ek k) Filter.atTop (nhds (h • e)) :=
      (hiso_cont h).continuousAt.tendsto.comp he
    have hdist_lim : Filter.Tendsto (fun k => dist (h • ek k) (ek k)) Filter.atTop (nhds (dist (h • e) e)) :=
      hhe.dist he
    have hdist_zero : Filter.Tendsto (fun k => dist (h • ek k) (ek k)) Filter.atTop (nhds 0) := by
      refine squeeze_zero (g := fun k : ℕ => 1 / ((k : ℝ) + 1)) (fun _ => dist_nonneg) (fun k => ?_) ?_
      · have h1 := hdist_ek_el h k k
        have h2 := hmkD k
        exact le_trans h1 (by linarith)
      · exact tendsto_one_div_add_atTop_nhds_zero_nat
    exact dist_eq_zero.mp (tendsto_nhds_unique hdist_lim hdist_zero)

/-! ### Proposition 2.3 (`prop:graph_arcs`) and Theorem 2.4 (`thm:metric_graph`) -/

/-- Step 1–2 of Proposition 2.3 (`prop:graph_arcs`): every compact-ball geodesic-line locus
`A_k ⊆ S ×ˢ S` has empty interior relative to `S ×ˢ S`. -/
theorem compact_ball_line_loci_empty_interior {Y C H : Type*} [MetricSpace Y] [ProperSpace Y]
    [MetricSpace C] [Group H] [MulAction H Y] [MulAction H C] {o : Y}
    (hB : MetricGraphBoundaryInput (Y := Y) (C := C) (H := H) o)
    (hnoF : ¬ ContainsFreeSubgroup2 H) (k : ℕ) :
    interior ({pair : hB.S ×ˢ hB.S |
      ∃ σ : ℝ → Y, IsGeodesicLine σ ∧ dist o (σ 0) ≤ k ∧
        (∃ B : ℝ, ∀ t : NNReal, dist (pair.1.1 t) (σ t) ≤ B) ∧
        (∃ B : ℝ, ∀ t : NNReal, dist (pair.1.2 t) (σ (-t)) ≤ B)}) = ∅ := by
  have hS_sub := lemma_2_1_sub_component hB hnoF
  ext pair
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hmem
  rw [mem_interior_iff_mem_nhds, nhds_induced] at hmem
  rcases Filter.mem_comap.mp hmem with ⟨U, hU_nhds, hU_sub⟩
  rcases mem_nhds_prod_iff.mp hU_nhds with ⟨W₁, hW₁_nhds, W₂, hW₂_nhds, hW_sub⟩
  rcases mem_nhds_iff.mp hW₁_nhds with ⟨V, hV_sub, hV_open, hu_V⟩
  have huS : pair.1.1 ∈ hB.S := pair.2.1
  have hvS : pair.1.2 ∈ hB.S := pair.2.2
  obtain ⟨xu, hxu_eq⟩ := hS_sub huS
  let F : ℕ → Set (GeodesicRay o) := fun n =>
    hB.S ∩ {ξ : GeodesicRay o | titsAngle pair.1.1 ξ ≤ Real.pi / ((n : ℝ) + 2)} ∩ Vᶜ
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n =>
    ((hB.S_compact.isClosed.inter
      ((isClosed_titsAngle_le (Real.pi / ((n : ℝ) + 2))).preimage
        (continuous_const.prodMk continuous_id))).inter hV_open.isClosed_compl)
  have hF_inter_empty : (⋂ n : ℕ, F n) = ∅ := by
    ext ξ
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hall
    have hξS : ξ ∈ hB.S := (hall 0).1.1
    obtain ⟨xq, hxq_eq⟩ := hS_sub hξS
    have hle0 : titsAngle pair.1.1 ξ ≤ 0 := by
      by_contra hpos; push Not at hpos
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < titsAngle pair.1.1 ξ / Real.pi by
        exact div_pos hpos Real.pi_pos)
      have h1 := (hall N).1.2
      rw [Set.mem_ofPred_eq] at h1
      have h2 : Real.pi / ((N : ℝ) + 2) < titsAngle pair.1.1 ξ := by
        have hlt1 : 1 / ((N : ℝ) + 2) < 1 / ((N : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        have hlt2 : 1 / ((N : ℝ) + 2) < titsAngle pair.1.1 ξ / Real.pi := lt_trans hlt1 hN
        have := (lt_div_iff₀ Real.pi_pos).mp hlt2
        linarith [show 1 / ((N : ℝ) + 2) * Real.pi = Real.pi / ((N : ℝ) + 2) by ring]
      linarith
    have hlt_pi : titsAngle (hB.embed xu) (hB.embed xq) < Real.pi := by
      rw [hxu_eq, hxq_eq]; exact lt_of_le_of_lt hle0 Real.pi_pos
    have hduq : dist xu xq = 0 :=
      le_antisymm (by rw [hB.tits_eq_angle_of_lt_pi xu xq hlt_pi, hxu_eq, hxq_eq]; exact hle0) dist_nonneg
    have hqu : xq = xu := (dist_eq_zero.mp hduq).symm
    have hξ_in_V : ξ ∈ V := by rw [← hxq_eq, hqu, hxu_eq]; exact hu_V
    exact (hall 0).2 hξ_in_V
  have hF_empty_ex : ∃ N : ℕ, F N = ∅ := by
    have hsub_disj : Disjoint hB.S (⋂ n : ℕ, F n) := by
      rw [hF_inter_empty]; exact disjoint_bot_right
    obtain ⟨T, hT⟩ := hB.S_compact.elim_finite_subfamily_closed F hF_closed hsub_disj
    let N : ℕ := T.sup id
    refine ⟨N, ?_⟩
    ext ξ; simp only [Set.mem_empty_iff_false, iff_false]
    intro hξN
    have hξ_in_T : ξ ∈ ⋂ n ∈ T, F n := by
      refine Set.mem_iInter₂.mpr fun n hn => ?_
      refine ⟨⟨hξN.1.1, ?_⟩, hξN.2⟩
      have hle : n ≤ N := Finset.le_sup (f := id) hn
      have hdiv : Real.pi / ((N : ℝ) + 2) ≤ Real.pi / ((n : ℝ) + 2) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 2)
      exact le_trans hξN.1.2 hdiv
    exact Set.disjoint_left.mp hT hξN.1.1 hξ_in_T
  obtain ⟨N, hFN⟩ := hF_empty_ex
  let r : ℝ := Real.pi / ((N : ℝ) + 2)
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_le : r ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) N])
  obtain ⟨q, hqS, huq, hqv⟩ := (lemma_2_1_realized hB hnoF).2 pair.1.1 huS pair.1.2 hvS r ⟨hr_pos.le, hr_le⟩
  have hq_in_V : q ∈ V := by
    by_contra hnotV
    have hmemFN : q ∈ F N := ⟨⟨hqS, huq⟩, hnotV⟩
    rw [hFN] at hmemFN
    exact hmemFN
  let qpair : hB.S ×ˢ hB.S := ⟨(q, pair.1.2), ⟨hqS, hvS⟩⟩
  have hqv_mem_U : qpair.1 ∈ U := hW_sub ⟨hV_sub hq_in_V, mem_of_mem_nhds hW₂_nhds⟩
  obtain ⟨σ, hσ, _, h1, h2⟩ := hU_sub hqv_mem_U
  have hpi := titsAngle_eq_pi_of_geodesicLine hσ h1 h2
  dsimp only [qpair] at hpi
  linarith

/-- Proposition 2.3 (`prop:graph_arcs`): For every antipodal pair `(p, ζ) ∈ C × C` with
`embed p, embed ζ ∈ S` (assuming `¬ ContainsFreeSubgroup2 H`), there exists a length-`π`
Tits geodesic `γ : [0, π] → C` from `p` to `ζ` with `embed (γ t) ∈ S` for all `t ∈ [0, π]`
and `embed (γ t) ∈ M` for all `t ∈ [π - θ_M, θ_M]`. All 5 steps (including Busemann sublevel
midpoint extraction in arbitrary flat rank) are proved directly in Lean. -/
theorem proposition_2_3 {Y C H : Type*} [MetricSpace Y] [ProperSpace Y] [MetricSpace C]
    [Group H] [MulAction H Y] [MulAction H C] {o : Y}
    (hY : IsCAT0 Y)
    (hG : CompleteCAT1MetricGraph C)
    (hB : MetricGraphBoundaryInput (Y := Y) (C := C) (H := H) o)
    (hnoF : ¬ ContainsFreeSubgroup2 H)
    (p ζ : C) (hp : hB.embed p ∈ hB.S) (hζ : hB.embed ζ ∈ hB.S)
    (hant : titsAngle (hB.embed p) (hB.embed ζ) = Real.pi) :
    ∃ γ : ℝ → C,
      IsUnitGeodesic p ζ γ ∧
      dist p ζ = Real.pi ∧
      (∀ t ∈ Set.Icc (0 : ℝ) Real.pi, hB.embed (γ t) ∈ hB.S) ∧
      (∀ t ∈ Set.Icc (Real.pi - hB.thetaM) hB.thetaM, hB.embed (γ t) ∈ hB.M) := by
  have hS_sub := lemma_2_1_sub_component hB hnoF
  have hd_le_pi : dist p ζ ≤ Real.pi := (lemma_2_1 hB hnoF).1 p ζ hp hζ
  have hd_eq_pi : dist p ζ = Real.pi := le_antisymm hd_le_pi (by linarith [hB.angle_le_tits p ζ])
  have hreal := lemma_2_1_realized hB hnoF
  obtain ⟨w_ray, hwp_le, hwζ_le, hqS, hqM⟩ :=
    midpoint_from_empty_interior hY hB.S hB.M hB.thetaM hB.S_compact hB.M_compact hB.M_sub_S
      (fun u hu v hv q hq => titsAngle_triangle_on_component hB (hS_sub hu) (hS_sub hv) (hS_sub hq))
      hB.dense_antipodal_in_S hreal.1 hreal.2
      (compact_ball_line_loci_empty_interior hB hnoF)
      (hB.embed p) (hB.embed ζ) hp hζ hant
  have hpw_le : titsAngle (hB.embed p) w_ray ≤ Real.pi / 2 := by
    have hsymm : titsAngle (hB.embed p) w_ray = titsAngle w_ray (hB.embed p) := by
      unfold titsAngle
      have heq : (fun t : Set.Ioi (0 : ℝ) =>
          dist (hB.embed p ⟨t.1, t.2.le⟩) (w_ray ⟨t.1, t.2.le⟩) / (2 * t.1)) =
          fun t : Set.Ioi (0 : ℝ) =>
          dist (w_ray ⟨t.1, t.2.le⟩) (hB.embed p ⟨t.1, t.2.le⟩) / (2 * t.1) := by
        funext t; rw [dist_comm]
      rw [heq]
    rwa [hsymm]
  obtain ⟨w, hw_eq⟩ := hB.component_closed p w_ray (by linarith [Real.pi_pos])
  rw [← hw_eq] at hwp_le hwζ_le hqS hqM
  have hd_pw_le : dist p w ≤ Real.pi / 2 := by
    rw [dist_comm, hB.tits_eq_angle_of_lt_pi w p (by linarith [Real.pi_pos])]
    exact hwp_le
  have hd_wζ_le : dist w ζ ≤ Real.pi / 2 := by
    rw [hB.tits_eq_angle_of_lt_pi w ζ (by linarith [Real.pi_pos])]
    exact hwζ_le
  have htri_pwζ := dist_triangle p w ζ
  have hd_pw : dist p w = Real.pi / 2 := by linarith
  have hd_wζ : dist w ζ = Real.pi / 2 := by linarith
  obtain ⟨γ₁, hγ₁⟩ := (hG.unique_geod p w (by linarith [Real.pi_pos])).1
  obtain ⟨γ₂, hγ₂⟩ := (hG.unique_geod w ζ (by linarith [Real.pi_pos])).1
  let γ : ℝ → C := fun t => if t ≤ dist p w then γ₁ t else γ₂ (t - dist p w)
  have hγ_unit : IsUnitGeodesic p ζ γ :=
    isUnitGeodesic_concat hγ₁ hγ₂ (by linarith : dist p ζ = dist p w + dist w ζ)
  have hforce : ∀ r ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ q : C,
      titsAngle (hB.embed p) (hB.embed q) = r →
      titsAngle (hB.embed q) (hB.embed ζ) = Real.pi - r →
      titsAngle (hB.embed w) (hB.embed q) ≤ Real.pi / 2 →
      q = γ r := by
    intro r hr q hpq hqζ hwq
    have hd_pq : dist p q = r := by
      rw [hB.tits_eq_angle_of_lt_pi p q (by linarith [hr.2]), hpq]
    have hd_qζ : dist q ζ = Real.pi - r := by
      rw [hB.tits_eq_angle_of_lt_pi q ζ (by linarith [hr.1]), hqζ]
    have hd_wq : dist w q ≤ Real.pi / 2 := by
      rw [hB.tits_eq_angle_of_lt_pi w q (by linarith [Real.pi_pos])]
      exact hwq
    rcases le_or_gt r (Real.pi / 2) with hle | hgt
    · have hperim : dist w p + dist p q + dist q w < 2 * Real.pi := by
        rw [dist_comm w p, dist_comm q w]; linarith [Real.pi_pos]
      obtain ⟨m, hwp_m, hpq_m, hqw_m⟩ := lemma_2_2_tripod hG w p q hperim
      have hpw_m : dist p w = dist p m + dist m w := by
        rw [dist_comm w p, dist_comm w m, dist_comm m p] at hwp_m; linarith
      have hd_pm_pos : 0 < dist p m := by
        rw [dist_comm q w, dist_comm q m] at hqw_m
        linarith [hr.1]
      have hdmζ : dist m ζ = Real.pi - dist p m := by
        have h1 : dist m ζ ≤ dist m q + dist q ζ := dist_triangle m q ζ
        have h2 : dist p ζ ≤ dist p m + dist m ζ := dist_triangle p m ζ
        linarith
      have hdmζ_lt : dist m ζ < Real.pi := by linarith
      have hm_eq_γ1 : γ₁ (dist p m) = m :=
        unique_geod_passes_through hG hγ₁ (by linarith [Real.pi_pos]) hpw_m
      have hdm_le_pw : dist p m ≤ dist p w := by linarith [dist_nonneg (x := m) (y := w)]
      have hδ₁ : IsUnitGeodesic m ζ (fun t => γ (dist p m + t)) := by
        refine ⟨by simp [γ, hdm_le_pw, hm_eq_γ1], ?_, fun s hs t ht => ?_⟩
        · dsimp only
          have hsum : dist p m + dist m ζ = dist p ζ := by linarith
          rw [hsum, hγ_unit.2.1]
        · have hs' : dist p m + s ∈ Set.Icc (0 : ℝ) (dist p ζ) :=
            ⟨by linarith [hs.1, dist_nonneg (x := p) (y := m)], by linarith [hs.2]⟩
          have ht' : dist p m + t ∈ Set.Icc (0 : ℝ) (dist p ζ) :=
            ⟨by linarith [ht.1, dist_nonneg (x := p) (y := m)], by linarith [ht.2]⟩
          rw [hγ_unit.2.2 _ hs' _ ht']
          have : (dist p m + s) - (dist p m + t) = s - t := by ring
          rw [this]
      have hmq_lt : dist m q < Real.pi := by linarith [dist_nonneg (x := p) (y := m), Real.pi_pos]
      have hqζ_lt : dist q ζ < Real.pi := by linarith [hr.1]
      obtain ⟨α', hα'⟩ := (hG.unique_geod m q hmq_lt).1
      obtain ⟨β', hβ'⟩ := (hG.unique_geod q ζ hqζ_lt).1
      have hδ₂ := isUnitGeodesic_concat hα' hβ' (by linarith : dist m ζ = dist m q + dist q ζ)
      have huniq := (hG.unique_geod m ζ hdmζ_lt).2 (fun t => γ (dist p m + t)) _ hδ₁ hδ₂
        (dist m q) ⟨dist_nonneg, by linarith [dist_nonneg (x := q) (y := ζ)]⟩
      have hsum_r : dist p m + dist m q = r := by linarith
      rw [hsum_r] at huniq
      simpa [hα'.2.1] using huniq.symm
    · have hperim : dist w ζ + dist ζ q + dist q w < 2 * Real.pi := by
        rw [dist_comm ζ q, dist_comm q w]; linarith [Real.pi_pos]
      obtain ⟨m, hwζ_m, hζq_m, hqw_m⟩ := lemma_2_2_tripod hG w ζ q hperim
      have hd_ζm_pos : 0 < dist ζ m := by
        rw [dist_comm ζ q] at hζq_m
        rw [dist_comm q w, dist_comm q m, dist_comm m w] at hqw_m
        rw [dist_comm m ζ] at hwζ_m
        linarith [hr.2]
      have hdm_p : dist p m = Real.pi - dist ζ m := by
        have h1 : dist p m ≤ dist p q + dist q m := dist_triangle p q m
        have h2 : dist p ζ ≤ dist p m + dist m ζ := dist_triangle p m ζ
        rw [dist_comm ζ q] at hζq_m
        rw [dist_comm m q] at hζq_m
        rw [dist_comm m ζ] at h2
        linarith
      have hdmp_lt : dist p m < Real.pi := by linarith
      have hm_eq_γ2 : γ₂ (dist w m) = m :=
        unique_geod_passes_through hG hγ₂ (by linarith [Real.pi_pos]) hwζ_m
      have hwm_val : dist w m = dist p m - dist p w := by
        rw [dist_comm m ζ] at hwζ_m; linarith
      have hδ₁ : IsUnitGeodesic p m γ := by
        refine ⟨hγ_unit.1, ?_, fun s hs t ht =>
          hγ_unit.2.2 s ⟨hs.1, by linarith [hs.2]⟩ t ⟨ht.1, by linarith [ht.2]⟩⟩
        by_cases hhalf : dist p m ≤ dist p w
        · have hwm0 : dist w m = 0 := by linarith [dist_nonneg (x := w) (y := m)]
          have hwm_eq : w = m := dist_eq_zero.mp hwm0
          have hpm_eq : dist p m = dist p w := by linarith
          simp [γ, hpm_eq, hγ₁.2.1, hwm_eq]
        · simp only [γ, hhalf, ↓reduceIte]
          rw [← hwm_val, hm_eq_γ2]
      have hpm_split : dist p m = dist p q + dist q m := by
        rw [dist_comm ζ q, dist_comm m q] at hζq_m; linarith
      have hpq_lt : dist p q < Real.pi := by linarith [hr.2]
      have hqm_lt : dist q m < Real.pi := by linarith [dist_nonneg (x := p) (y := q)]
      obtain ⟨α', hα'⟩ := (hG.unique_geod p q hpq_lt).1
      obtain ⟨β', hβ'⟩ := (hG.unique_geod q m hqm_lt).1
      have hδ₂ := isUnitGeodesic_concat hα' hβ' hpm_split
      have huniq := (hG.unique_geod p m hdmp_lt).2 γ _ hδ₁ hδ₂ r
        ⟨hr.1.le, by linarith [dist_nonneg (x := q) (y := m)]⟩
      have hαr : α' r = q := by rw [← hd_pq, hα'.2.1]
      simpa [hd_pq, hαr] using huniq.symm
  have hM_closed : IsClosed (hB.embed ⁻¹' hB.M) := isClosed_preimage_M hB
  refine ⟨γ, hγ_unit, hd_eq_pi, ?_, ?_⟩
  · intro t ht
    by_cases h0 : t = 0
    · subst h0; rw [hγ_unit.1]; exact hp
    by_cases hpi : t = Real.pi
    · subst hpi; rw [← hd_eq_pi, hγ_unit.2.1]; exact hζ
    have ht_oo : t ∈ Set.Ioo (0 : ℝ) Real.pi :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 hpi⟩
    obtain ⟨q_ray, hq_mem, hpq, hqζ, hwq⟩ := hqS t ht
    obtain ⟨xq, hxq_eq⟩ := hS_sub hq_mem
    rw [← hxq_eq] at hpq hqζ hwq hq_mem
    rw [← hforce t ht_oo xq hpq hqζ hwq]
    exact hq_mem
  · intro t ht
    by_cases h_int : t ∈ Set.Ioo (0 : ℝ) Real.pi
    · obtain ⟨q_ray, hq_mem, hpq, hqζ, hwq⟩ := hqM t ht
      obtain ⟨xq, hxq_eq⟩ := hS_sub (hB.M_sub_S hq_mem)
      rw [← hxq_eq] at hpq hqζ hwq hq_mem
      rw [← hforce t h_int xq hpq hqζ hwq]
      exact hq_mem
    · have htheta_pi : hB.thetaM = Real.pi := by
        have h0_or_pi : t = 0 ∨ t = Real.pi := by
          by_contra hne; push Not at hne
          exact h_int ⟨lt_of_le_of_ne (by linarith [ht.1, hB.thetaM_le]) (Ne.symm hne.1),
                       lt_of_le_of_ne (by linarith [ht.2, hB.thetaM_le]) hne.2⟩
        rcases h0_or_pi with rfl | rfl <;> linarith [ht.1, ht.2, hB.thetaM_le]
      have hcont := continuousOn_isUnitGeodesic hγ_unit
      rw [hd_eq_pi] at hcont
      have ht_in : t ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨by linarith [ht.1, hB.thetaM_le], by linarith [ht.2, hB.thetaM_le]⟩
      by_cases h0 : t = 0
      · subst h0
        have htend : Filter.Tendsto (fun n : ℕ => Real.pi / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
        have hmem_Icc : ∀ n : ℕ, Real.pi / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) Real.pi := fun n =>
          ⟨by positivity, div_le_self Real.pi_pos.le (by linarith)⟩
        have hγ_tend : Filter.Tendsto (fun n : ℕ => γ (Real.pi / ((n : ℝ) + 2))) Filter.atTop (nhds (γ 0)) :=
          (hcont 0 ht_in).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
              (Filter.Eventually.of_forall hmem_Icc))
        change γ 0 ∈ hB.embed ⁻¹' hB.M
        refine hM_closed.mem_of_tendsto hγ_tend (Filter.Eventually.of_forall fun n => ?_)
        have htn_oo : Real.pi / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) Real.pi :=
          ⟨by positivity, div_lt_self Real.pi_pos (by linarith)⟩
        have htn_M : Real.pi / ((n : ℝ) + 2) ∈ Set.Icc (Real.pi - hB.thetaM) hB.thetaM := by
          rw [htheta_pi]; exact ⟨by linarith [htn_oo.1], htn_oo.2.le⟩
        obtain ⟨q_ray, hq_mem, hpq, hqζ, hwq⟩ := hqM _ htn_M
        obtain ⟨xq, hxq_eq⟩ := hS_sub (hB.M_sub_S hq_mem)
        rw [← hxq_eq] at hpq hqζ hwq hq_mem
        change hB.embed (γ _) ∈ hB.M
        rw [← hforce _ htn_oo xq hpq hqζ hwq]
        exact hq_mem
      · have hpi : t = Real.pi := by
          by_contra hne
          exact h_int ⟨lt_of_le_of_ne ht_in.1 (Ne.symm h0), lt_of_le_of_ne ht_in.2 hne⟩
        subst hpi
        have hdiv0 : Filter.Tendsto (fun n : ℕ => Real.pi / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
        have htend : Filter.Tendsto (fun n : ℕ => Real.pi - Real.pi / ((n : ℝ) + 2)) Filter.atTop (nhds Real.pi) := by
          simpa using (tendsto_const_nhds (x := Real.pi)).sub hdiv0
        have hmem_Icc : ∀ n : ℕ, Real.pi - Real.pi / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) Real.pi := fun n =>
          ⟨by
            have hge1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hle : Real.pi / ((n : ℝ) + 2) ≤ Real.pi := div_le_self Real.pi_pos.le hge1
            linarith,
           by
            have hnn : (0 : ℝ) ≤ Real.pi / ((n : ℝ) + 2) := by positivity
            linarith⟩
        have hγ_tend : Filter.Tendsto (fun n : ℕ => γ (Real.pi - Real.pi / ((n : ℝ) + 2)))
            Filter.atTop (nhds (γ Real.pi)) :=
          (hcont Real.pi ht_in).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
              (Filter.Eventually.of_forall hmem_Icc))
        change γ Real.pi ∈ hB.embed ⁻¹' hB.M
        refine hM_closed.mem_of_tendsto hγ_tend (Filter.Eventually.of_forall fun n => ?_)
        have htn_oo : Real.pi - Real.pi / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) Real.pi :=
          ⟨by
            have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hlt : Real.pi / ((n : ℝ) + 2) < Real.pi := div_lt_self Real.pi_pos hgt1
            linarith,
           by
            have hpos : (0 : ℝ) < Real.pi / ((n : ℝ) + 2) := by positivity
            linarith⟩
        have htn_M : Real.pi - Real.pi / ((n : ℝ) + 2) ∈ Set.Icc (Real.pi - hB.thetaM) hB.thetaM := by
          rw [htheta_pi]; exact ⟨by linarith [htn_oo.1], htn_oo.2.le⟩
        obtain ⟨q_ray, hq_mem, hpq, hqζ, hwq⟩ := hqM _ htn_M
        obtain ⟨xq, hxq_eq⟩ := hS_sub (hB.M_sub_S hq_mem)
        rw [← hxq_eq] at hpq hqζ hwq hq_mem
        change hB.embed (γ _) ∈ hB.M
        rw [← hforce _ htn_oo xq hpq hqζ hwq]
        exact hq_mem

/-- Elementary 3-point tent-function lemma: a function `f(t) = min (A + t) (B + L - t)` cannot
attain the same value `θ` at three strictly ordered points `t₁ < t₂ < t₃`. -/
lemma tent_not_three_equal (A B L θ t₁ t₂ t₃ : ℝ)
    (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (h1 : min (A + t₁) (B + (L - t₁)) = θ)
    (h2 : min (A + t₂) (B + (L - t₂)) = θ)
    (h3 : min (A + t₃) (B + (L - t₃)) = θ) : False := by
  have h1a : θ ≤ A + t₁ := by rw [← h1]; exact min_le_left _ _
  have h1b : θ ≤ B + (L - t₁) := by rw [← h1]; exact min_le_right _ _
  have h3a : θ ≤ A + t₃ := by rw [← h3]; exact min_le_left _ _
  have h3b : θ ≤ B + (L - t₃) := by rw [← h3]; exact min_le_right _ _
  have h2a : θ < A + t₂ := by linarith
  have h2b : θ < B + (L - t₂) := by linarith
  have hlt : θ < min (A + t₂) (B + (L - t₂)) := lt_min h2a h2b
  linarith

/-- Geometric core of Theorem 2.4. The proof only uses the supplied
angle laws and the fact that the boundary set meets the component.
The exported statement specializes this argument to the walk's support. -/
theorem theorem_2_4_proof {Y C H : Type*} [MetricSpace Y] [ProperSpace Y] [MetricSpace C]
    [Group H] [Countable H] [MulAction H Y] [MulAction H C] (o : Y)
    (hY : IsCAT0 Y) (hiso : ∀ h : H, Isometry (fun y : Y => h • y))
    (hG : CompleteCAT1MetricGraph C)
    (hB : MetricGraphBoundaryInput (Y := Y) (C := C) (H := H) o) :
    (∃ ξ : C, ∀ h : H, h • ξ = ξ) ∨ ContainsFreeSubgroup2 H := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hnofix, hnoF⟩ := hboth
  have hS_sub := lemma_2_1_sub_component hB hnoF
  have hdiamS := (lemma_2_1 hB hnoF).1
  by_cases hhalf : hB.thetaM = Real.pi / 2
  · let MC : Set C := hB.embed ⁻¹' hB.M
    have hMC_ne : MC.Nonempty := by
      obtain ⟨m, hm⟩ := hB.M_nonempty
      obtain ⟨xm, hxm⟩ := hS_sub (hB.M_sub_S hm)
      exact ⟨xm, by change hB.embed xm ∈ hB.M; rwa [hxm]⟩
    have hMC_inv : ∀ (h : H) (x : C), x ∈ MC → h • x ∈ MC := by
      intro h x hx
      obtain ⟨η, hηM, B₁, hB₁⟩ := hB.M_inv h (hB.embed x) hx
      obtain ⟨B₂, hB₂⟩ := hB.embed_equivar h x
      have hbdd : ∃ B : ℝ, ∀ t : NNReal, dist (hB.embed (h • x) t) (η t) ≤ B :=
        ⟨B₁ + B₂, fun t => by
          have t1 := dist_triangle (hB.embed (h • x) t) (h • hB.embed x t) (η t)
          rw [dist_comm (h • hB.embed x t) (η t)] at t1
          linarith [hB₁ t, hB₂ t]⟩
      have heq := geodesicRay_eq_of_bounded_dist hY hbdd
      change hB.embed (h • x) ∈ hB.M
      rwa [heq]
    have hMC_diam : ∀ x ∈ MC, ∀ y ∈ MC, dist x y ≤ Real.pi / 2 := by
      intro x hx y hy
      have hang := diam_M_le_half_pi_of_dense hB hhalf (hB.embed x) hx (hB.embed y) hy
      rw [hB.tits_eq_angle_of_lt_pi x y (by linarith [Real.pi_pos])]
      exact hang
    obtain ⟨e, he⟩ := lemma_2_2_fixed hG (dist_smul_eq_of_lt_pi hY hiso hB) MC hMC_ne hMC_inv hMC_diam
    obtain ⟨h, hh⟩ := hnofix e
    exact hh (he h)
  · have htheta_gt : Real.pi / 2 < hB.thetaM := lt_of_le_of_ne hB.thetaM_ge (Ne.symm hhalf)
    obtain ⟨p₀_ray, ζ₀_ray, hp₀_ray, hζ₀_ray, hant_ray⟩ := exists_antipodal_in_S hB
    obtain ⟨p₀, hp₀_eq⟩ := hS_sub hp₀_ray
    obtain ⟨ζ₀, hζ₀_eq⟩ := hS_sub hζ₀_ray
    rw [← hp₀_eq] at hp₀_ray hant_ray
    rw [← hζ₀_eq] at hζ₀_ray hant_ray
    obtain ⟨γ, hγ, hd_pi, _, hγM⟩ := proposition_2_3 hY hG hB hnoF p₀ ζ₀ hp₀_ray hζ₀_ray hant_ray
    set L₀ : ℝ := 2 * hB.thetaM - Real.pi
    have hL₀_pos : 0 < L₀ := by dsimp only [L₀]; linarith
    let σ : ℝ → C := fun t => γ (Real.pi - hB.thetaM + t)
    have hσ_dist : dist (γ (Real.pi - hB.thetaM)) (γ hB.thetaM) = L₀ := by
      rw [hγ.2.2 (Real.pi - hB.thetaM) ⟨by linarith [hB.thetaM_le], by linarith [Real.pi_pos, hB.thetaM_ge]⟩
                 hB.thetaM ⟨by linarith [Real.pi_pos, hB.thetaM_ge], by linarith [hB.thetaM_le]⟩]
      have : (Real.pi - hB.thetaM) - hB.thetaM = -L₀ := by dsimp only [L₀]; ring
      rw [this, abs_neg, abs_of_pos hL₀_pos]
    have hσ_unit : IsUnitGeodesic (γ (Real.pi - hB.thetaM)) (γ hB.thetaM) σ := by
      refine ⟨by simp [σ], ?_, fun s hs t ht => ?_⟩
      · rw [hσ_dist]; simp only [σ, L₀]; congr 1; ring
      · rw [hσ_dist] at hs ht
        have hs' : Real.pi - hB.thetaM + s ∈ Set.Icc (0 : ℝ) (dist p₀ ζ₀) :=
          ⟨by linarith [hs.1, hB.thetaM_le], by linarith [hs.2, hB.thetaM_le]⟩
        have ht' : Real.pi - hB.thetaM + t ∈ Set.Icc (0 : ℝ) (dist p₀ ζ₀) :=
          ⟨by linarith [ht.1, hB.thetaM_le], by linarith [ht.2, hB.thetaM_le]⟩
        rw [hγ.2.2 _ hs' _ ht']
        have : (Real.pi - hB.thetaM + s) - (Real.pi - hB.thetaM + t) = s - t := by ring
        rw [this]
    obtain ⟨p, len, hlen_pos, hlen_lt, hp_sub, hp_isom, hp_novert⟩ :=
      exists_vertex_free_subinterval hG hσ_unit (by rw [hσ_dist]; exact hL₀_pos)
    have hp_in_M : ∀ t ∈ Set.Icc (0 : ℝ) len, hB.embed (p t) ∈ hB.M := by
      intro t ht
      obtain ⟨s, hs, hse⟩ := hp_sub t ht
      rw [hσ_dist] at hs
      rw [← hse]
      exact hγM (Real.pi - hB.thetaM + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    let t₁ : ℝ := len / 4
    let t₂ : ℝ := len / 2
    let t₃ : ℝ := 3 * len / 4
    have ht1 : t₁ ∈ Set.Ioo (0 : ℝ) len := ⟨by dsimp only [t₁]; linarith, by dsimp only [t₁]; linarith⟩
    have ht2 : t₂ ∈ Set.Ioo (0 : ℝ) len := ⟨by dsimp only [t₂]; linarith, by dsimp only [t₂]; linarith⟩
    have ht3 : t₃ ∈ Set.Ioo (0 : ℝ) len := ⟨by dsimp only [t₃]; linarith, by dsimp only [t₃]; linarith⟩
    obtain ⟨ζ_ray, hζS_ray, hζ1, hζ2, hζ3⟩ := hB.exists_common_thetaM
      (hB.embed (p t₁)) (hB.embed (p t₂)) (hB.embed (p t₃))
      (hp_in_M t₁ ⟨ht1.1.le, ht1.2.le⟩)
      (hp_in_M t₂ ⟨ht2.1.le, ht2.2.le⟩)
      (hp_in_M t₃ ⟨ht3.1.le, ht3.2.le⟩)
    obtain ⟨ζ, hζ_eq⟩ := hS_sub hζS_ray
    rw [← hζ_eq] at hζS_ray hζ1 hζ2 hζ3
    have hd_eq : ∀ t ∈ Set.Icc (0 : ℝ) len,
        titsAngle (hB.embed ζ) (hB.embed (p t)) = hB.thetaM → dist ζ (p t) = hB.thetaM := by
      intro t ht hang
      by_cases hpi : hB.thetaM = Real.pi
      · have hle := hdiamS ζ (p t) hζS_ray (hB.M_sub_S (hp_in_M t ht))
        have hge := hB.angle_le_tits ζ (p t)
        linarith
      · have hlt : titsAngle (hB.embed ζ) (hB.embed (p t)) < Real.pi := by
          rw [hang]; exact lt_of_le_of_ne hB.thetaM_le hpi
        rw [hB.tits_eq_angle_of_lt_pi ζ (p t) hlt, hang]
    have hd1 : dist ζ (p t₁) = hB.thetaM := hd_eq t₁ ⟨ht1.1.le, ht1.2.le⟩ hζ1
    have hd2 : dist ζ (p t₂) = hB.thetaM := hd_eq t₂ ⟨ht2.1.le, ht2.2.le⟩ hζ2
    have hd3 : dist ζ (p t₃) = hB.thetaM := hd_eq t₃ ⟨ht3.1.le, ht3.2.le⟩ hζ3
    have hζ_not_in : ∀ t ∈ Set.Icc (0 : ℝ) len, ζ ≠ p t := by
      intro t ht hzeq
      have h1 : dist ζ (p t₁) = |t - t₁| := by
        rw [hzeq]; exact hp_isom t ht t₁ ⟨ht1.1.le, ht1.2.le⟩
      have h2 : |t - t₁| ≤ len := abs_le.mpr ⟨by linarith [ht.1, ht1.2], by linarith [ht.2, ht1.1]⟩
      linarith
    have hf1 : min (dist ζ (p 0) + t₁) (dist ζ (p len) + (len - t₁)) = hB.thetaM := by
      rw [← dist_edge_min_formula hG hlen_pos hlen_lt hp_isom hp_novert ζ hζ_not_in ht1, hd1]
    have hf2 : min (dist ζ (p 0) + t₂) (dist ζ (p len) + (len - t₂)) = hB.thetaM := by
      rw [← dist_edge_min_formula hG hlen_pos hlen_lt hp_isom hp_novert ζ hζ_not_in ht2, hd2]
    have hf3 : min (dist ζ (p 0) + t₃) (dist ζ (p len) + (len - t₃)) = hB.thetaM := by
      rw [← dist_edge_min_formula hG hlen_pos hlen_lt hp_isom hp_novert ζ hζ_not_in ht3, hd3]
    exact tent_not_three_equal (dist ζ (p 0)) (dist ζ (p len)) len hB.thetaM t₁ t₂ t₃
      (by dsimp only [t₁, t₂]; linarith) (by dsimp only [t₂, t₃]; linarith) hf1 hf2 hf3

end StrongTitsCAT0
