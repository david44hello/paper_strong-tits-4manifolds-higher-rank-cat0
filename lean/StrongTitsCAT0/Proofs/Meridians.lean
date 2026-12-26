-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import StrongTitsCAT0.Proofs.MetricGraph
public import StrongTitsCAT0.Proofs.Regular

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Bases
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Supported meridians of an axis

A pair of supported meridians with distinct midpoints gives an actual
family of antipodal pairs at angles decreasing to zero from the first pole.
-/
@[expose] public section
namespace StrongTitsCAT0.RankTwo
variable {Y : Type*} [MetricSpace Y] {o : Y}

def Lune (p q y : GeodesicRay o) : Set (GeodesicRay o) :=
  {x | (titsAngle p x + titsAngle x y = Real.pi / 2) ∨
       (titsAngle q x + titsAngle x y = Real.pi / 2)}

private lemma swap_angle (x y : GeodesicRay o) : titsAngle x y = titsAngle y x := by
  unfold titsAngle
  congr 2
  exact congrArg iSup (funext fun t => by rw [dist_comm])

structure Meridian (S : Set (GeodesicRay o)) (p q : GeodesicRay o) where
  α : ℝ → GeodesicRay o
  left : α 0 = p
  right : α Real.pi = q
  mem : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, α t ∈ S
  metric : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
    titsAngle (α s) (α t) = |s-t|

namespace Meridian
variable {S : Set (GeodesicRay o)} {p q : GeodesicRay o}

noncomputable def middle (γ : Meridian S p q) := γ.α (Real.pi / 2)

private lemma mid_mem : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
  ⟨half_pos Real.pi_pos |>.le, half_lt_self Real.pi_pos |>.le⟩

lemma from_left (γ : Meridian S p q) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    titsAngle p (γ.α t) = t := by
  simpa only [γ.left, zero_sub, abs_neg, abs_of_nonneg ht.1] using
    γ.metric 0 (Set.left_mem_Icc.mpr Real.pi_pos.le) t ht

lemma from_right (γ : Meridian S p q) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    titsAngle q (γ.α t) = Real.pi - t := by
  simpa only [γ.right, abs_of_nonneg (sub_nonneg.mpr ht.2)] using
    γ.metric Real.pi (Set.right_mem_Icc.mpr Real.pi_pos.le) t ht

lemma equatorial (γ : Meridian S p q) : γ.middle ∈ Equator p q := by
  exact ⟨γ.from_left _ mid_mem, (γ.from_right _ mid_mem).trans (by ring)⟩

lemma in_lune (γ : Meridian S p q) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    γ.α t ∈ Lune p q γ.middle := by
  have hd := γ.metric t ht _ mid_mem
  rcases le_total t (Real.pi / 2) with h | h
  · left
    rw [γ.from_left t ht, middle, hd, abs_of_nonpos (by linarith)]
    ring
  · right
    rw [γ.from_right t ht, middle, hd, abs_of_nonneg (by linarith)]
    ring

lemma parameter (geo : BoundaryGeometry Y) (γ : Meridian S p q) {x : GeodesicRay o}
    (hx : x ∈ Lune p q γ.middle) :
    ∃ t ∈ Set.Icc (0 : ℝ) Real.pi, γ.α t = x := by
  have hp := γ.equatorial.1
  have hq := γ.equatorial.2
  unfold Lune at hx
  simp only [Set.mem_ofPred_eq, swap_angle x γ.middle] at hx
  rcases hx with hx | hx
  · let t := titsAngle p x
    have ht : t ∈ Set.Icc (0 : ℝ) Real.pi := ⟨titsAngle_nonneg _ _, (geo.angular o p x).2.1⟩
    have hle : t ≤ Real.pi / 2 := by unfold t; linarith [titsAngle_nonneg γ.middle x]
    refine ⟨t, ht, ?_⟩
    have hd : titsAngle γ.middle (γ.α t) = Real.pi / 2 - t :=
      (γ.metric _ mid_mem t ht).trans (abs_of_nonneg (sub_nonneg.mpr hle))
    have he := geo.aligned o p γ.middle (γ.α t) x (hp.trans_lt (half_lt_self Real.pi_pos))
      (by rw [γ.from_left t ht, hp, hd]; ring) (hp.trans hx.symm)
    rw [γ.from_left t ht, show t = titsAngle p x from rfl, sub_self, abs_zero] at he
    by_contra h
    exact ((geo.angular o (γ.α t) x).1 h).ne' he
  · let t := Real.pi - titsAngle q x
    have ht : t ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨sub_nonneg.mpr (geo.angular o q x).2.1, sub_le_self _ (titsAngle_nonneg _ _)⟩
    have hle : Real.pi / 2 ≤ t := by unfold t; linarith [titsAngle_nonneg γ.middle x]
    refine ⟨t, ht, ?_⟩
    have hd : titsAngle γ.middle (γ.α t) = t - Real.pi / 2 :=
      (γ.metric _ mid_mem t ht).trans (by rw [abs_of_nonpos (by linarith)]; ring)
    have he := geo.aligned o q γ.middle (γ.α t) x (hq.trans_lt (half_lt_self Real.pi_pos))
      (by rw [γ.from_right t ht, hq, hd]; ring) (hq.trans hx.symm)
    rw [γ.from_right t ht, show Real.pi - t = titsAngle q x by unfold t; ring,
      sub_self, abs_zero] at he
    by_contra h
    exact ((geo.angular o (γ.α t) x).1 h).ne' he

lemma subset (geo : BoundaryGeometry Y) (γ : Meridian S p q) :
    Lune p q γ.middle ⊆ S := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := γ.parameter geo hx
  exact γ.mem t ht

/-- Short triangles on the two halves force the opposite parametrizations
of two distinct meridians to give antipodes. -/
lemma opposite (geo : BoundaryGeometry Y) (dim : DimOneLE o) (γ δ : Meridian S p q)
    (hd : titsAngle γ.middle δ.middle = Real.pi)
    (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    titsAngle (γ.α r) (δ.α (Real.pi - r)) = Real.pi := by
  have hr' : r ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hr.1.le, by linarith [hr.2, Real.pi_pos]⟩
  have h' : Real.pi - r ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith [hr'.2], sub_le_self _ hr.1.le⟩
  apply le_antisymm (geo.angular _ _ _).2.1
  by_contra! hsmall
  obtain ⟨m, hm₁, hm₂, hm₃⟩ := geo.tripod o dim p (γ.α r) (δ.α (Real.pi - r))
    (by rw [γ.from_left _ hr', δ.from_left _ h']; linarith)
  have hdist : titsAngle γ.middle (γ.α r) = Real.pi / 2 - r :=
    (γ.metric _ mid_mem _ hr').trans (abs_of_nonneg (by linarith [hr.2]))
  have hdist' : titsAngle δ.middle (δ.α (Real.pi - r)) = Real.pi / 2 - r :=
    (δ.metric _ mid_mem _ h').trans (by rw [abs_of_nonpos (by linarith [hr.2])]; ring)
  have ht := (geo.angular o γ.middle m).2.2 (γ.α r)
  rw [swap_angle m (γ.α r)] at ht
  have hpm : 0 < titsAngle p m := by
    rw [γ.from_left _ hr'] at hm₁
    rw [δ.from_left _ h'] at hm₂
    linarith
  have hpd := geo.aligned o p (δ.α (Real.pi-r)) δ.middle m
    (by rw [δ.from_left _ h']; linarith [hr.1])
    (by rw [δ.from_left _ h', δ.equatorial.1, swap_angle _ δ.middle, hdist']; ring) hm₂
  rw [δ.equatorial.1, abs_of_nonneg (by
    rw [γ.from_left _ hr'] at hm₁
    linarith [hr.2, titsAngle_nonneg (γ.α r) m])] at hpd
  rw [γ.from_left _ hr'] at hm₁
  linarith [(geo.angular o γ.middle δ.middle).2.2 m]

/-- The angular antipode supplied simultaneously on a countable dense
subset also works on the entire union of the two meridians. -/
lemma antipode_union (geo : BoundaryGeometry Y) (γ δ : Meridian S p q)
    (ant : ∀ D : Set (GeodesicRay o), D ⊆ S → D.Countable →
      ∃ z ∈ S, ∀ x ∈ D, titsAngle x z = Real.pi) :
    ∃ z ∈ S, ∀ x ∈ Lune p q γ.middle ∪ Lune p q δ.middle, titsAngle x z = Real.pi := by
  have : Nonempty (Set.Icc (0 : ℝ) Real.pi) := ⟨⟨0, le_rfl, Real.pi_pos.le⟩⟩
  obtain ⟨t, ht⟩ := TopologicalSpace.exists_dense_seq (Set.Icc (0 : ℝ) Real.pi)
  let samples (A : Meridian S p q) := Set.range fun n => A.α (t n).val
  have sub (A : Meridian S p q) : samples A ⊆ S :=
    Set.range_subset_iff.mpr fun n => A.mem _ (t n).property
  obtain ⟨z, hz, h⟩ := ant (samples γ ∪ samples δ) (Set.union_subset (sub γ) (sub δ))
    ((Set.countable_range _).union (Set.countable_range _))
  have extend (A : Meridian S p q) (hs : samples A ⊆ samples γ ∪ samples δ)
      (x) (hx : x ∈ Lune p q A.middle) : titsAngle x z = Real.pi := by
    obtain ⟨r, hr, rfl⟩ := A.parameter geo hx
    apply le_antisymm (geo.angular _ _ _).2.1
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp ht ⟨r, hr⟩ ε hε
    change dist r (t n).val < ε at hn
    rw [Real.dist_eq, abs_sub_comm] at hn
    have hu := (geo.angular o (A.α (t n).val) z).2.2 (A.α r)
    rw [h _ (hs (Set.mem_range_self n)), A.metric _ (t n).property _ hr, swap_angle z] at hu
    linarith
  refine ⟨z, hz, fun x hx => ?_⟩
  exact hx.elim (extend γ Set.subset_union_left x) (extend δ Set.subset_union_right x)

/-- The line ends are fixed by the translating isometry. -/
lemma fixed_ends {H : Type*} [Group H] [MulAction H Y] (g : H)
    (hiso : Isometry (fun x : Y => g • x)) {c : ℝ → Y}
    (htr : Translates (fun x : Y => g • x) c) (he : Ends c p q) :
    BoundaryFixes g p ∧ BoundaryFixes g q := by
  obtain ⟨hc, τ, hτ, h⟩ := htr
  change ∀ t, g • c t = c (t + τ) at h
  have bound (y : Y) (s : ℝ) (B : ℝ) (hb : dist y (c s) ≤ B) :
      dist y (g • y) ≤ B + τ + B := by
    have h1 : dist (c s) (g • c s) = τ := by
      rw [h s, hc, show s - (s + τ) = -τ by ring, abs_neg, abs_of_pos hτ]
    have h2 : dist (g • c s) (g • y) ≤ B := (hiso.dist_eq (c s) y).trans_le (by rwa [dist_comm])
    exact (dist_triangle _ (g • c s) _).trans
      (add_le_add ((dist_triangle _ (c s) _).trans (add_le_add hb h1.le)) h2)
  obtain ⟨⟨B, hB⟩, ⟨D, hD⟩⟩ := he
  exact ⟨⟨B + τ + B, fun t => bound _ _ B (hB t)⟩, ⟨D + τ + D, fun t => bound _ _ D (hD t)⟩⟩

/-- Translate a supported meridian between fixed poles. No action on the
whole ray space is required. -/
lemma translate {H : Type*} [Group H] [MulAction H Y] (hY : IsCAT0 Y)
    (iso : ∀ h : H, Isometry (fun x : Y => h • x)) (g : H)
    (hf : BoundaryFixes g p ∧ BoundaryFixes g q) (γ : Meridian S p q)
    (hinv : ∀ x ∈ S, ∃ y ∈ S, ∃ B : ℝ, ∀ t : NNReal, dist (y t) (g • x t) ≤ B) :
    ∃ δ : Meridian S p q, ∃ C : ℝ, ∀ t : NNReal, dist (δ.middle t) (g • γ.middle t) ≤ C := by
  classical
  have image (r : ℝ) : ∃ y : GeodesicRay o, r ∈ Set.Icc (0 : ℝ) Real.pi →
      y ∈ S ∧ ∃ B : ℝ, ∀ t : NNReal, dist (y t) (g • γ.α r t) ≤ B := by
    by_cases hr : r ∈ Set.Icc (0 : ℝ) Real.pi
    · obtain ⟨y, hy, hb⟩ := hinv _ (γ.mem r hr)
      exact ⟨y, fun _ => ⟨hy, hb⟩⟩
    · exact ⟨p, fun h => (hr h).elim⟩
  choose β hβ using image
  have uniq (x y : GeodesicRay o) (hx : BoundaryFixes g x)
      (hy : ∃ B : ℝ, ∀ t : NNReal, dist (y t) (g • x t) ≤ B) : y = x := by
    obtain ⟨C, hC⟩ := hx
    obtain ⟨B, hB⟩ := hy
    exact geodesicRay_eq_of_bounded_dist hY ⟨B + C, fun t =>
      (dist_triangle _ (g • x t) _).trans (add_le_add (hB t) (by rw [dist_comm]; exact hC t))⟩
  have left : β 0 = p := uniq p _ hf.1 (by simpa only [γ.left] using
    (hβ 0 (Set.left_mem_Icc.mpr Real.pi_pos.le)).2)
  have right : β Real.pi = q := uniq q _ hf.2 (by simpa only [γ.right] using
    (hβ Real.pi (Set.right_mem_Icc.mpr Real.pi_pos.le)).2)
  refine ⟨⟨β, left, right, fun r hr => (hβ r hr).1, ?_⟩, (hβ _ mid_mem).2⟩
  intro s hs t ht
  exact (angle_of_translation hY iso g (hβ s hs).2 (hβ t ht).2).trans (γ.metric s hs t ht)

/-- A family of antipodal pairs converging to the poles, one endpoint
on each meridian. The angular distance to the first pole is positive
and strictly less than π/2 at every index. -/
theorem approaching_poles (geo : BoundaryGeometry Y) (dim : DimOneLE o)
    (γ δ : Meridian S p q) (hd : titsAngle γ.middle δ.middle = Real.pi) :
    ∃ ξ η : ℕ → GeodesicRay o,
      (∀ n, ξ n ∈ Lune p q γ.middle ∧ η n ∈ Lune p q δ.middle ∧
        titsAngle (ξ n) (η n) = Real.pi ∧ titsAngle p (ξ n) ∈ Set.Ioo 0 (Real.pi/2)) ∧
      Filter.Tendsto (fun n => titsAngle p (ξ n)) Filter.atTop (nhds 0) := by
  let r := fun n : ℕ => (Real.pi / 4) / ((n : ℝ) + 1)
  have hr (n : ℕ) : r n ∈ Set.Ioo 0 (Real.pi/2) := by
    unfold r
    refine ⟨by positivity, lt_of_le_of_lt (div_le_self (by positivity) ?_) (by linarith [Real.pi_pos])⟩
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hI (n : ℕ) : r n ∈ Set.Icc 0 Real.pi :=
    ⟨(hr n).1.le, (hr n).2.le.trans mid_mem.2⟩
  refine ⟨fun n => γ.α (r n), fun n => δ.α (Real.pi - r n), fun n => ?_, ?_⟩
  · exact ⟨γ.in_lune _ (hI n), δ.in_lune _
      ⟨sub_nonneg.mpr (hI n).2, sub_le_self _ (hI n).1⟩,
      γ.opposite geo dim δ hd _ (hr n), by rw [γ.from_left _ (hI n)]; exact hr n⟩
  · have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop
    exact (tendsto_const_nhds.div_atTop ht (a := Real.pi / 4)).congr'
      (Filter.Eventually.of_forall fun n => (γ.from_left _ (hI n)).symm)

end Meridian
end StrongTitsCAT0.RankTwo
