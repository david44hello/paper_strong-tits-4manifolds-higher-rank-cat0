-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Proofs.CarrierPeriod

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Regular directions on an ideal semicircle (Lemma 5.2)

We first construct short angular geodesics in a proper CAT(0) space by
iterated bisection. The two endpoints are prescribed throughout.

An angular geodesic leaving the semicircle has a last parameter in it.
The direction at this parameter is read off at time one. On sufficiently
short segments it is interior and avoids all the finitely many branches.
-/

@[expose] public section

namespace StrongTitsCAT0

variable {Y : Type*} [MetricSpace Y]

namespace CarrierPeriod

/-- Short angular geodesics with prescribed endpoints (BH99, II.9.21).
Only the restriction of the parametrization to the indicated interval matters. -/
def ShortTitsGeodesics (o : Y) : Prop :=
  ∀ ξ η : GeodesicRay o, titsAngle ξ η < Real.pi →
    ∃ α : ℝ → GeodesicRay o, α 0 = ξ ∧ α (titsAngle ξ η) = η ∧
      ∀ r ∈ Set.Icc (0 : ℝ) (titsAngle ξ η), ∀ s ∈ Set.Icc (0 : ℝ) (titsAngle ξ η),
        titsAngle (α r) (α s) = |r - s|

/-! ### Angular comparison

We derive the short-segment input directly from CAT(0) comparison. For the
angular triangle inequality, cut the chord between the two unit vectors
by the middle ray in the Euclidean comparison configuration. -/

namespace Angular

open Filter Topology

variable {o : Y}

lemma nonneg (x y : GeodesicRay o) : 0 ≤ titsAngle x y := by
  unfold titsAngle
  exact mul_nonneg zero_le_two (Real.arcsin_nonneg.mpr (Real.iSup_nonneg fun s =>
    div_nonneg dist_nonneg (mul_nonneg zero_le_two s.property.le)))

lemma le_pi (x y : GeodesicRay o) : titsAngle x y ≤ Real.pi := by
  unfold titsAngle
  exact (mul_le_mul_of_nonneg_left (Real.arcsin_le_pi_div_two _) zero_le_two).trans_eq
    (by ring)

lemma comm (x y : GeodesicRay o) : titsAngle x y = titsAngle y x := by
  unfold titsAngle
  simp only [dist_comm]

lemma self (x : GeodesicRay o) : titsAngle x x = 0 := by simp [titsAngle]

lemma eq_of_le_zero {x y : GeodesicRay o} (h : titsAngle x y ≤ 0) : x = y := by
  ext t
  apply dist_le_zero.mp
  simpa [h.antisymm (nonneg x y)] using dist_rays_le_two_mul_sin_half_titsAngle x y t

private lemma chord_le {x y : GeodesicRay o} {a : ℝ} (hxy : titsAngle x y ≤ a)
    (ha : a ≤ Real.pi) (t : NNReal) :
    dist (x t) (y t) ≤ 2 * (t : ℝ) * Real.sin (a / 2) := by
  apply (dist_rays_le_two_mul_sin_half_titsAngle x y t).trans
  exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [nonneg x y, Real.pi_pos]) (by linarith) (by linarith)) (by positivity)

private lemma le_of_chord {x y : GeodesicRay o} {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ Real.pi)
    (h : ∀ t : NNReal, dist (x t) (y t) ≤ 2 * (t : ℝ) * Real.sin (a / 2)) :
    titsAngle x y ≤ a := by
  have hs : (⨆ t : Set.Ioi (0 : ℝ),
      dist (x ⟨t.val, t.property.le⟩) (y ⟨t.val, t.property.le⟩) / (2 * t.val)) ≤
      Real.sin (a / 2) := by
    refine ciSup_le fun t => (div_le_iff₀ (mul_pos two_pos t.property)).mpr ?_
    rw [mul_comm (Real.sin _)]
    exact h ⟨t.val, t.property.le⟩
  have he := Real.arcsin_le_arcsin hs
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)] at he
  unfold titsAngle
  linarith only [he]

private lemma half_chord (a : ℝ) : 1 - Real.cos a = 2 * Real.sin (a / 2) ^ 2 := by
  have h := Real.cos_two_mul' (a / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  linarith only [h, Real.sin_sq_add_cos_sq (a / 2)]

private lemma segment (x : GeodesicRay o) (t : NNReal) :
    IsGeodesicSegment o (x t) (fun u => x (u * (t : ℝ)).toNNReal) := by
  refine ⟨by simp [x.map_zero'], by simp, fun s hs u hu => ?_⟩
  have ht := NNReal.coe_nonneg t
  rw [x.dist_eq, dist_comm o, ray_dist_base, Real.coe_toNNReal _ (mul_nonneg hs.1 ht),
    Real.coe_toNNReal _ (mul_nonneg hu.1 ht), ← sub_mul, abs_mul, abs_of_nonneg ht]

private lemma chord_part (a b : ℝ) :
    (Real.sin a + Real.sin b) ^ 2 + Real.sin (a + b) ^ 2 -
      2 * (Real.sin a + Real.sin b) * Real.sin (a + b) * Real.cos a =
      (2 * Real.sin ((a + b) / 2) * Real.sin a) ^ 2 := by
  have h : Real.sin a + Real.sin b - Real.sin (a + b) * Real.cos a =
      Real.sin a * (1 - Real.cos (a + b)) := by
    have hs := Real.sin_sub (a + b) a
    rw [add_sub_cancel_left] at hs
    linarith only [hs]
  calc
    _ = (Real.sin a + Real.sin b - Real.sin (a + b) * Real.cos a) ^ 2 +
        Real.sin (a + b) ^ 2 * Real.sin a ^ 2 := by
      linear_combination -Real.sin (a + b) ^ 2 * (Real.sin_sq_add_cos_sq a)
    _ = _ := by
      rw [h]
      linear_combination Real.sin a ^ 2 * (Real.sin_sq_add_cos_sq (a + b)) +
        2 * Real.sin a ^ 2 * (half_chord (a + b))

/-- Comparison with one of the two pieces of the chord, scaled by the
denominator of the radial parameter. -/
private lemma part_bound (hcat : IsCAT0 Y) (x z : GeodesicRay o)
    {a b q : ℝ} (ha : titsAngle x z = a) (hb : 0 ≤ b) (hp : a + b < Real.pi)
    (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (he : q * (Real.sin a + Real.sin b) = Real.sin (a + b)) (t : NNReal) :
    dist (x t) (z (q * (t : ℝ)).toNNReal) * (Real.sin a + Real.sin b) ≤
      2 * (t : ℝ) * Real.sin ((a + b) / 2) * Real.sin a := by
  have ha0 := ha ▸ nonneg x z
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith)
  have hs' := Real.sin_nonneg_of_nonneg_of_le_pi hb (by linarith)
  have hsum := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ (a + b) / 2 by linarith) (by linarith [Real.pi_pos])
  have hc := hcat.2 _ _ _ _ _ (segment x t) (segment z t) 1 (by norm_num) q hq
  have hq0 := hq.1
  rw [one_mul, Real.toNNReal_coe, dist_comm o, ray_dist_base, dist_comm o, ray_dist_base] at hc
  have hd := pow_le_pow_left₀ dist_nonneg (dist_rays_le_two_mul_sin_half_titsAngle x z t) 2
  rw [ha] at hd
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow]
  have hu : dist (x t) (z (q * (t : ℝ)).toNNReal) ^ 2 ≤
      (t : ℝ) ^ 2 * (1 + q ^ 2 - 2 * q * Real.cos a) := by
    linear_combination hc + q * hd - 2 * q * (t : ℝ) ^ 2 * (half_chord a)
  apply (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans_eq
  calc
    _ = (t : ℝ) ^ 2 * ((Real.sin a + Real.sin b) ^ 2 +
        (q * (Real.sin a + Real.sin b)) ^ 2 -
        2 * (Real.sin a + Real.sin b) * (q * (Real.sin a + Real.sin b)) * Real.cos a) := by ring
    _ = _ := by rw [he, chord_part]; ring

/-- The angular triangle inequality in the based-ray model. -/
theorem triangle (hcat : IsCAT0 Y) (x z y : GeodesicRay o) :
    titsAngle x y ≤ titsAngle x z + titsAngle z y := by
  let a := titsAngle x z
  let b := titsAngle z y
  have ha : 0 ≤ a := nonneg _ _
  have hb : 0 ≤ b := nonneg _ _
  change titsAngle x y ≤ a + b
  rcases le_or_gt Real.pi (a + b) with hp | hp
  · exact (le_pi x y).trans hp
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have hx : x = z := eq_of_le_zero (show a ≤ 0 by linarith)
    exact (show titsAngle x y = b by rw [hx]).le.trans (le_add_of_nonneg_left ha)
  have hs := Real.sin_pos_of_pos_of_lt_pi h hp
  have hle : Real.sin (a + b) ≤ Real.sin a + Real.sin b := by
    rw [Real.sin_add]
    exact add_le_add (mul_le_of_le_one_right (Real.sin_nonneg_of_nonneg_of_le_pi ha
      (by linarith)) (Real.cos_le_one _)) (mul_le_of_le_one_left
        (Real.sin_nonneg_of_nonneg_of_le_pi hb (by linarith)) (Real.cos_le_one _))
  have hd := hs.trans_le hle
  let q := Real.sin (a + b) / (Real.sin a + Real.sin b)
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hs.le hd.le, (div_le_one hd).mpr hle⟩
  have he : q * (Real.sin a + Real.sin b) = Real.sin (a + b) := div_mul_cancel₀ _ hd.ne'
  refine le_of_chord h.le hp.le fun t => (mul_le_mul_iff_right₀ hd).mp ?_
  have hx := part_bound hcat x z (a := a) rfl hb hp hq he t
  have hy := part_bound hcat y z (a := b) (comm y z) ha (by rwa [add_comm]) hq
    (by rw [add_comm (Real.sin b), add_comm b]; exact he) t
  rw [add_comm (Real.sin b), add_comm b, dist_comm (y t)] at hy
  have htri := mul_le_mul_of_nonneg_right
    (dist_triangle (x t) (z (q * (t : ℝ)).toNNReal) (y t)) hd.le
  linarith only [htri, hx, hy]

/-! ### Midpoints for angular distances below π -/

private noncomputable def ω : Ultrafilter ℕ := Ultrafilter.of atTop

private lemma omega_le : (ω : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

/-- Properness gives a pointwise limit along the same filter for all parameters,
even when the approximants are defined isometrically only on growing intervals. -/
private lemma limit_ray [ProperSpace Y] (f : ℕ → NNReal → Y)
    (h0 : ∀ᶠ n in atTop, f n 0 = o)
    (hd : ∀ s t, ∀ᶠ n in atTop, dist (f n s) (f n t) = |(s : ℝ) - (t : ℝ)|) :
    ∃ x : GeodesicRay o, ∀ t, Tendsto (fun n => f n t) (ω : Filter ℕ) (𝓝 (x t)) := by
  have he (t : NNReal) : ∃ y : Y, Tendsto (fun n => f n t) (ω : Filter ℕ) (𝓝 y) := by
    have hb : ∀ᶠ n in (ω : Filter ℕ), f n t ∈ Metric.closedBall o (t : ℝ) := by
      apply Eventually.filter_mono omega_le
      filter_upwards [h0, hd t 0] with n hn h
      rw [Metric.mem_closedBall, ← hn, h, NNReal.coe_zero, sub_zero,
        abs_of_nonneg (NNReal.coe_nonneg t)]
    obtain ⟨y, _, hy⟩ := (isCompact_closedBall o (t : ℝ)).ultrafilter_le_nhds
      (ω.map (fun n => f n t)) (le_principal_iff.mpr (mem_map.mpr hb))
    exact ⟨y, hy⟩
  choose x hx using he
  refine ⟨⟨x, tendsto_nhds_unique (hx 0) (tendsto_const_nhds.congr'
    ((h0.filter_mono omega_le).mono fun _ h => h.symm)), fun s t => ?_⟩, hx⟩
  exact tendsto_nhds_unique ((hx s).dist (hx t))
    (tendsto_const_nhds.congr' (((hd s t).filter_mono omega_le).mono fun _ h => h.symm))

private lemma limit_segments [ProperSpace Y] {m : ℕ → Y} {γ : ℕ → ℝ → Y}
    (hγ : ∀ n, IsGeodesicSegment o (m n) (γ n))
    (htop : Tendsto (fun n => dist o (m n)) atTop atTop) :
    ∃ x : GeodesicRay o, ∀ t : NNReal, Tendsto (fun n => γ n ((t : ℝ) / dist o (m n)))
      (ω : Filter ℕ) (𝓝 (x t)) := by
  refine limit_ray _ (Eventually.of_forall fun n => by simp [(hγ n).1]) ?_
  intro s t
  filter_upwards [htop.eventually (eventually_gt_atTop 0),
    htop.eventually (eventually_ge_atTop (s : ℝ)),
    htop.eventually (eventually_ge_atTop (t : ℝ))] with n hn hs ht
  rw [(hγ n).2.2 _ ⟨div_nonneg (NNReal.coe_nonneg s) hn.le, (div_le_one hn).mpr hs⟩
    _ ⟨div_nonneg (NNReal.coe_nonneg t) hn.le, (div_le_one hn).mpr ht⟩,
    ← sub_div, abs_div, abs_of_pos hn, div_mul_cancel₀ _ hn.ne']

/-- A ball of radius R sin a about x(R) subtends a half-angle of at most a.
The tangent case has radial distance R cos a. -/
private lemma tangent_bound (hcat : IsCAT0 Y) (x : GeodesicRay o)
    {m : Y} {γ : ℝ → Y} (hγ : IsGeodesicSegment o m γ)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) Real.pi)
    {R : NNReal} (hR : 0 < (R : ℝ)) (hd : 0 < dist o m)
    (hm : dist (x R) m ≤ (R : ℝ) * Real.sin a)
    (t : NNReal) (ht : (t : ℝ) ≤ R) (ht' : (t : ℝ) ≤ dist o m) :
    dist (x t) (γ ((t : ℝ) / dist o m)) ≤ 2 * (t : ℝ) * Real.sin (a / 2) := by
  have hn := NNReal.coe_nonneg t
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ a / 2 by linarith [ha.1])
    (by linarith [ha.2, Real.pi_pos])
  have hu : dist (x R) m ^ 2 ≤ (R : ℝ) ^ 2 + dist o m ^ 2 -
      2 * (R : ℝ) * dist o m * Real.cos a := by
    linear_combination (pow_le_pow_left₀ dist_nonneg hm 2) +
      (R : ℝ) ^ 2 * (Real.sin_sq_add_cos_sq a) +
      (sq_nonneg (dist o m - (R : ℝ) * Real.cos a))
  have h1 : (t : ℝ) / R ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hn hR.le, (div_le_one hR).mpr ht⟩
  have h2 : (t : ℝ) / dist o m ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hn hd.le, (div_le_one hd).mpr ht'⟩
  have hc := hcat.2 _ _ _ _ _ (segment x R) hγ _ h1 _ h2
  rw [div_mul_cancel₀ _ hR.ne', Real.toNNReal_coe, dist_comm o (x R), ray_dist_base] at hc
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  apply hc.trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (mul_nonneg h1.1 h2.1))).trans_eq
  calc
    _ = 2 * (t : ℝ) ^ 2 * (1 - Real.cos a) := by field_simp; ring
    _ = _ := by rw [half_chord]; ring

/-- Segments to the midpoints of increasingly long chords subconverge to
an angular midpoint. The strict angle bound ensures the midpoints escape. -/
theorem midpoint [ProperSpace Y] (hcat : IsCAT0 Y) (x y : GeodesicRay o)
    (hp : titsAngle x y < Real.pi) :
    ∃ z : GeodesicRay o, titsAngle x z = titsAngle x y / 2 ∧
      titsAngle z y = titsAngle x y / 2 := by
  let a := titsAngle x y / 2
  have ha : 0 ≤ a := div_nonneg (nonneg _ _) zero_le_two
  have ha' : a < Real.pi / 2 := by unfold a; linarith
  have haπ : a ≤ Real.pi := by linarith [Real.pi_pos]
  have hs : 0 < 1 - Real.sin a := by
    have hc := Real.cos_pos_of_mem_Ioo (show a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
      from ⟨by linarith [Real.pi_pos], ha'⟩)
    nlinarith [Real.sin_sq_add_cos_sq a]
  let R (n : ℕ) : NNReal := n + 1
  have hr : Tendsto (fun n => (R n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp [R]) tendsto_natCast_atTop_atTop
  have hm (n : ℕ) : ∃ m : Y, dist (x (R n)) m ≤ (R n : ℝ) * Real.sin a ∧
      dist (y (R n)) m ≤ (R n : ℝ) * Real.sin a := by
    obtain ⟨γ, hγ⟩ := hcat.1 (x (R n)) (y (R n))
    have hc : dist (x (R n)) (y (R n)) ≤ 2 * (R n : ℝ) * Real.sin a :=
      dist_rays_le_two_mul_sin_half_titsAngle _ _ _
    have hmid := hγ.2.2 (1 / 2) (by norm_num)
    refine ⟨γ (1 / 2), ?_, ?_⟩
    · have h := hmid 0 (by norm_num)
      rw [hγ.1, dist_comm] at h
      norm_num at h
      linarith
    · have h := hmid 1 (by norm_num)
      rw [hγ.2.1, dist_comm] at h
      norm_num at h
      linarith
  choose m hx hy using hm
  have ht : Tendsto (fun n => dist o (m n)) atTop atTop := by
    apply tendsto_atTop_mono _ (hr.const_mul_atTop hs)
    intro n
    have h := dist_triangle (x (R n)) (m n) o
    rw [ray_dist_base, dist_comm _ o] at h
    linarith only [h, hx n]
  choose γ hγ using fun n => hcat.1 o (m n)
  obtain ⟨z, hz⟩ := limit_segments hγ ht
  have hle (u : GeodesicRay o) (hu : ∀ n, dist (u (R n)) (m n) ≤ (R n : ℝ) * Real.sin a) :
      titsAngle u z ≤ a := by
    apply le_of_chord ha haπ
    intro t
    apply le_of_tendsto (tendsto_const_nhds.dist (hz t))
    apply Eventually.filter_mono omega_le
    filter_upwards [hr.eventually (eventually_gt_atTop 0), ht.eventually (eventually_gt_atTop 0),
      hr.eventually (eventually_ge_atTop (t : ℝ)), ht.eventually (eventually_ge_atTop (t : ℝ))]
      with n hR hd h1 h2
    exact tangent_bound hcat u (hγ n) ⟨ha, haπ⟩ hR hd (hu n) t h1 h2
  have hx' := hle x hx
  have hy' := hle y hy
  rw [comm y] at hy'
  unfold a at hx' hy'
  exact ⟨z, by linarith [triangle hcat x z y], by linarith [triangle hcat x z y]⟩

/-! ### Bisection and passage to a short Tits segment -/

/-- Round down to the previous subdivision point. The one-sided bound from
the initial point keeps the mesh error from doubling across the midpoint. -/
private lemma subdivision [ProperSpace Y] (hcat : IsCAT0 Y) (n : ℕ)
    (x y : GeodesicRay o) {L : ℝ} (hxy : titsAngle x y = L)
    (hL : 0 < L) (hp : L < Real.pi) :
    ∃ f : ℝ → GeodesicRay o, f 0 = x ∧ f L = y ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L, titsAngle x (f t) ≤ t) ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ L →
        titsAngle (f s) (f t) ≤ t - s + L * (1 / 2) ^ n := by
  induction n generalizing x y L with
  | zero =>
    refine ⟨fun t => if t = L then y else x, ite_eq_right hL.ne, ite_eq_left rfl, ?_, ?_⟩
    · intro t ht
      dsimp only
      split
      · subst t; exact hxy.le
      · exact (self x).le.trans ht.1
    · intro s t _ hst ht
      have h : 0 ≤ t - s := sub_nonneg.mpr hst
      simp only [pow_zero, mul_one]
      split
      · next hs =>
          have he : t = L := le_antisymm ht (hs ▸ hst)
          rw [ite_eq_left he, self]
          positivity
      · split
        · exact hxy.le.trans (le_add_of_nonneg_left h)
        · rw [self]; positivity
  | succ n ih =>
    obtain ⟨z, hx, hy⟩ := midpoint hcat x y (hxy.trans_lt hp)
    rw [hxy] at hx hy
    have hm := half_pos hL
    have hm' := (half_lt_self hL).trans hp
    obtain ⟨f, hf0, hf1, hfx, hf⟩ := ih x z hx hm hm'
    obtain ⟨g, _, hg1, hgz, hg⟩ := ih z y hy hm hm'
    refine ⟨fun t => if t ≤ L / 2 then f t else g (t - L / 2),
      (ite_eq_left hm.le).trans hf0, ?_, ?_, ?_⟩
    · dsimp only
      rw [ite_eq_right (half_lt_self hL).not_ge, show L - L / 2 = L / 2 by ring, hg1]
    · intro t ht
      dsimp only
      split
      · next h => exact hfx t ⟨ht.1, h⟩
      · next h =>
          have hg' := hgz (t - L / 2) ⟨by linarith, by linarith [ht.2]⟩
          exact (triangle hcat x z _).trans (by linarith only [hx, hg'])
    · intro s t hs hst ht
      dsimp only
      rw [pow_succ]
      by_cases h : t ≤ L / 2
      · rw [ite_eq_left h, ite_eq_left (hst.trans h)]
        linarith only [hf s t hs hst h]
      rw [ite_eq_right h]
      by_cases h' : s ≤ L / 2
      · rw [ite_eq_left h']
        have hf' := hf s _ hs h' le_rfl
        rw [hf1] at hf'
        have hg' := hgz (t - L / 2) ⟨by linarith, by linarith⟩
        exact (triangle hcat _ z _).trans (by linarith only [hf', hg'])
      · rw [ite_eq_right h']
        have hg' := hg (s - L / 2) (t - L / 2) (by linarith) (by linarith) (by linarith)
        linarith only [hg']

/-- Upper bounds on angular distance pass to pointwise limits of rays. -/
private lemma limit_le {u v : ℕ → GeodesicRay o} {x y : GeodesicRay o}
    (hx : ∀ t, Tendsto (fun n => u n t) (ω : Filter ℕ) (𝓝 (x t)))
    (hy : ∀ t, Tendsto (fun n => v n t) (ω : Filter ℕ) (𝓝 (y t)))
    {d : ℕ → ℝ} {a : ℝ} (hd : Tendsto d atTop (𝓝 a))
    (ha : 0 ≤ a) (hp : a < Real.pi) (h : ∀ n, titsAngle (u n) (v n) ≤ d n) :
    titsAngle x y ≤ a := by
  apply le_of_chord ha hp.le
  intro t
  have hs := ((Real.continuous_sin.tendsto _).comp (hd.div_const 2)).const_mul (2 * (t : ℝ))
  apply le_of_tendsto_of_tendsto ((hx t).dist (hy t)) (hs.mono_left omega_le)
  apply Eventually.filter_mono omega_le
  filter_upwards [hd.eventually (gt_mem_nhds hp)] with n hn
  exact chord_le (h n) hn.le t

private theorem short_arc [ProperSpace Y] (hcat : IsCAT0 Y) (x y : GeodesicRay o)
    {L : ℝ} (hxy : titsAngle x y = L) (hL : 0 < L) (hp : L < Real.pi) :
    ∃ α : ℝ → GeodesicRay o, α 0 = x ∧ α L = y ∧
      ∀ r ∈ Set.Icc (0 : ℝ) L, ∀ s ∈ Set.Icc (0 : ℝ) L,
        titsAngle (α r) (α s) = |r - s| := by
  choose f h0 h1 _ hf using fun n => subdivision hcat n x y hxy hL hp
  have he (r : ℝ) := limit_ray (o := o) (fun n => (f n r).toFun)
    (Eventually.of_forall fun n => (f n r).map_zero')
    (fun s t => Eventually.of_forall fun n => (f n r).dist_eq s t)
  choose α hα using he
  have hα0 : α 0 = x := by
    ext t
    exact tendsto_nhds_unique (hα 0 t) (by simp only [h0]; exact tendsto_const_nhds)
  have hα1 : α L = y := by
    ext t
    exact tendsto_nhds_unique (hα L t) (by simp only [h1]; exact tendsto_const_nhds)
  have hle (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) :
      titsAngle (α s) (α t) ≤ t - s := by
    have hd : Tendsto (fun n : ℕ => t - s + L * (1 / 2) ^ n) atTop (𝓝 (t - s)) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul L).const_add (t - s)
    exact limit_le (u := fun n => f n s) (v := fun n => f n t) (hα s) (hα t)
      hd (sub_nonneg.mpr hst) (by linarith) (fun n => hf n s t hs hst ht)
  have heq (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) :
      titsAngle (α s) (α t) = t - s := by
    have hleft := hle 0 s le_rfl hs (hst.trans ht)
    have hright := hle t L (hs.trans hst) ht le_rfl
    rw [hα0] at hleft
    rw [hα1] at hright
    exact (hle s t hs hst ht).antisymm (by
      linarith only [hxy, hleft, hright, triangle hcat x (α s) y,
        triangle hcat (α s) (α t) y])
  refine ⟨α, hα0, hα1, fun r hr s hs => ?_⟩
  rcases le_total r s with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), heq _ _ hr.1 h hs.2]
  · rw [comm, abs_of_nonneg (sub_nonneg.mpr h), heq _ _ hs.1 h hr.2]

end Angular

/-- Short Tits segments in a proper CAT(0) space, including the constant
segment at angular distance zero (BH99, II.9.21). -/
theorem shortTitsGeodesics [ProperSpace Y] (hcat : IsCAT0 Y) (o : Y) :
    ShortTitsGeodesics o := by
  intro x y hp
  rcases (Angular.nonneg x y).eq_or_lt with h | h
  · have he := Angular.eq_of_le_zero h.ge
    subst y
    refine ⟨fun _ => x, rfl, rfl, fun r hr s hs => ?_⟩
    rw [Angular.self, show r = 0 by linarith [hr.1, hr.2],
      show s = 0 by linarith [hs.1, hs.2], sub_zero, abs_zero]
  · exact Angular.short_arc hcat x y rfl h hp

/-- Angular comparison in the form of `RankTwo.BoundaryGeometry.angular`. -/
theorem angular (hcat : IsCAT0 Y) (o : Y) (x y : GeodesicRay o) :
    (x ≠ y → 0 < titsAngle x y) ∧ titsAngle x y ≤ Real.pi ∧
      ∀ z : GeodesicRay o, titsAngle x y ≤ titsAngle x z + titsAngle y z := by
  refine ⟨fun h => lt_of_not_ge fun he => h (Angular.eq_of_le_zero he),
    Angular.le_pi x y, fun z => ?_⟩
  rw [Angular.comm y z]
  exact Angular.triangle hcat x z y

/-- Rescale to the unit interval for the transverse cone argument. -/
theorem bh99_tits_arc (Y : Type*) [MetricSpace Y] [ProperSpace Y] (hcat : IsCAT0 Y)
    (o : Y) (ξ η : GeodesicRay o) (h : 0 < titsAngle ξ η) (hp : titsAngle ξ η < Real.pi) :
    ∃ γ : Set.Icc (0 : ℝ) 1 → GeodesicRay o, ∀ s t,
      titsAngle (γ s) (γ t) = titsAngle ξ η * |s.val - t.val| := by
  obtain ⟨α, _, _, ha⟩ := shortTitsGeodesics hcat o ξ η hp
  have hm (s : Set.Icc (0 : ℝ) 1) : titsAngle ξ η * s.val ∈ Set.Icc (0 : ℝ) (titsAngle ξ η) :=
    ⟨mul_nonneg h.le s.property.1, mul_le_of_le_one_right h.le s.property.2⟩
  refine ⟨fun s => α (titsAngle ξ η * s.val), fun s t => ?_⟩
  rw [ha _ (hm s) _ (hm t), ← mul_sub, abs_mul, abs_of_pos h]

/-! ### Direction and last exit on a flat half-plane -/

/-- A based ray contained in the half-plane is radial, including at either
horizontal endpoint. Its value at time one determines the unit vector. -/
lemma direction_of_ray_in_halfPlane {D : HalfPlane → Y} (hD : Isometry D)
    (ξ : GeodesicRay (D origin)) (hξ : ∀ t, ξ t ∈ Set.range D) :
    ∃! w : Plane, ‖w‖ = 1 ∧ ∃ hw : 0 ≤ w 1, ∀ t : NNReal,
      ξ t = D ⟨(t : ℝ) • w, by simpa using mul_nonneg t.property hw⟩ := by
  choose p hp using hξ
  have hn (t) : ‖(p t).val‖ = (t : ℝ) := by
    rw [← dist_zero_right]
    change dist (p t) origin = _
    rw [← hD.dist_eq, hp, ray_dist_base]
  have h1 : ‖(p 1).val‖ = 1 := by simpa using hn 1
  refine ⟨(p 1).val, ⟨h1, (p 1).property, fun t => ?_⟩, ?_⟩
  · rw [← hp t]
    apply congrArg D
    apply Subtype.ext
    change (p t).val = (t : ℝ) • (p 1).val
    have hd : dist (p t).val (p 1).val = |(t : ℝ) - 1| := by
      change dist (p t) (p 1) = _
      rw [← hD.dist_eq, hp, hp, ξ.dist_eq, NNReal.coe_one]
    have h := congrArg (fun x : ℝ => x ^ 2) hd
    dsimp only at h
    rw [dist_eq_norm, norm_sub_sq_real, hn, h1, sq_abs] at h
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg t),
      hn, h1]
    linarith only [congrArg (fun x : ℝ => (t : ℝ) * x) h]
  · rintro w ⟨_, hw, he⟩
    have h := congrArg Subtype.val (hD.injective ((he 1).symm.trans (hp 1).symm))
    simpa using h

private lemma eval_le_of_arc {o : Y} {α : ℝ → GeodesicRay o} {L : ℝ}
    (ha : ∀ r ∈ Set.Icc (0 : ℝ) L, ∀ s ∈ Set.Icc (0 : ℝ) L,
      titsAngle (α r) (α s) = |r - s|)
    {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) L) (hs : s ∈ Set.Icc (0 : ℝ) L) (t : NNReal) :
    dist (α r t) (α s t) ≤ (t : ℝ) * |r - s| := by
  apply (dist_rays_le_two_mul_sin_half_titsAngle _ _ _).trans
  rw [ha _ hr _ hs]
  have h := Real.sin_le (show 0 ≤ |r - s| / 2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left h (NNReal.coe_nonneg t)]

/-- Along an angular segment from a ray in a closed set to one leaving it,
there is a last ray contained in the set. -/
private lemma last_time {o : Y} {A : Set Y} (hA : IsClosed A)
    {α : ℝ → GeodesicRay o} {L : ℝ} (hL : 0 ≤ L)
    (ha : ∀ r ∈ Set.Icc (0 : ℝ) L, ∀ s ∈ Set.Icc (0 : ℝ) L,
      titsAngle (α r) (α s) = |r - s|)
    (h0 : ∀ t, α 0 t ∈ A) (hout : ¬ ∀ t, α L t ∈ A) :
    ∃ r ∈ Set.Ico (0 : ℝ) L, (∀ t, α r t ∈ A) ∧
      ∀ s ∈ Set.Ioc r L, ∃ t, α s t ∉ A := by
  let I := Set.Icc (0 : ℝ) L
  let S : Set I := {r | ∀ t, α r.val t ∈ A}
  have hc : IsClosed S := by
    rw [show S = ⋂ t : NNReal, {r : I | α r.val t ∈ A} by ext; simp [S]]
    refine isClosed_iInter fun t => hA.preimage (f := fun r : I => α r.val t) ?_
    exact (LipschitzWith.of_dist_le_mul (K := t) fun r s => by
      rw [Subtype.dist_eq, Real.dist_eq]
      exact eval_le_of_arc ha r.property s.property t).continuous
  obtain ⟨r, hr, hmax⟩ := hc.isCompact.exists_isMaxOn
    ⟨⟨0, le_rfl, hL⟩, h0⟩ continuous_subtype_val.continuousOn
  have hr' : ∀ t, α r.val t ∈ A := hr
  refine ⟨r.val, ⟨r.property.1, lt_of_le_of_ne r.property.2 (fun e => hout (e ▸ hr'))⟩,
    hr', fun s hs => ?_⟩
  exact not_forall.mp fun h => hs.1.not_ge
    (hmax (show (⟨s, r.property.1.trans hs.1.le, hs.2⟩ : I) ∈ S from h))

/-- The last point on the semicircle is either horizontal or a branch direction.
The distance estimate is in the Euclidean plane of directions. -/
lemma exit_direction (hcat : IsCAT0 Y) {D : HalfPlane → Y} (hD : Isometry D)
    {v : Plane} (hp : 0 ≤ v 1) {α : ℝ → GeodesicRay (D origin)}
    {L : ℝ} (hL : L ∈ Set.Icc (0 : ℝ) Real.pi)
    (ha : ∀ r ∈ Set.Icc (0 : ℝ) L, ∀ s ∈ Set.Icc (0 : ℝ) L,
      titsAngle (α r) (α s) = |r - s|)
    (h0 : ∀ t : NNReal, α 0 t = D ⟨(t : ℝ) • v, by simpa using mul_nonneg t.property hp⟩)
    (hout : ¬ ∀ t, α L t ∈ Set.range D) :
    ∃ w : Plane, ‖w‖ = 1 ∧ dist w v < L ∧ (w 1 = 0 ∨ w ∈ branchDirections D) := by
  obtain ⟨r, hr, hin, hex⟩ := last_time (isClosedConvex_range_halfPlane hcat hD).1 hL.1
    ha (fun t => ⟨_, (h0 t).symm⟩) hout
  obtain ⟨w, ⟨hw, hw', hwα⟩, _⟩ := direction_of_ray_in_halfPlane hD (α r) hin
  refine ⟨w, hw, ?_, ?_⟩
  · have hd := eval_le_of_arc ha ⟨hr.1, hr.2.le⟩ ⟨le_rfl, hL.1⟩ 1
    rw [hwα, h0, hD.dist_eq, Subtype.dist_eq, sub_zero, abs_of_nonneg hr.1] at hd
    simp only [NNReal.coe_one, one_smul, one_mul] at hd
    exact hd.trans_lt hr.2
  · rcases hw'.eq_or_lt with h | h
    · exact Or.inl h.symm
    right
    have hshift (s) (hs : s ∈ Set.Icc (0 : ℝ) (L - r)) : r + s ∈ Set.Icc (0 : ℝ) L :=
      ⟨add_nonneg hr.1 hs.1, by linarith only [hs.2]⟩
    refine ⟨hw, h, L - r, fun s => α (r + s), sub_pos.mpr hr.2,
      (sub_le_self _ hr.1).trans hL.2, ?_, ?_, ?_⟩
    · simpa only [add_zero] using hwα
    · intro s hs t ht
      rw [ha _ (hshift s hs) _ (hshift t ht), add_sub_add_left_eq_sub]
    · intro s hs
      exact hex _ ⟨lt_add_of_pos_right _ hs.1, by linarith only [hs.2]⟩

end CarrierPeriod

open CarrierPeriod

/-- Lemma 5.2, regularity on the open ideal semicircle. Once short Tits
geodesics are available, finiteness suffices without any action hypothesis. -/
theorem lemma_5_2_regular_of_short_geodesics (hcat : IsCAT0 Y)
    {D : HalfPlane → Y} (hD : Isometry D) (hfin : (branchDirections D).Finite)
    (hshort : ShortTitsGeodesics (D origin))
    {v : Plane} (_hv : ‖v‖ = 1) (hp : 0 < v 1) (hreg : v ∉ branchDirections D)
    (ξ : GeodesicRay (D origin))
    (hξ : ∀ t : NNReal, ξ t = D ⟨(t : ℝ) • v, by simpa using mul_nonneg t.property hp.le⟩) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : GeodesicRay (D origin), titsAngle ξ η < δ →
      ∀ t, η t ∈ Set.range D := by
  have hop : IsOpen {w : Plane | 0 < w 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hop.inter hfin.isClosed.isOpen_compl)
    v ⟨hp, hreg⟩
  refine ⟨min δ Real.pi, lt_min hδ Real.pi_pos, fun η hη => ?_⟩
  obtain ⟨hlt, hπ⟩ := lt_min_iff.mp hη
  obtain ⟨α, h0, hL, ha⟩ := hshort ξ η hπ
  have hn := Angular.nonneg ξ η
  by_contra hout
  obtain ⟨w, _, hw, hw'⟩ := exit_direction hcat hD hp.le ⟨hn, hπ.le⟩ ha
    (by rw [h0]; exact hξ) (by rw [hL]; exact hout)
  obtain ⟨hpos, hnb⟩ := hball (Metric.mem_ball.mpr (hw.trans hlt))
  exact hw'.elim (ne_of_gt hpos) hnb

/-- Lemma 5.2, regular-neighborhood clause. -/
theorem lemma_5_2_regular [ProperSpace Y] (hcat : IsCAT0 Y)
    {D : HalfPlane → Y} (hD : Isometry D) (hfin : (branchDirections D).Finite)
    {v : Plane} (hv : ‖v‖ = 1) (hp : 0 < v 1) (hreg : v ∉ branchDirections D)
    (ξ : GeodesicRay (D origin))
    (hξ : ∀ t : NNReal, ξ t = D ⟨(t : ℝ) • v, by simpa using mul_nonneg t.property hp.le⟩) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : GeodesicRay (D origin), titsAngle ξ η < δ →
      ∀ t, η t ∈ Set.range D :=
  lemma_5_2_regular_of_short_geodesics hcat hD hfin (shortTitsGeodesics hcat _) hv hp hreg ξ hξ

theorem RankTwo.BoundaryGeometry.angular {X : Type*} [MetricSpace X]
    (geo : RankTwo.BoundaryGeometry X) (o : X) (x y : GeodesicRay o) :
    (x ≠ y → 0 < titsAngle x y) ∧ titsAngle x y ≤ Real.pi ∧
      ∀ z : GeodesicRay o, titsAngle x y ≤ titsAngle x z + titsAngle y z :=
  CarrierPeriod.angular geo.cat o x y

end StrongTitsCAT0
