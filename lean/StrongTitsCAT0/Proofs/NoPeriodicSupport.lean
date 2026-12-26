-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Proofs.MetricGraph
public import StrongTitsCAT0.Proofs.Regular

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A support containing an ideal semicircle branches in every interior direction

We prove the change-of-basepoint and ideal-boundary facts directly from
CAT(0) comparison and the ray results imported by `MetricGraph`. In polar
coordinates the ideal boundary of a half-plane is a unit-speed semicircle.
A common antipode for a countable dense subset is antipodal to the entire
semicircle by the angular triangle inequality. At time r > 0 along an arc
to that antipode the remaining angle is π - r, so the arc has left the
semicircle. This proves `no_periodic_support` using only `BoundaryGeometry.angular`
from the supplied boundary geometry.
-/

@[expose] public section

namespace StrongTitsCAT0.RankTwo

open CarrierPeriod

variable {Y : Type*} [MetricSpace Y] {o p : Y}

namespace HalfPlaneBoundary

/-! ## Changing basepoint -/

private lemma ray_segment (x : GeodesicRay o) (T : NNReal) :
    IsGeodesicSegment o (x T) (fun u => x (u * (T : ℝ)).toNNReal) := by
  refine ⟨by simp [x.map_zero'], by simp, fun s hs t ht => ?_⟩
  change dist (x (s * (T : ℝ)).toNNReal) (x (t * (T : ℝ)).toNNReal) = |s - t| * dist o (x T)
  rw [x.dist_eq, dist_comm o, ray_dist_base,
    Real.coe_toNNReal _ (mul_nonneg hs.1 T.coe_nonneg),
    Real.coe_toNNReal _ (mul_nonneg ht.1 T.coe_nonneg), ← sub_mul, abs_mul,
    abs_of_nonneg T.coe_nonneg]

/-- A one-sided bound on distances at equal times gives the same bound on
angles with the additive error removed. Stretch each chord to a radius
where the error divided by twice the radius is small. -/
private lemma angle_le_of_bounded_error (hY : IsCAT0 Y)
    (x y : GeodesicRay o) (a b : GeodesicRay p) (B : ℝ)
    (hB : ∀ t, dist (x t) (y t) ≤ dist (a t) (b t) + B) :
    titsAngle x y ≤ titsAngle a b := by
  let chord {q : Y} (u v : GeodesicRay q) (t : Set.Ioi (0 : ℝ)) :=
    dist (u ⟨t.1, t.2.le⟩) (v ⟨t.1, t.2.le⟩) / (2 * t.1)
  have hbdd : BddAbove (Set.range (chord a b)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (chordal_ratio_mem_Icc a b t).2
  unfold titsAngle
  refine mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin ?_) (by norm_num)
  change (⨆ s, chord x y s) ≤ ⨆ t, chord a b t
  refine ciSup_le fun s => le_of_forall_pos_le_add fun ε hε => ?_
  let T := max s.1 (B / (2 * ε))
  have hs : 0 < s.1 := s.2
  have hsT : s.1 ≤ T := le_max_left _ _
  have hT : 0 < T := hs.trans_le hsT
  let R : NNReal := ⟨T, hT.le⟩
  have hu : s.1 / T ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.le hT.le, (div_le_one hT).mpr hsT⟩
  have hconv := dist_geodesic_le_of_same_origin hY (ray_segment x R) (ray_segment y R) hu
  have ht : (s.1 / T * (R : ℝ)).toNNReal = ⟨s.1, hs.le⟩ := by
    change (s.1 / T * T).toNNReal = _
    rw [div_mul_cancel₀ _ hT.ne']
    exact NNReal.eq (Real.coe_toNNReal _ hs.le)
  rw [ht] at hconv
  have herr : B / (2 * T) ≤ ε := by
    have h := (div_le_iff₀ (by positivity : 0 < 2 * ε)).mp
      (show B / (2 * ε) ≤ T from le_max_right _ _)
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc
    chord x y s ≤ (s.1 / T * dist (x R) (y R)) / (2 * s.1) :=
      div_le_div_of_nonneg_right hconv (by positivity)
    _ = dist (x R) (y R) / (2 * T) := by field_simp
    _ ≤ (dist (a R) (b R) + B) / (2 * T) :=
      div_le_div_of_nonneg_right (hB R) (by positivity)
    _ ≤ (⨆ t, chord a b t) + ε := by
      rw [add_div]
      exact add_le_add (le_ciSup hbdd ⟨T, hT⟩) herr

/-- Based rays at bounded distance represent the same ideal points and
have the same angular distance, even when the two bases differ. -/
theorem angle_eq_of_asymptotic (hY : IsCAT0 Y)
    {x y : GeodesicRay o} {a b : GeodesicRay p}
    {C E : ℝ} (hx : ∀ t, dist (x t) (a t) ≤ C) (hy : ∀ t, dist (y t) (b t) ≤ E) :
    titsAngle x y = titsAngle a b := by
  apply le_antisymm
  · refine angle_le_of_bounded_error hY x y a b (C + E) fun t => ?_
    have h := dist_triangle (a t) (b t) (y t)
    rw [dist_comm (b t) (y t)] at h
    linarith [dist_triangle (x t) (a t) (y t), hx t, hy t]
  · refine angle_le_of_bounded_error hY a b x y (C + E) fun t => ?_
    have h := dist_triangle (a t) (x t) (b t)
    rw [dist_comm (a t) (x t)] at h
    linarith [dist_triangle (x t) (y t) (b t), hx t, hy t]

/-- Change of basepoint preserves angles and moves each ray at most the
distance between the two basepoints. -/
theorem exists_rebase [ProperSpace Y] (hY : IsCAT0 Y) (p o : Y) :
    ∃ e : GeodesicRay p ≃ GeodesicRay o,
      (∀ x t, dist (e x t) (x t) ≤ dist o p) ∧
      ∀ x y, titsAngle (e x) (e y) = titsAngle x y := by
  have rebase (u v : Y) (x : GeodesicRay u) :
      ∃ y : GeodesicRay v, ∀ t, dist (y t) (x t) ≤ dist v u := by
    obtain ⟨y, _, _, _, _, hy, _⟩ := exists_ray_from_asymptotic hY v x
    exact ⟨y, hy⟩
  choose f hf using rebase p o
  choose g hg using rebase o p
  have left : Function.LeftInverse g f := by
    intro x
    exact geodesicRay_eq_of_bounded_dist hY ⟨dist p o + dist o p, fun t =>
      (dist_triangle _ (f x t) _).trans (add_le_add (hg _ t) (hf _ t))⟩
  have right : Function.RightInverse g f := by
    intro x
    exact geodesicRay_eq_of_bounded_dist hY ⟨dist o p + dist p o, fun t =>
      (dist_triangle _ (g x t) _).trans (add_le_add (hf _ t) (hg _ t))⟩
  exact ⟨⟨f, g, left, right⟩, hf, fun x y => angle_eq_of_asymptotic hY (hf x) (hf y)⟩

/-! ## The ideal boundary of an embedded half-plane -/

variable {D : HalfPlane → Y}

private noncomputable def scale (w : HalfPlane) (r : NNReal) : HalfPlane :=
  ⟨(r : ℝ) • w.val, by simpa using mul_nonneg r.property w.property⟩

private lemma dist_scale (w : HalfPlane) (s t : NNReal) :
    dist (scale w s) (scale w t) = |(s : ℝ) - (t : ℝ)| * ‖w.val‖ := by
  change dist ((s : ℝ) • w.val) ((t : ℝ) • w.val) = _
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]

private lemma radial_segment (hD : Isometry D) (w : HalfPlane) :
    IsGeodesicSegment (D origin) (D w) (fun u : ℝ => D (scale w u.toNNReal)) := by
  refine ⟨?_, ?_, fun s hs t ht => ?_⟩
  · exact congrArg D (Subtype.ext (by simp [scale, origin]))
  · exact congrArg D (Subtype.ext (by simp [scale]))
  · dsimp only
    rw [hD.dist_eq, hD.dist_eq, dist_scale, Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ ht.1]
    change _ = _ * dist (0 : Plane) w.val
    rw [dist_zero_left]

/-- For a ray based at the half-plane origin, bounded distance from the
image is equivalent to containment. Contract a uniformly close comparison
point back along a radial segment, then use closedness of the image. -/
theorem mem_ideal_iff (hY : IsCAT0 Y) (hD : Isometry D) (x : GeodesicRay (D origin)) :
    x ∈ ideal (D origin) (Set.range D) ↔ ∀ t, x t ∈ Set.range D := by
  refine ⟨?_, fun h => ⟨0, fun t => ⟨x t, h t, by simp⟩⟩⟩
  rintro ⟨C, hC⟩ t
  have hclosed : IsClosed {z : Plane | 0 ≤ z 1} :=
    isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  let : CompleteSpace HalfPlane := hclosed.completeSpace_coe
  rw [← hD.isClosedEmbedding.isClosed_range.closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  let T := max (t : ℝ) ((t : ℝ) * C / ε) + 1
  have ht : (t : ℝ) < T := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hT : 0 < T := t.property.trans_lt ht
  let R : NNReal := ⟨T, hT.le⟩
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hC R
  have hu : (t : ℝ) / T ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg t.property hT.le, (div_le_one hT).mpr ht.le⟩
  have h := dist_geodesic_le_of_same_origin hY (ray_segment x R) (radial_segment hD w) hu
  have he : ((t : ℝ) / T * (R : ℝ)).toNNReal = t := by
    change ((t : ℝ) / T * T).toNNReal = t
    rw [div_mul_cancel₀ _ hT.ne', Real.toNNReal_coe]
  rw [he] at h
  refine ⟨_, Set.mem_range_self _, (h.trans (mul_le_mul_of_nonneg_left hw hu.1)).trans_lt ?_⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ hT, mul_comm ε]
  exact (div_lt_iff₀ hε).mp (lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one)

/-- The ideal-boundary definition is invariant under rebasing. -/
theorem mem_ideal_rebase_iff {x : GeodesicRay p} {y : GeodesicRay o}
    {B : ℝ} (h : ∀ t, dist (y t) (x t) ≤ B) (A : Set Y) :
    y ∈ ideal o A ↔ x ∈ ideal p A := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨B + C, fun t => ?_⟩
    obtain ⟨w, hw, hd⟩ := hC t
    exact ⟨w, hw, (dist_triangle _ (y t) _).trans
      (add_le_add (by rw [dist_comm]; exact h t) hd)⟩
  · rintro ⟨C, hC⟩
    refine ⟨B + C, fun t => ?_⟩
    obtain ⟨w, hw, hd⟩ := hC t
    exact ⟨w, hw, (dist_triangle _ (x t) _).trans (add_le_add (h t) hd)⟩

/-- A unit vector in the closed upper semicircle gives a ray by ordinary
scalar multiplication in the Euclidean model. -/
private noncomputable def radialRay (hD : Isometry D) (w : HalfPlane) (hw : ‖w.val‖ = 1) :
    GeodesicRay (D origin) where
  toFun t := D (scale w t)
  map_zero' := congrArg D (Subtype.ext (by simp [scale, origin]))
  dist_eq s t := by rw [hD.dist_eq, dist_scale, hw, mul_one]

/-- A ray inside the half-plane is determined by its value at time one.
The equality case here is just the Euclidean law of cosines. -/
private lemma exists_radial (hD : Isometry D) (x : GeodesicRay (D origin))
    (hx : ∀ t, x t ∈ Set.range D) :
    ∃ (w : HalfPlane) (hw : ‖w.val‖ = 1), radialRay hD w hw = x := by
  choose u hu using hx
  have hn (t : NNReal) : ‖(u t).val‖ = (t : ℝ) := by
    have h := hD.dist_eq (u t) origin
    rw [hu, ray_dist_base] at h
    change (t : ℝ) = dist (u t).val (0 : Plane) at h
    simpa using h.symm
  have h1 : ‖(u 1).val‖ = 1 := by simpa using hn 1
  refine ⟨u 1, h1, ?_⟩
  ext t
  change D (scale (u 1) t) = x t
  rw [← hu t]
  refine congrArg D (Subtype.ext ?_)
  change (t : ℝ) • (u 1).val = (u t).val
  have hd : dist (u t).val (u 1).val = |(t : ℝ) - 1| := by
    rw [← Subtype.dist_eq, ← hD.dist_eq, hu, hu, x.dist_eq, NNReal.coe_one]
  rw [dist_eq_norm] at hd
  have hip : inner ℝ (u t).val (u 1).val = (t : ℝ) := by
    have h := norm_sub_sq_real (u t).val (u 1).val
    rw [hd, sq_abs, hn, h1] at h
    linarith
  symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real, real_inner_smul_right, hip, hn, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg t.coe_nonneg, h1]
  ring

private lemma radial_angle (hD : Isometry D) (u v : HalfPlane)
    (hu : ‖u.val‖ = 1) (hv : ‖v.val‖ = 1) :
    titsAngle (radialRay hD u hu) (radialRay hD v hv) =
      2 * Real.arcsin (‖u.val - v.val‖ / 2) := by
  have ratio (t : Set.Ioi (0 : ℝ)) :
      dist (radialRay hD u hu ⟨t.1, t.2.le⟩) (radialRay hD v hv ⟨t.1, t.2.le⟩) /
        (2 * t.1) = ‖u.val - v.val‖ / 2 := by
    have ht : 0 < t.1 := t.2
    change dist (D _) (D _) / _ = _
    rw [hD.dist_eq]
    change dist (t.val • u.val) (t.val • v.val) / _ = _
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    field_simp
  unfold titsAngle
  simp_rw [ratio, ciSup_const]

/-! ## Angular parametrization -/

private noncomputable def polar (s : ℝ) : Plane := xy (Real.cos s) (Real.sin s)

private lemma norm_sq_plane (v : Plane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [sq_abs]

private lemma norm_polar (s : ℝ) : ‖polar s‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_plane]
  simp [polar, xy]

private noncomputable def direction (s : Set.Icc (0 : ℝ) Real.pi) : HalfPlane :=
  ⟨polar s, by simpa [polar, xy] using Real.sin_nonneg_of_mem_Icc s.property⟩

private lemma exists_direction (w : HalfPlane) (hw : ‖w.val‖ = 1) :
    ∃ s : Set.Icc (0 : ℝ) Real.pi, direction s = w := by
  have hs := norm_sq_plane w.val
  rw [hw] at hs
  have hcos : Real.cos (Real.arccos (w.val 0)) = w.val 0 :=
    Real.cos_arccos (by nlinarith [sq_nonneg (w.val 1)]) (by nlinarith [sq_nonneg (w.val 1)])
  have hsin : Real.sin (Real.arccos (w.val 0)) = w.val 1 := by
    rw [Real.sin_arccos, show 1 - w.val 0 ^ 2 = w.val 1 ^ 2 by linarith,
      Real.sqrt_sq w.property]
  refine ⟨⟨Real.arccos (w.val 0), Real.arccos_nonneg _, Real.arccos_le_pi _⟩,
    Subtype.ext ?_⟩
  change xy (Real.cos (Real.arccos (w.val 0))) (Real.sin (Real.arccos (w.val 0))) = w.val
  rw [hcos, hsin]
  ext i
  fin_cases i <;> simp [xy]

private lemma polar_chord (s t : Set.Icc (0 : ℝ) Real.pi) :
    2 * Real.arcsin (‖polar s - polar t‖ / 2) = |s.val - t.val| := by
  let a := |s.val - t.val| / 2
  have ha : 0 ≤ a := by unfold a; positivity
  have hab : a ≤ Real.pi / 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    exact abs_le.mpr ⟨by linarith [s.property.1, t.property.2],
      by linarith [s.property.2, t.property.1]⟩
  have hh := Real.sin_nonneg_of_mem_Icc (show a ∈ Set.Icc 0 Real.pi from
    ⟨ha, by linarith [Real.pi_pos]⟩)
  have hc := Real.cos_two_mul' a
  rw [show 2 * a = |s.val - t.val| by unfold a; ring, Real.cos_abs, Real.cos_sub] at hc
  have hchord : ‖polar s - polar t‖ = 2 * Real.sin a := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_sq_plane]
    simp only [PiLp.sub_apply]
    change (Real.cos s - Real.cos t) ^ 2 + (Real.sin s - Real.sin t) ^ 2 = _
    linarith [Real.cos_sq_add_sin_sq s, Real.cos_sq_add_sin_sq t, Real.cos_sq_add_sin_sq a]
  rw [hchord, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.arcsin_sin (by linarith [Real.pi_pos]) hab]
  unfold a
  ring

/-- The whole ideal boundary of an isometrically embedded half-plane,
viewed from any basepoint, has a unit-speed angular parametrization. -/
theorem exists_semicircle [ProperSpace Y] (hY : IsCAT0 Y) (o : Y) (hD : Isometry D) :
    ∃ σ : Set.Icc (0 : ℝ) Real.pi → GeodesicRay o,
      Set.range σ = ideal o (Set.range D) ∧
      ∀ s t, titsAngle (σ s) (σ t) = dist s t := by
  obtain ⟨e, he, hang⟩ := exists_rebase hY (D origin) o
  have hn (s : Set.Icc (0 : ℝ) Real.pi) : ‖(direction s).val‖ = 1 := norm_polar s
  let r (s : Set.Icc (0 : ℝ) Real.pi) := radialRay hD (direction s) (hn s)
  refine ⟨fun s => e (r s), ?_, fun s t => ?_⟩
  · ext x
    constructor
    · rintro ⟨s, rfl⟩
      rw [mem_ideal_rebase_iff (he (r s)), mem_ideal_iff hY hD]
      exact fun t => Set.mem_range_self (scale (direction s) t)
    · intro hx
      have hm : e.symm x ∈ ideal (D origin) (Set.range D) :=
        (mem_ideal_rebase_iff (he (e.symm x)) _).mp (by simpa using hx)
      obtain ⟨w, hw, hwx⟩ := exists_radial hD _ ((mem_ideal_iff hY hD _).mp hm)
      obtain ⟨s, rfl⟩ := exists_direction w hw
      refine ⟨s, ?_⟩
      exact (congrArg e hwx).trans (e.apply_symm_apply x)
  · dsimp only [r]
    rw [hang, radial_angle, Subtype.dist_eq, Real.dist_eq]
    exact polar_chord s t

/-! ## The common antipode and the arcs leaving the semicircle -/

/-- If every countable subset of the support has a common antipode, the
same holds for any subset parametrized isometrically in the angular metric
by a separable space. -/
theorem common_antipode_of_separable (geo : BoundaryGeometry Y) (S : Set (GeodesicRay o))
    (antipodes : ∀ D' : Set (GeodesicRay o), D' ⊆ S → D'.Countable →
      ∃ z ∈ S, ∀ x ∈ D', titsAngle x z = Real.pi)
    {K : Type*} [PseudoMetricSpace K] [TopologicalSpace.SeparableSpace K]
    (f : K → GeodesicRay o) (hf : ∀ s t, titsAngle (f s) (f t) = dist s t)
    (hsub : Set.range f ⊆ S) :
    ∃ z ∈ S, ∀ x ∈ Set.range f, titsAngle x z = Real.pi := by
  obtain ⟨A, hA, hd⟩ := TopologicalSpace.exists_countable_dense K
  obtain ⟨z, hz, hπ⟩ :=
    antipodes (f '' A) ((Set.image_subset_range f A).trans hsub) (hA.image f)
  refine ⟨z, hz, ?_⟩
  rintro _ ⟨t, rfl⟩
  refine le_antisymm (geo.angular o (f t) z).2.1 (le_of_not_gt fun hlt => ?_)
  obtain ⟨s, hs, hsA⟩ := Metric.dense_iff.mp hd t _ (sub_pos.mpr hlt)
  have hdist := Metric.mem_ball.mp hs
  have tri := (geo.angular o (f s) z).2.2 (f t)
  have hsymm : titsAngle z (f t) = titsAngle (f t) z := by
    unfold titsAngle
    congr 2
    exact congrArg iSup (funext fun t => by rw [dist_comm])
  rw [hπ _ ⟨s, hsA, rfl⟩, hf, hsymm] at tri
  linarith

/-- For a common antipode of the ideal semicircle, an arc to it starting
anywhere on the semicircle can meet the semicircle only at time zero.
Rebase these arcs to witness branching in every interior direction. -/
theorem branchDirections_eq_of_antipode [ProperSpace Y] (hY : IsCAT0 Y) (hD : Isometry D)
    (z : GeodesicRay o) (hπ : ∀ x ∈ ideal o (Set.range D), titsAngle x z = Real.pi)
    (arc : ∀ x ∈ ideal o (Set.range D),
      ∃ α : ℝ → GeodesicRay o, α 0 = x ∧ α Real.pi = z ∧
        ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
          titsAngle (α s) (α t) = |s - t|) :
    branchDirections D = {v : Plane | ‖v‖ = 1 ∧ 0 < v 1} := by
  obtain ⟨e, he, hang⟩ := exists_rebase hY (D origin) o
  ext v
  constructor
  · rintro ⟨hv, hp, _⟩
    exact ⟨hv, hp⟩
  rintro ⟨hv, hp⟩
  let w : HalfPlane := ⟨v, hp.le⟩
  let x := radialRay hD w hv
  have hx : e x ∈ ideal o (Set.range D) := by
    rw [mem_ideal_rebase_iff (he x), mem_ideal_iff hY hD]
    exact fun t => Set.mem_range_self (scale w t)
  obtain ⟨α, h0, hend, hunit⟩ := arc _ hx
  refine ⟨hv, hp, Real.pi, fun t => e.symm (α t), Real.pi_pos, le_rfl, ?_, ?_, ?_⟩
  · intro t
    change e.symm (α 0) t = x t
    rw [h0, e.symm_apply_apply]
  · intro s hs t ht
    rw [← hang, e.apply_symm_apply, e.apply_symm_apply, hunit s hs t ht]
  · intro r hr
    by_contra h
    push Not at h
    have hm : α r ∈ ideal o (Set.range D) := by
      have hm' := (mem_ideal_iff hY hD (e.symm (α r))).mpr h
      rw [← mem_ideal_rebase_iff (he (e.symm (α r))), e.apply_symm_apply] at hm'
      exact hm'
    have hd := hunit r ⟨hr.1.le, hr.2⟩ Real.pi ⟨Real.pi_pos.le, le_rfl⟩
    rw [hend, hπ _ hm, abs_of_nonpos (sub_nonpos.mpr hr.2)] at hd
    linarith [hr.1]

/-- The open unit semicircle is infinite, by injectivity of its horizontal
coordinate in the angular parametrization. -/
theorem infinite_interior : {v : Plane | ‖v‖ = 1 ∧ 0 < v 1}.Infinite := by
  have hinj : Set.InjOn polar (Set.Ioo (0 : ℝ) Real.pi) := by
    intro s hs t ht he
    apply Real.strictAntiOn_cos.injOn ⟨hs.1.le, hs.2.le⟩ ⟨ht.1.le, ht.2.le⟩
    simpa [polar, xy] using congrArg (fun v : Plane => v 0) he
  refine ((Set.Ioo_infinite Real.pi_pos).image hinj).mono ?_
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨norm_polar s, ?_⟩
  simpa [polar, xy] using Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2

end HalfPlaneBoundary

/-- A support with arcs between antipodes and simultaneous antipodes for
countable subsets excludes the ideal boundary of any half-plane with
finitely many branch directions. Periodicity itself is unnecessary. -/
theorem no_periodic_support [ProperSpace Y]
    (hY : IsCAT0 Y) (o : Y) (geo : BoundaryGeometry Y) (S : Set (GeodesicRay o))
    (arcs : ∀ x ∈ S, ∀ y ∈ S, titsAngle x y = Real.pi →
      ∃ α : ℝ → GeodesicRay o, α 0 = x ∧ α Real.pi = y ∧
        (∀ t ∈ Set.Icc (0 : ℝ) Real.pi, α t ∈ S) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
          titsAngle (α s) (α t) = |s - t|)
    (antipodes : ∀ D' : Set (GeodesicRay o), D' ⊆ S → D'.Countable →
      ∃ z ∈ S, ∀ x ∈ D', titsAngle x z = Real.pi)
    (D : HalfPlane → Y) (hD : Isometry D) (hfin : (branchDirections D).Finite)
    (hsub : ideal o (Set.range D) ⊆ S) : False := by
  obtain ⟨σ, hσ, hdist⟩ := HalfPlaneBoundary.exists_semicircle hY o hD
  obtain ⟨z, hz, hπ⟩ := HalfPlaneBoundary.common_antipode_of_separable geo S antipodes σ hdist
    (by rw [hσ]; exact hsub)
  rw [hσ] at hπ
  have hbranch := HalfPlaneBoundary.branchDirections_eq_of_antipode hY hD z hπ fun x hx => by
    obtain ⟨α, h0, hend, _, hunit⟩ := arcs x (hsub hx) z hz (hπ x hx)
    exact ⟨α, h0, hend, hunit⟩
  rw [hbranch] at hfin
  exact HalfPlaneBoundary.infinite_interior hfin

end StrongTitsCAT0.RankTwo
