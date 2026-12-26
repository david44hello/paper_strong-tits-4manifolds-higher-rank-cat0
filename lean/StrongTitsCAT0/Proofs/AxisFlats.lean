-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Proofs.Meridians

/-!
# Flats from equatorial directions of an axis

The geometric construction in STA26, Proposition 2.17. We prove the parallel-set
splitting, identify the vertical rays and construct the flats, keeping the
basepoint of the boundary arbitrary. The two final theorems take the splitting
as a reusable input, discharged by `AxisFlatInputs.proved Y` in this file.
-/

@[expose] public section

namespace StrongTitsCAT0.RankTwo

open CarrierPeriod

universe u

variable {Y : Type u} [MetricSpace Y] {o : Y}

/-- Product coordinates with the Euclidean product metric. -/
def AxisProduct {T : Type u} [MetricSpace T] (P : ℝ → T → Y) : Prop :=
  ∀ s t a b, dist (P s a) (P t b) ^ 2 = (s - t) ^ 2 + dist a b ^ 2

/-- The product contains the origin of each parametrized parallel line. -/
def CoversParallels {T : Type u} (P : ℝ → T → Y) (c : ℝ → Y) : Prop :=
  ∀ l : ℝ → Y, IsGeodesicLine l → (∃ B : ℝ, ∀ t, dist (l t) (c t) ≤ B) →
    ∃ s u, P s u = l 0

/-- Parallel-set splitting (BH99 II.2.14), proved below in
`AxisFlatInputs.proved`. No boundary data or equivariance is required. -/
structure AxisFlatInputs (Y : Type u) [MetricSpace Y] : Prop where
  parallel : ∀ [ProperSpace Y], IsCAT0 Y → ∀ c : ℝ → Y, IsGeodesicLine c →
    ∃ (T : Type u) (_ : MetricSpace T) (_ : ProperSpace T) (b : T) (P : ℝ → T → Y),
      IsCAT0 T ∧ AxisProduct P ∧ (∀ t, P t b = c t) ∧ CoversParallels P c

private theorem plane_sq (v w : Plane) :
    dist v w ^ 2 = (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_two, Real.dist_eq]

private theorem dist_eq_of_sq {x y : Y} {a : ℝ} (ha : 0 ≤ a)
    (he : dist x y ^ 2 = a ^ 2) : dist x y = a := by
  nlinarith [dist_nonneg (x := x) (y := y)]

namespace AxisFlats

open Filter Topology

/-! ### Rays and angular coordinates -/

private theorem ray_segment {a : Y} (x : GeodesicRay a) (T : NNReal) :
    IsGeodesicSegment a (x T) (fun u => x (u * (T : ℝ)).toNNReal) := by
  refine ⟨by simp [x.map_zero'], by simp, fun s hs u hu => ?_⟩
  erw [dist_comm a, ray_dist_base, x.dist_eq, Real.coe_toNNReal _ (mul_nonneg hs.1 T.2),
    Real.coe_toNNReal _ (mul_nonneg hu.1 T.2), ← sub_mul, abs_mul, abs_of_nonneg T.2]
  rfl

private theorem rays_convex {a b : Y} (hY : IsCAT0 Y)
    (x : GeodesicRay a) (y : GeodesicRay b) {t T : NNReal}
    (ht : (t : ℝ) ≤ T) (hT : 0 < (T : ℝ)) :
    dist (x t) (y t) ≤ (1 - (t : ℝ) / T) * dist a b +
      (t : ℝ) / T * dist (x T) (y T) := by
  have h := dist_geodesic_convex hY (ray_segment x T) (ray_segment y T)
    (t := (t : ℝ) / T) ⟨div_nonneg t.2 hT.le, (div_le_one hT).mpr ht⟩
  rwa [div_mul_cancel₀ _ hT.ne', Real.toNNReal_coe] at h

/-- Uniform bounded error in the distance between two rays disappears upon
rescaling towards their common origin. -/
private theorem remove_error (hY : IsCAT0 Y) (x y : GeodesicRay o) (m B : ℝ)
    (h : ∀ T : NNReal, dist (x T) (y T) ≤ T * m + B) (t : NNReal) :
    dist (x t) (y t) ≤ t * m := by
  have hlim : Tendsto (fun n : ℕ => (t : ℝ) * m + (t : ℝ) * B / (n : ℝ))
      atTop (𝓝 ((t : ℝ) * m)) := by
    have hz : Tendsto (fun n : ℕ => (t : ℝ) * B / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add hz
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (t : ℝ))]
    with n hn
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt t.2 hn
  let T : NNReal := ⟨n, hn'.le⟩
  have hv := rays_convex hY x y (T := T) (t := t) hn.le hn'
  rw [dist_self, mul_zero, zero_add] at hv
  refine hv.trans ((mul_le_mul_of_nonneg_left (h T) (div_nonneg t.2 hn'.le)).trans_eq ?_)
  change (t : ℝ) / n * ((n : ℝ) * m + B) = _
  field_simp

private theorem angle_le_rebased (hY : IsCAT0 Y) {x y : GeodesicRay o}
    {a : Y} {r s : GeodesicRay a}
    (hx : ∃ A : ℝ, ∀ t, dist (x t) (r t) ≤ A)
    (hy : ∃ B : ℝ, ∀ t, dist (y t) (s t) ≤ B) :
    titsAngle x y ≤ titsAngle r s := by
  obtain ⟨A, hA⟩ := hx
  obtain ⟨B, hB⟩ := hy
  have h := remove_error hY x y (2 * Real.sin (titsAngle r s / 2)) (A + B) (by
    intro t
    linarith [hA t, hB t, dist_rays_le_two_mul_sin_half_titsAngle r s t,
      dist_triangle (x t) (r t) (s t), dist_triangle_right (x t) (y t) (s t)])
  have hb : (⨆ t : Set.Ioi (0 : ℝ),
      dist (x ⟨t.1, t.2.le⟩) (y ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤ Real.sin (titsAngle r s / 2) := by
    refine ciSup_le fun t => (div_le_iff₀ (mul_pos zero_lt_two t.2)).mpr ?_
    exact (h ⟨t.1, t.2.le⟩).trans_eq (by
      change t.1 * (2 * Real.sin _) = Real.sin _ * (2 * t.1)
      ring)
  have hh := Real.arcsin_le_arcsin hb
  have hr : titsAngle r s / 2 ≤ Real.pi / 2 := by
    unfold titsAngle
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    exact Real.arcsin_le_pi_div_two _
  rw [Real.arcsin_sin (by linarith [titsAngle_nonneg r s, Real.pi_pos]) hr] at hh
  exact (mul_le_mul_of_nonneg_left hh zero_le_two).trans_eq (mul_div_cancel₀ _ two_ne_zero)

/-- The angular metric is invariant under an asymptotic change of origin. -/
private theorem angle_rebased (hY : IsCAT0 Y) {x y : GeodesicRay o}
    {a : Y} {r s : GeodesicRay a}
    (hx : ∃ A : ℝ, ∀ t, dist (x t) (r t) ≤ A)
    (hy : ∃ B : ℝ, ∀ t, dist (y t) (s t) ≤ B) :
    titsAngle x y = titsAngle r s := by
  refine le_antisymm (angle_le_rebased hY hx hy) (angle_le_rebased hY ?_ ?_)
  · exact hx.imp fun _ h t => (dist_comm _ _).trans_le (h t)
  · exact hy.imp fun _ h t => (dist_comm _ _).trans_le (h t)

/-- Exact Euclidean chords determine the angular metric. -/
private theorem angle_of_chord {r s : GeodesicRay o}
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi)
    (hch : ∀ t : NNReal, dist (r t) (s t) = 2 * t * Real.sin (θ / 2)) :
    titsAngle r s = θ := by
  have hfun : (fun t : Set.Ioi (0 : ℝ) =>
      dist (r ⟨t.1, t.2.le⟩) (s ⟨t.1, t.2.le⟩) / (2 * t.1)) =
      fun _ => Real.sin (θ / 2) := by
    funext t
    erw [hch]
    exact mul_div_cancel_left₀ _ (mul_pos zero_lt_two t.2).ne'
  unfold titsAngle
  rw [hfun, ciSup_const, Real.arcsin_sin (by linarith [Real.pi_pos, hθ.1])
    (by linarith [hθ.2]), mul_div_cancel₀ _ two_ne_zero]

/-! ### Polar coordinates in a Euclidean half-plane -/

private def HalfMetric (f : ℝ → NNReal → Y) : Prop :=
  ∀ s t u v, dist (f s u) (f t v) ^ 2 = (s - t) ^ 2 + ((u : ℝ) - v) ^ 2

private abbrev angles := Set.Icc (0 : ℝ) Real.pi

private noncomputable def polar (f : ℝ → NNReal → Y) (θ : ℝ) (r : NNReal) : Y :=
  f (r * Real.cos θ) ((r : ℝ) * Real.sin θ).toNNReal

variable {f : ℝ → NNReal → Y}

private theorem polar_sq (hf : HalfMetric f) {θ φ : ℝ} (hθ : θ ∈ angles) (hφ : φ ∈ angles)
    (t u : NNReal) :
    dist (polar f θ t) (polar f φ u) ^ 2 =
      (t : ℝ) ^ 2 + (u : ℝ) ^ 2 - 2 * t * u * Real.cos (θ - φ) := by
  unfold polar
  rw [hf, Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg t)
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)),
    Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg u)
      (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2)),
    Real.cos_sub]
  linear_combination (t : ℝ) ^ 2 * Real.sin_sq_add_cos_sq θ +
    (u : ℝ) ^ 2 * Real.sin_sq_add_cos_sq φ

private noncomputable def radial (hf : HalfMetric f) {θ : ℝ} (hθ : θ ∈ angles) :
    GeodesicRay (f 0 0) where
  toFun := polar f θ
  map_zero' := by simp [polar]
  dist_eq := by
    intro t u
    apply dist_eq_of_sq (abs_nonneg _)
    rw [polar_sq hf hθ hθ, sq_abs, sub_self, Real.cos_zero]
    ring

private theorem abs_angle_sub {θ φ : ℝ} (hθ : θ ∈ angles) (hφ : φ ∈ angles) :
    |θ - φ| ∈ angles :=
  ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hθ.1, hφ.2], by linarith [hθ.2, hφ.1]⟩⟩

private theorem polar_chord (hf : HalfMetric f) {θ φ : ℝ} (hθ : θ ∈ angles) (hφ : φ ∈ angles)
    (t : NNReal) :
    dist (polar f θ t) (polar f φ t) = 2 * t * Real.sin (|θ - φ| / 2) := by
  have ha := abs_angle_sub hθ hφ
  apply dist_eq_of_sq (mul_nonneg (mul_nonneg zero_le_two t.2)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ha.1]) (by linarith [ha.2, Real.pi_pos])))
  have he : Real.cos (θ - φ) = 1 - 2 * Real.sin (|θ - φ| / 2) ^ 2 := by
    have he := Real.cos_two_mul' (|θ - φ| / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_abs] at he
    linarith [Real.sin_sq_add_cos_sq (|θ - φ| / 2)]
  rw [polar_sq hf hθ hφ, he]
  ring!

private def Direction (f : ℝ → NNReal → Y) (x : GeodesicRay o) (θ : ℝ) : Prop :=
  ∃ B : ℝ, ∀ t : NNReal, dist (x t) (polar f θ t) ≤ B

private theorem direction_angle (hY : IsCAT0 Y) (hf : HalfMetric f)
    {θ φ : ℝ} (hθ : θ ∈ angles) (hφ : φ ∈ angles)
    {x y : GeodesicRay o} (hx : Direction f x θ) (hy : Direction f y φ) :
    titsAngle x y = |θ - φ| :=
  (angle_rebased hY (r := radial hf hθ) (s := radial hf hφ) hx hy).trans
    (angle_of_chord (abs_angle_sub hθ hφ) (polar_chord hf hθ hφ))

private theorem zero_angle : (0 : ℝ) ∈ angles := ⟨le_rfl, Real.pi_pos.le⟩

private theorem pi_angle : Real.pi ∈ angles := ⟨Real.pi_pos.le, le_rfl⟩

private theorem half_angle : Real.pi / 2 ∈ angles :=
  ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem polar_surj (hf : HalfMetric f) (s : ℝ) (u : NNReal) :
    ∃ θ ∈ angles, ∃ r : NNReal, polar f θ r = f s u := by
  let r := dist (f s u) (f 0 0)
  have hr : r ^ 2 = s ^ 2 + (u : ℝ) ^ 2 := by simp [r, hf s 0 u 0]
  rcases (dist_nonneg (x := f s u) (y := f 0 0)).eq_or_lt with hz | hp
  · refine ⟨0, zero_angle, 0, ?_⟩
    simpa [polar] using (dist_eq_zero.mp hz.symm).symm
  change 0 < r at hp
  let θ := Real.arccos (s / r)
  have hθ : θ ∈ angles := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hc : r * Real.cos θ = s := by
    have hl : -1 ≤ s / r := (le_div_iff₀ hp).mpr (by nlinarith [sq_nonneg (u : ℝ)])
    have hu : s / r ≤ 1 := (div_le_one hp).mpr (by nlinarith [sq_nonneg (u : ℝ)])
    rw [show Real.cos θ = s / r from Real.cos_arccos hl hu, mul_div_cancel₀ _ hp.ne']
  have hs : r * Real.sin θ = (u : ℝ) := by
    have he : (r * Real.sin θ) ^ 2 + (r * Real.cos θ) ^ 2 = r ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]
    rw [hc] at he
    have hn := mul_nonneg hp.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    nlinarith [NNReal.coe_nonneg u]
  refine ⟨θ, hθ, ⟨r, hp.le⟩, ?_⟩
  change f (r * Real.cos θ) (r * Real.sin θ).toNNReal = _
  rw [hc, hs, Real.toNNReal_coe]

/-- A point close to the half-plane is close to a polar point at the same
radius, up to a uniform error depending on the two origins. -/
private theorem near_polar (hf : HalfMetric f) (x : GeodesicRay o) {t : NNReal} {B : ℝ}
    (h : ∃ s u, dist (x t) (f s u) ≤ B) :
    ∃ θ ∈ angles, dist (x t) (polar f θ t) ≤ 2 * B + dist o (f 0 0) := by
  obtain ⟨s, u, hsu⟩ := h
  obtain ⟨θ, hθ, r, hr⟩ := polar_surj hf s u
  rw [← hr] at hsu
  let R := radial hf hθ
  change dist (x t) (R r) ≤ B at hsu
  refine ⟨θ, hθ, (dist_triangle (x t) (R r) (R t)).trans ?_⟩
  have hd : |(r : ℝ) - t| ≤ B + dist o (f 0 0) := by
    rw [← ray_dist_base R r, ← ray_dist_base x t]
    apply abs_sub_le_iff.mpr
    constructor
    · linarith [dist_triangle (x t) o (f 0 0), dist_triangle_left (R r) (f 0 0) (x t)]
    · linarith [dist_triangle_right (x t) o (f 0 0), dist_triangle (x t) (R r) (f 0 0)]
  rw [R.dist_eq]
  linarith

private def OftenNear (x : GeodesicRay o) (f : ℝ → NNReal → Y) (B : ℝ) : Prop :=
  ∀ N : ℝ, ∃ T : NNReal, N < (T : ℝ) ∧ ∃ s u, dist (x T) (f s u) ≤ B

/-- Extract a single asymptotic direction from arbitrarily late visits
to a bounded neighborhood. This also handles a plane covered by two halves. -/
private theorem direction_of_oftenNear (hY : IsCAT0 Y) (hf : HalfMetric f)
    {x : GeodesicRay o} {B : ℝ} (h : OftenNear x f B) :
    ∃ θ ∈ angles, Direction f x θ := by
  have hn (n : ℕ) : ∃ T : NNReal, (n : ℝ) < T ∧
      ∃ θ ∈ angles, dist (x T) (polar f θ T) ≤ 2 * B + dist o (f 0 0) := by
    obtain ⟨T, ht, hh⟩ := h n
    exact ⟨T, ht, near_polar hf x hh⟩
  choose T hT θ hθ hd using hn
  obtain ⟨φ, hφ, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hθ
  refine ⟨φ, hφ, 2 * B + 2 * dist o (f 0 0), fun t => ?_⟩
  have hconv : Tendsto (fun n => polar f (θ (ψ n)) t) atTop (𝓝 (polar f φ t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hc : Continuous (fun a : ℝ => 2 * (t : ℝ) * Real.sin (|a - φ| / 2)) :=
      continuous_const.mul (Real.continuous_sin.comp
        ((continuous_id.sub continuous_const).abs.div_const _))
    have hh := (hc.tendsto φ).comp hlim
    simpa [Function.comp_def, polar_chord hf (hθ _) hφ] using hh
  refine le_of_tendsto (tendsto_const_nhds.dist hconv) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (t : ℝ))]
    with n hn'
  have ht : (t : ℝ) < T (ψ n) :=
    hn'.trans_le (Nat.cast_le.mpr (hψ.id_le n)) |>.trans (hT _)
  have hp : 0 < (T (ψ n) : ℝ) := t.2.trans_lt ht
  have h₀ := div_nonneg (NNReal.coe_nonneg t) hp.le
  have h₁ := (div_le_one hp).mpr ht.le
  refine (rays_convex hY x (radial hf (hθ (ψ n))) ht.le hp).trans ?_
  apply (add_le_add (mul_le_of_le_one_left dist_nonneg (sub_le_self 1 h₀))
    (mul_le_of_le_one_left dist_nonneg h₁)).trans
  change dist o (f 0 0) + dist (x (T (ψ n))) (polar f (θ (ψ n)) (T (ψ n))) ≤ _
  linarith [hd (ψ n)]

/-! ### Identification of the meridian -/

private def Frame (f : ℝ → NNReal → Y) (p q y : GeodesicRay o) : Prop :=
  Direction f p 0 ∧ Direction f q Real.pi ∧ Direction f y (Real.pi / 2)

variable {p q y z x : GeodesicRay o}

private theorem frame_of_bounds
    (hp : ∃ B : ℝ, ∀ t : NNReal, dist (p t) (f (t : ℝ) 0) ≤ B)
    (hq : ∃ B : ℝ, ∀ t : NNReal, dist (q t) (f (-(t : ℝ)) 0) ≤ B)
    (hy : ∃ B : ℝ, ∀ t : NNReal, dist (y t) (f 0 t) ≤ B) :
    Frame f p q y := by
  unfold Frame Direction polar
  simpa using And.intro hp (And.intro hq hy)

private theorem frame_angles (hY : IsCAT0 Y) (hf : HalfMetric f)
    (h : Frame f p q y) {θ : ℝ} (hθ : θ ∈ angles) (hx : Direction f x θ) :
    titsAngle p x = θ ∧ titsAngle q x = Real.pi - θ ∧
      titsAngle x y = |θ - Real.pi / 2| := by
  rw [direction_angle hY hf zero_angle hθ h.1 hx,
    direction_angle hY hf pi_angle hθ h.2.1 hx,
    direction_angle hY hf hθ half_angle hx h.2.2,
    zero_sub, abs_neg, abs_of_nonneg hθ.1, abs_of_nonneg (sub_nonneg.mpr hθ.2)]
  exact ⟨rfl, rfl, rfl⟩

private theorem lune_of_oftenNear (hY : IsCAT0 Y) (hf : HalfMetric f)
    (h : Frame f p q y) {B : ℝ} (hx : OftenNear x f B) : x ∈ Lune p q y := by
  obtain ⟨θ, hθ, hd⟩ := direction_of_oftenNear hY hf hx
  obtain ⟨hp, hq, hy⟩ := frame_angles hY hf h hθ hd
  rcases le_total θ (Real.pi / 2) with hl | hr
  · left
    rw [hp, hy, abs_of_nonpos (sub_nonpos.mpr hl)]
    ring
  · right
    rw [hq, hy, abs_of_nonneg (sub_nonneg.mpr hr)]
    ring

private theorem oftenNear_of_cover {B : ℝ} {f' : ℝ → NNReal → Y}
    (h : ∀ T : NNReal, (∃ s u, dist (x T) (f s u) ≤ B) ∨
      (∃ s u, dist (x T) (f' s u) ≤ B)) :
    OftenNear x f B ∨ OftenNear x f' B := by
  by_cases h₁ : OftenNear x f B
  · exact .inl h₁
  obtain ⟨M, hM⟩ := not_forall.mp h₁
  right
  intro N
  let T : NNReal := (max M N + 1).toNNReal
  have ht : max M N < (T : ℝ) :=
    lt_of_lt_of_le (lt_add_one _) (Real.le_coe_toNNReal _)
  refine ⟨T, (le_max_right _ _).trans_lt ht, (h T).resolve_left fun hh => ?_⟩
  exact hM ⟨T, (le_max_left _ _).trans_lt ht, hh⟩

private theorem angle_swap (p q : GeodesicRay o) : titsAngle p q = titsAngle q p := by
  unfold titsAngle
  congr 2
  exact congrArg iSup (funext fun t => by rw [dist_comm])

private theorem angle_refl (p : GeodesicRay o) : titsAngle p p = 0 := by
  simp [titsAngle]

/-- Two points at the same radius where a Busemann function falls at unit
speed coincide. Otherwise the midpoint would violate the Lipschitz bound. -/
private theorem unique_descent (hY : IsCAT0 Y) (x : GeodesicRay o)
    {a u v : Y} {r : ℝ} (hu : dist u a = r) (hv : dist v a = r)
    (hbu : busemannRay o x u ≤ busemannRay o x a - r)
    (hbv : busemannRay o x v ≤ busemannRay o x a - r) : u = v := by
  obtain ⟨γ, hγ⟩ := hY.1 u v
  obtain ⟨η, hη⟩ := hY.1 u a
  have hh : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hl : r ≤ dist a (γ (1 / 2)) := by
    linarith [busemann_convex hY x hγ hh,
      (abs_le.mp (busemann_lipschitz x a (γ (1 / 2)))).2]
  have hm := hY.2 u v a γ η hγ hη _ hh 1 (by norm_num)
  rw [hη.2.1, dist_comm _ a, hu, hv] at hm
  exact dist_eq_zero.mp (by nlinarith [hu ▸ dist_nonneg (x := u) (y := a)])

private theorem quadrant_ideal [ProperSpace Y] (hY : IsCAT0 Y)
    (hf : HalfMetric f) (hp : Direction f p 0) (hy : Direction f y (Real.pi / 2))
    {A : Set Y} (hA : ∀ s u, f s u ∈ A)
    (hx : titsAngle p x + titsAngle x y = Real.pi / 2) : x ∈ ideal o A := by
  have h₁ : 0 ≤ Real.cos (titsAngle p x) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [titsAngle_nonneg p x, Real.pi_pos], by linarith [titsAngle_nonneg x y]⟩
  have h₂ : 0 ≤ Real.cos (titsAngle x y) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [titsAngle_nonneg x y, Real.pi_pos], by linarith [titsAngle_nonneg p x]⟩
  have hsq : Real.cos (titsAngle p x) ^ 2 + Real.cos (titsAngle x y) ^ 2 = 1 := by
    rw [show titsAngle x y = Real.pi / 2 - titsAngle p x by linarith, Real.cos_pi_div_two_sub]
    exact Real.cos_sq_add_sin_sq _
  obtain ⟨ρ, _, _, _, _, hρ, _⟩ := exists_ray_from_asymptotic hY (f 0 0) x
  obtain ⟨B, hB⟩ := hp
  obtain ⟨C, hC⟩ := hy
  refine ⟨dist (f 0 0) o, fun t => ?_⟩
  let s : NNReal := ⟨(t : ℝ) * Real.cos (titsAngle p x), mul_nonneg t.2 h₁⟩
  let u : NNReal := ⟨(t : ℝ) * Real.cos (titsAngle x y), mul_nonneg t.2 h₂⟩
  let R := radial hf zero_angle
  let V : GeodesicRay (f s 0) :=
    ⟨f s, rfl, fun r v => dist_eq_of_sq (abs_nonneg _) (by
      rw [hf, sub_self, sq_abs]; ring)⟩
  have hRV : dist (V u) (f 0 0) = (t : ℝ) := by
    apply dist_eq_of_sq t.2
    change dist (f (s : ℝ) u) (f 0 0) ^ 2 = (t : ℝ) ^ 2
    rw [hf, NNReal.coe_zero, sub_zero, sub_zero]
    change ((t : ℝ) * Real.cos (titsAngle p x)) ^ 2 +
      ((t : ℝ) * Real.cos (titsAngle x y)) ^ 2 = _
    rw [mul_pow, mul_pow, ← mul_add, hsq, mul_one]
  have hR := busemann_slope_le hY x p (f 0 0) R
    (C := B) (fun r => (dist_comm _ _).trans_le (hB r)) s
  have hV := busemann_slope_le hY x y (f s 0) V (C := C + (s : ℝ)) (by
    intro r
    rw [dist_comm]
    apply (dist_triangle _ (polar f (Real.pi / 2) r) _).trans (add_le_add (hC r) ?_)
    have he : dist (f 0 r) (f s r) = (s : ℝ) := by
      apply dist_eq_of_sq (NNReal.coe_nonneg s)
      simp [hf 0 s r r]
    simpa [polar, V] using he.le) u
  rw [angle_swap x p, show R s = f s 0 by simp [R, radial, polar]] at hR
  have he : V u = ρ t := by
    apply unique_descent hY x hRV (ray_dist_base ρ t)
    · have he : (s : ℝ) * Real.cos (titsAngle p x) + (u : ℝ) * Real.cos (titsAngle x y) = t := by
        change (t : ℝ) * _ * _ + (t : ℝ) * _ * _ = _
        linear_combination (t : ℝ) * hsq
      linarith
    · simpa [angle_refl] using busemann_slope_le hY x x _ ρ hρ t
  exact ⟨V u, hA s u, by rw [he, dist_comm]; exact hρ t⟩

private theorem ideal_of_lune [ProperSpace Y] (hY : IsCAT0 Y)
    (hf : HalfMetric f) (h : Frame f p q y)
    {A : Set Y} (hA : ∀ s u, f s u ∈ A) (hx : x ∈ Lune p q y) :
    x ∈ ideal o A := by
  rcases hx with hx | hx
  · exact quadrant_ideal hY hf h.1 h.2.2 hA hx
  · let f' : ℝ → NNReal → Y := fun s u => f (-s) u
    have hf' : HalfMetric f' := by
      intro s t u v
      rw [hf, neg_sub_neg, sub_sq_comm]
    have hq : Direction f' q 0 := by simpa [Direction, polar, f'] using h.2.1
    have hy : Direction f' y (Real.pi / 2) := by simpa [Direction, polar, f'] using h.2.2
    exact quadrant_ideal hY hf' hq hy (fun s => hA (-s)) hx

/-! ### Transverse line existence -/

/-- Limiting segments in an unbounded closed convex set. The ultrafilter
is used only to select a common limit for all the evaluation times. -/
private theorem ray_in_convex [ProperSpace Y] (hY : IsCAT0 Y)
    {C : Set Y} (hC : IsClosedConvex C) (ho : o ∈ C)
    (hub : ∀ N : ℝ, ∃ z ∈ C, N < dist o z) :
    ∃ w : GeodesicRay o, ∀ t, w t ∈ C := by
  choose z hz hfar using hub
  choose γ hγ using fun n => hY.1 o (z n)
  let ω : Ultrafilter ℝ := Ultrafilter.of atTop
  have hω : (ω : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  let F (t : NNReal) (n : ℝ) := γ n (t / dist o (z n))
  have hmem {t : NNReal} {n : ℝ} (hn : (t : ℝ) ≤ n) :
      (t : ℝ) / dist o (z n) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg t.2 ((t.2.trans hn).trans (hfar n).le),
      (div_le_one ((t.2.trans hn).trans_lt (hfar n))).mpr (hn.trans (hfar n).le)⟩
  have he (t : NNReal) : ∀ᶠ n in (ω : Filter ℝ), dist (F t n) o = (t : ℝ) := by
    filter_upwards [(eventually_ge_atTop (t : ℝ)).filter_mono hω] with n hn
    have hm := hmem (t := t) hn
    have hh := (hγ n).2.2 _ hm 0 ⟨le_rfl, zero_le_one⟩
    rw [(hγ n).1, sub_zero, abs_of_nonneg hm.1,
      div_mul_cancel₀ _ ((t.2.trans hn).trans_lt (hfar n)).ne'] at hh
    exact hh
  have hlim (t : NNReal) : ∃ a : Y, Tendsto (F t) (ω : Filter ℝ) (𝓝 a) := by
    have hb : Metric.closedBall o (t : ℝ) ∈ ω.map (F t) :=
      (he t).mono fun _ hh => Metric.mem_closedBall.mpr hh.le
    obtain ⟨a, _, ha⟩ := (isCompact_closedBall o (t : ℝ)).ultrafilter_le_nhds' _ hb
    exact ⟨a, ha⟩
  choose w hw using hlim
  have h0 : w 0 = o := by
    apply dist_eq_zero.mp
    exact tendsto_nhds_unique ((hw 0).dist tendsto_const_nhds)
      (tendsto_const_nhds.congr' ((he 0).mono fun _ h => h.symm))
  have hiso (s t : NNReal) : dist (w s) (w t) = |(s : ℝ) - t| := by
    refine tendsto_nhds_unique ((hw s).dist (hw t)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [(eventually_ge_atTop (s : ℝ)).filter_mono hω,
      (eventually_ge_atTop (t : ℝ)).filter_mono hω] with n hs ht
    have hp := (s.2.trans hs).trans_lt (hfar n)
    have hh := (hγ n).2.2 _ (hmem (t := s) hs) _ (hmem (t := t) ht)
    rw [← sub_div, abs_div, abs_of_pos hp, div_mul_cancel₀ _ hp.ne'] at hh
    exact hh.symm
  refine ⟨⟨w, h0, hiso⟩, fun t => hC.1.mem_of_tendsto (hw t) ?_⟩
  filter_upwards [(eventually_ge_atTop (t : ℝ)).filter_mono hω] with n hn
  exact hC.2 _ ho _ (hz n) _ (hγ n) _ (hmem (t := t) hn)

/-- Moving towards the positive Busemann coordinate until it vanishes
does not increase the sum. -/
private theorem balance [ProperSpace Y] (hY : IsCAT0 Y) (p q : GeodesicRay o) (v : Y)
    (hp : 0 ≤ busemannRay o p v) :
    ∃ w, busemannRay o p w ≤ 0 ∧
      busemannRay o q w ≤ busemannRay o p v + busemannRay o q v := by
  obtain ⟨ρ, _, _, _, _, hρ, _⟩ := exists_ray_from_asymptotic hY v p
  let t : NNReal := ⟨_, hp⟩
  refine ⟨ρ t, ?_, ?_⟩
  · have h := busemann_slope_le hY p p v ρ hρ t
    rw [angle_refl, Real.cos_zero, mul_one] at h
    exact h.trans (sub_nonpos.mpr le_rfl)
  · have h := (abs_le.mp (busemann_lipschitz q (ρ t) v)).2
    rw [ray_dist_base] at h
    exact sub_le_iff_le_add.mp h

private theorem horoballs_convex (hY : IsCAT0 Y) (p q : GeodesicRay o) :
    IsClosedConvex {v | busemannRay o p v ≤ 0 ∧ busemannRay o q v ≤ 0} := by
  refine ⟨(isClosed_le (continuous_busemannRay p) continuous_const).inter
    (isClosed_le (continuous_busemannRay q) continuous_const), ?_⟩
  intro a ha b hb γ hγ t ht
  have h (u : GeodesicRay o) (hu : busemannRay o u a ≤ 0) (hv : busemannRay o u b ≤ 0) :
      busemannRay o u (γ t) ≤ 0 :=
    (busemann_convex hY u hγ ht).trans (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hu)
      (mul_nonpos_of_nonneg_of_nonpos ht.1 hv))
  exact ⟨h p ha.1 hb.1, h q ha.2 hb.2⟩

/-- The absence of a common angular midpoint forces a line. Indeed, the
intersection of the two horoballs is compact, and a minimizer there of
the Busemann sum is a global minimizer. -/
private theorem line_of_no_midpoint [ProperSpace Y] (hY : IsCAT0 Y) (p q : GeodesicRay o)
    (hno : ∀ w : GeodesicRay o, titsAngle w p ≤ Real.pi / 2 →
      titsAngle w q ≤ Real.pi / 2 → False) :
    ∃ l : ℝ → Y, IsGeodesicLine l ∧ Ends l p q := by
  let C := {v | busemannRay o p v ≤ 0 ∧ busemannRay o q v ≤ 0}
  have ho : o ∈ C := by simp [C, busemann_self]
  have hc : IsClosedConvex C := horoballs_convex hY p q
  have hk : IsCompact C := by
    by_contra hn
    have hub : ∀ N : ℝ, ∃ v ∈ C, N < dist o v := by
      intro N
      by_contra! hb
      exact hn ((isCompact_closedBall o N).of_isClosed_subset hc.1 fun v hv =>
        Metric.mem_closedBall.mpr ((dist_comm _ _).trans_le (hb v hv)))
    obtain ⟨w, hw⟩ := ray_in_convex hY hc ho hub
    exact hno w (titsAngle_le_pi_div_two_of_busemann_nonpos hY w p (fun t => (hw t).1))
      (titsAngle_le_pi_div_two_of_busemann_nonpos hY w q (fun t => (hw t).2))
  let F := fun v => busemannRay o p v + busemannRay o q v
  have hf : Continuous F := (continuous_busemannRay p).add (continuous_busemannRay q)
  obtain ⟨a, ha, hmin⟩ := hk.exists_isMinOn ⟨o, ho⟩ hf.continuousOn
  have hglobal (v : Y) : F a ≤ F v := by
    by_contra! h
    have hneg : F v ≤ 0 := h.le.trans (add_nonpos ha.1 ha.2)
    by_cases hp : busemannRay o p v ≤ 0
    · by_cases hq : busemannRay o q v ≤ 0
      · exact h.not_ge (hmin (show v ∈ C from ⟨hp, hq⟩))
      obtain ⟨w, hw, h'⟩ := balance hY q p v (le_of_not_ge hq)
      rw [add_comm] at h'
      exact h.not_ge ((hmin (show w ∈ C from ⟨h'.trans hneg, hw⟩)).trans
        ((add_le_add h' hw).trans_eq (add_zero _)))
    obtain ⟨w, hw, h'⟩ := balance hY p q v (le_of_not_ge hp)
    exact h.not_ge ((hmin (show w ∈ C from ⟨hw, h'.trans hneg⟩)).trans
      ((add_le_add hw h').trans_eq (zero_add _)))
  obtain ⟨l, hl, _, he⟩ := geodesicLine_of_busemann_sum_min hY p q a hglobal
  exact ⟨l, hl, he⟩

/-! ### Product coordinates and the fixed-ray construction -/

variable {T : Type u} [MetricSpace T] {P : ℝ → T → Y} {b : T} {c : ℝ → Y}

private theorem vertical (hP : AxisProduct P) (s : ℝ) (u v : T) :
    dist (P s u) (P s v) = dist u v := by
  apply dist_eq_of_sq dist_nonneg
  rw [hP, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]

private theorem horizontal (hP : AxisProduct P) (u : T) :
    IsGeodesicLine (fun s => P s u) := by
  intro s t
  apply dist_eq_of_sq (abs_nonneg _)
  simp [hP s t u u, sq_abs]

private noncomputable def plusRay (hl : IsGeodesicLine c) : GeodesicRay (c 0) :=
  ⟨fun s => c s, by simp, fun s r => hl s r⟩

private noncomputable def minusRay (hl : IsGeodesicLine c) : GeodesicRay (c 0) :=
  ⟨fun s => c (-(s : ℝ)), by simp, fun s r => by rw [hl, neg_sub_neg, abs_sub_comm]⟩

private theorem sum_nonneg (hl : IsGeodesicLine c) (z : Y) :
    0 ≤ busemannRay _ (plusRay hl) z + busemannRay _ (minusRay hl) z := by
  let u := plusRay hl
  let v := minusRay hl
  refine ge_of_tendsto ((busemann_tendsto_nat u z).add (busemann_tendsto_nat v z))
    (.of_forall fun n => ?_)
  have hd : dist (u (n : NNReal)) (v (n : NNReal)) = 2 * (n : ℝ) := by
    change dist (c ((n : NNReal) : ℝ)) (c (-((n : NNReal) : ℝ))) = _
    rw [hl, NNReal.coe_natCast, sub_neg_eq_add, abs_of_nonneg (by positivity), two_mul]
  linarith [dist_triangle_left (u (n : NNReal)) (v (n : NNReal)) z]

private theorem centered_line [ProperSpace Y] (hY : IsCAT0 Y) (hl : IsGeodesicLine c)
    (x : Y) (h₁ : busemannRay _ (plusRay hl) x ≤ 0)
    (h₂ : busemannRay _ (minusRay hl) x ≤ 0) :
    ∃ l : ℝ → Y, IsGeodesicLine l ∧ l 0 = x ∧ ∃ B : ℝ, ∀ s, dist (l s) (c s) ≤ B := by
  let u := plusRay hl
  let v := minusRay hl
  have hmin (z : Y) : busemannRay _ u (x) + busemannRay _ v (x) ≤
      busemannRay _ u z + busemannRay _ v z := by
    apply (add_nonpos (h₁) (h₂)).trans
    exact sum_nonneg hl z
  obtain ⟨l, hline, h0, ⟨A, hA⟩, ⟨B, hB⟩⟩ := geodesicLine_of_busemann_sum_min hY u v _ hmin
  have hpar : ∃ B : ℝ, ∀ s, dist (l s) (c s) ≤ B := by
    refine ⟨max A B, fun s => ?_⟩
    rw [dist_comm]
    rcases le_total 0 s with hs | hs
    · exact (hA ⟨s, hs⟩).trans (le_max_left _ _)
    · have hh := hB ⟨-s, neg_nonneg.mpr hs⟩
      change dist (c (- -s)) (l (- -s)) ≤ B at hh
      rw [neg_neg] at hh
      exact hh.trans (le_max_right _ _)
  exact ⟨l, hline, h0, hpar⟩

/-- Every point of an equatorial ray from the axis lies on a parallel
line. Here we minimize the sum of the Busemann functions of the two
horizontal rays based at the axis origin. -/
private theorem vertical_through [ProperSpace Y] (hY : IsCAT0 Y) (hl : IsGeodesicLine c)
    (hP : AxisProduct P) (hc : ∀ t, P t b = c t) (hcover : CoversParallels P c)
    (he : Ends c p q) (hy : y ∈ Equator p q)
    (w : GeodesicRay (c 0)) (hw : ∃ A : ℝ, ∀ t, dist (y t) (w t) ≤ A) (t : NNReal) :
    ∃ a, P 0 a = w t := by
  let u := plusRay hl
  let v := minusRay hl
  have h₁ : titsAngle u w = Real.pi / 2 :=
    (angle_rebased hY (x := p) (r := u) he.1 hw).symm.trans hy.1
  have h₂ : titsAngle v w = Real.pi / 2 :=
    (angle_rebased hY (x := q) (r := v) he.2 hw).symm.trans hy.2
  have hnonpos (a : GeodesicRay (c 0)) (ha : titsAngle a w = Real.pi / 2) :
      busemannRay _ a (w t) ≤ 0 := by
    simpa [ha, busemann_self] using busemann_slope_le hY a w _ w (C := 0)
      (fun s => (dist_self _).le) t
  obtain ⟨l, hline, h0, hpar⟩ := centered_line hY hl (w t) (hnonpos u h₁) (hnonpos v h₂)
  obtain ⟨s, a, hsa⟩ := hcover l hline hpar
  rw [h0] at hsa
  -- The horizontal coordinate is squeezed between the two horospheres.
  have hor (r : ℝ) : |s - r| ≤ dist (w t) (c r) := by
    rw [← hsa, ← hc]
    apply le_of_sq_le_sq _ dist_nonneg
    rw [sq_abs, hP]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hu : -s ≤ busemannRay _ u (w t) := by
    refine ge_of_tendsto (busemann_tendsto_nat u (w t)) (.of_forall fun n => ?_)
    change -s ≤ dist (w t) (c ((n : NNReal) : ℝ)) - (n : ℝ)
    rw [NNReal.coe_natCast]
    linarith [(abs_le.mp (hor n)).1]
  have hv : s ≤ busemannRay _ v (w t) := by
    refine ge_of_tendsto (busemann_tendsto_nat v (w t)) (.of_forall fun n => ?_)
    change s ≤ dist (w t) (c (-((n : NNReal) : ℝ))) - (n : ℝ)
    rw [NNReal.coe_natCast]
    linarith [(abs_le.mp (hor (-n))).2]
  have hs : s = 0 := by linarith [hnonpos u h₁, hnonpos v h₂]
  exact ⟨a, hs ▸ hsa⟩

/-- Rebasing on the axis gives an actual transverse ray. -/
private theorem transverse_ray [ProperSpace Y] (hY : IsCAT0 Y) (hl : IsGeodesicLine c)
    (hP : AxisProduct P) (hc : ∀ t, P t b = c t) (hcover : CoversParallels P c)
    (he : Ends c p q) (hy : y ∈ Equator p q) :
    ∃ r : GeodesicRay b, ∃ B : ℝ, ∀ t : NNReal, dist (y t) (P 0 (r t)) ≤ B := by
  obtain ⟨w, _, _, _, _, hw, _⟩ := exists_ray_from_asymptotic hY (c 0) y
  have hab : ∃ A : ℝ, ∀ t, dist (y t) (w t) ≤ A :=
    ⟨_, fun t => (dist_comm _ _).trans_le (hw t)⟩
  choose r hr using vertical_through hY hl hP hc hcover he hy w hab
  have hr₀ : r 0 = b := dist_eq_zero.mp (by
    rw [← vertical hP 0, hr, w.map_zero', hc, dist_self])
  have hd (t u : NNReal) : dist (r t) (r u) = |(t : ℝ) - u| := by
    rw [← vertical hP 0, hr, hr, w.dist_eq]
  refine ⟨⟨r, hr₀, hd⟩, dist (c 0) o, fun t => ?_⟩
  change dist (y t) (P 0 (r t)) ≤ _
  rw [hr, dist_comm]
  exact hw t

private theorem side_metric (hP : AxisProduct P) {r : NNReal → T}
    (hr : ∀ s t, dist (r s) (r t) = |(s : ℝ) - t|) :
    HalfMetric (fun s t => P s (r t)) := by
  intro s t u v
  rw [hP, hr, sq_abs]

private theorem side_frame (hP : AxisProduct P) (hc : ∀ t, P t b = c t)
    (he : Ends c p q) {r : NNReal → T}
    (hy : ∃ B : ℝ, ∀ t : NNReal, dist (y t) (P 0 (r t)) ≤ B) :
    Frame (fun s t => P s (r t)) p q y := by
  obtain ⟨⟨A, hp⟩, ⟨B, hq⟩⟩ := he
  apply frame_of_bounds _ _ hy
  · refine ⟨A + dist b (r 0), fun t => ?_⟩
    refine (dist_triangle _ (c t) _).trans (add_le_add (hp t) ?_)
    rw [← hc, vertical hP]
  · refine ⟨B + dist b (r 0), fun t => ?_⟩
    refine (dist_triangle _ (c (-(t : ℝ))) _).trans (add_le_add (hq t) ?_)
    rw [← hc, vertical hP]

/-- The two rays from the translated basepoint are asymptotic to the
same ideal point. This gives the full shift identity on the half-plane. -/
private theorem fixed_ray (hY : IsCAT0 Y) (hP : AxisProduct P) (hc : ∀ t, P t b = c t)
    {g : Y ≃ᵢ Y} {τ : ℝ} (hact : ∀ s, g (c s) = c (s + τ))
    (r : GeodesicRay b) (hy : ∃ B : ℝ, ∀ t : NNReal, dist (y t) (P 0 (r t)) ≤ B)
    (hfix : ∃ C : ℝ, ∀ t : NNReal, dist (y t) (g (y t)) ≤ C) :
    ∀ s t, g (P s (r t)) = P (s + τ) (r t) := by
  obtain ⟨B, hB⟩ := hy
  obtain ⟨C, hC⟩ := hfix
  let R (s : ℝ) : GeodesicRay (c s) :=
    ⟨fun t => P s (r t), by rw [r.map_zero', hc], fun t u => by rw [vertical hP, r.dist_eq]⟩
  have hb (s : ℝ) (t : NNReal) : dist (R s t) (y t) ≤ |s| + B := by
    apply (dist_triangle_right _ _ (P 0 (r t))).trans (add_le_add _ (hB t))
    exact (horizontal hP (r t) s 0).trans_le (by rw [sub_zero])
  intro s
  let gR : GeodesicRay (c (s + τ)) := ⟨fun t => g (R s t),
    by rw [(R s).map_zero', hact], fun t u => by rw [g.dist_eq, (R s).dist_eq]⟩
  have he : gR = R (s + τ) := by
    apply geodesicRay_eq_of_bounded_dist hY
    refine ⟨|s| + B + (|s + τ| + B + C), fun t =>
      (dist_triangle_right _ _ (g (y t))).trans (add_le_add ?_ ?_)⟩
    · exact (g.dist_eq _ _).trans_le (hb s t)
    · exact (dist_triangle _ (y t) _).trans (add_le_add (hb _ t) (hC t))
  exact fun t => congrArg (fun v : GeodesicRay (c (s + τ)) => v t) he

private noncomputable def halfMap (f : ℝ → NNReal → Y) (v : HalfPlane) : Y :=
  f (v.val 0) ⟨v.val 1, v.property⟩

private theorem half_isometry (hf : HalfMetric f) : Isometry (halfMap f) := by
  apply isometry_iff_dist_eq.mpr
  intro v w
  apply dist_eq_of_sq dist_nonneg
  change dist (halfMap f v) (halfMap f w) ^ 2 = dist v.val w.val ^ 2
  rw [plane_sq]
  exact hf (v.val 0) (w.val 0) ⟨v.val 1, v.property⟩ ⟨w.val 1, w.property⟩

private theorem half_periodic {g : Y ≃ᵢ Y} {τ : ℝ}
    (hτ : 0 < τ) (hact : ∀ s t, g (f s t) = f (s + τ) t) :
    Periodic (halfMap f) := by
  refine ⟨g, τ, hτ, fun v => ?_⟩
  simpa [halfMap, shift, xy] using hact (v.val 0) ⟨v.val 1, v.property⟩

private theorem half_ideal (hY : IsCAT0 Y) (hf : HalfMetric f) (h : Frame f p q y) :
    ideal o (Set.range (halfMap f)) ⊆ Lune p q y := by
  rintro x ⟨B, hB⟩
  apply lune_of_oftenNear hY hf h (B := B)
  intro N
  let T := (N + 1).toNNReal
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hB T
  exact ⟨T, (lt_add_one _).trans_le (Real.le_coe_toNNReal _), v.val 0,
    ⟨v.val 1, v.property⟩, hv⟩

/-! ### A plane from a transverse line -/

private noncomputable def planeMap (P : ℝ → T → Y) (l : ℝ → T) (v : Plane) : Y :=
  P (v 0) (l (v 1))

variable {l : ℝ → T}

private theorem plane_along (hP : AxisProduct P) (hc : ∀ t, P t b = c t)
    (hl : IsGeodesicLine l) : Along c (dist b (l 0)) (planeMap P l) := by
  refine ⟨isometry_iff_dist_eq.mpr ?_, ?_, ?_⟩
  · intro v w
    apply dist_eq_of_sq dist_nonneg
    rw [planeMap, planeMap, hP, hl, sq_abs, plane_sq]
  · intro t
    refine (Metric.infDist_le_dist_of_mem (Set.mem_range_self (f := planeMap P l)
      (xy t 0))).trans_eq ?_
    rw [← hc]
    simpa [planeMap, xy] using vertical hP t b (l 0)
  · rintro _ ⟨v, rfl⟩
    let w := l (v 1)
    refine ⟨fun t => P (t + v 0) w, ?_, by simp [w, planeMap], |v 0| + dist w b, ?_⟩
    · intro s t
      rw [horizontal hP w (s + v 0) (t + v 0), add_sub_add_right_eq_sub]
    · intro t
      rw [← hc]
      refine (dist_triangle _ (P t w) _).trans_eq ?_
      rw [horizontal hP w (t + v 0) t, add_sub_cancel_left, vertical hP]

private theorem transverse_bound (hP : AxisProduct P) {r : GeodesicRay b}
    {d : NNReal → T} (hv : ∃ B : ℝ, ∀ t : NNReal, dist (y t) (P 0 (r t)) ≤ B)
    (hd : ∃ C : ℝ, ∀ t : NNReal, dist (r t) (d t) ≤ C) :
    ∃ B : ℝ, ∀ t : NNReal, dist (y t) (P 0 (d t)) ≤ B := by
  obtain ⟨B, hB⟩ := hv
  obtain ⟨C, hC⟩ := hd
  refine ⟨B + C, fun t => (dist_triangle _ (P 0 (r t)) _).trans (add_le_add (hB t) ?_)⟩
  rw [vertical hP]
  exact hC t

private theorem plane_ideal [ProperSpace Y] (hY : IsCAT0 Y)
    (hP : AxisProduct P) (hc : ∀ t, P t b = c t) (he : Ends c p q)
    (hl : IsGeodesicLine l)
    (hu : ∃ B : ℝ, ∀ t : NNReal, dist (y t) (P 0 (l t)) ≤ B)
    (hd : ∃ B : ℝ, ∀ t : NNReal, dist (z t) (P 0 (l (-(t : ℝ)))) ≤ B) :
    ideal o (Set.range (planeMap P l)) = Lune p q y ∪ Lune p q z := by
  let U : ℝ → NNReal → Y := fun s t => P s (l t)
  let D : ℝ → NNReal → Y := fun s t => P s (l (-(t : ℝ)))
  have hU : HalfMetric U := side_metric hP (r := fun t => l t) fun s t => hl s t
  have hD : HalfMetric D := side_metric hP (r := fun t => l (-(t : ℝ))) (by
    intro s t
    rw [hl, neg_sub_neg, abs_sub_comm])
  have hu' : Frame U p q y := side_frame hP hc he (r := fun t => l t) hu
  have hd' : Frame D p q z := side_frame hP hc he (r := fun t => l (-(t : ℝ))) hd
  ext x
  constructor
  · rintro ⟨B, hB⟩
    have hcover (t : NNReal) :
        (∃ s u, dist (x t) (U s u) ≤ B) ∨ (∃ s u, dist (x t) (D s u) ≤ B) := by
      obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hB t
      rcases le_total 0 (v 1) with h | h
      · exact .inl ⟨v 0, ⟨v 1, h⟩, hv⟩
      · right
        refine ⟨v 0, ⟨-v 1, neg_nonneg.mpr h⟩, ?_⟩
        change dist (x t) (P (v 0) (l (- -v 1))) ≤ B
        rw [neg_neg]
        exact hv
    exact (oftenNear_of_cover hcover).imp
      (lune_of_oftenNear hY hU hu') (lune_of_oftenNear hY hD hd')
  · rintro (hx | hx)
    · exact ideal_of_lune hY hU hu'
        (fun s u => ⟨xy s u, by simp [planeMap, U, xy]⟩) hx
    · exact ideal_of_lune hY hD hd'
        (fun s u => ⟨xy s (-(u : ℝ)), by simp [planeMap, D, xy]⟩) hx

private noncomputable def liftVertical (hP : AxisProduct P) (r : GeodesicRay b) :
    GeodesicRay (P 0 b) :=
  ⟨fun t => P 0 (r t), by rw [r.map_zero'], fun s t => by rw [vertical hP, r.dist_eq]⟩

/-- Vertical rays preserve the angular metric, even when their representatives
in the ambient boundary have been moved to a different basepoint. -/
private theorem vertical_angle (hY : IsCAT0 Y) (hP : AxisProduct P)
    (r s : GeodesicRay b)
    (hy : ∃ A : ℝ, ∀ t : NNReal, dist (y t) (P 0 (r t)) ≤ A)
    (hz : ∃ B : ℝ, ∀ t : NNReal, dist (z t) (P 0 (s t)) ≤ B) :
    titsAngle y z = titsAngle r s := by
  refine (angle_rebased hY (r := liftVertical hP r) (s := liftVertical hP s) hy hz).trans ?_
  unfold titsAngle
  congr 2
  apply congrArg iSup
  funext t
  rw [show dist (liftVertical hP r ⟨t.1, t.2.le⟩) (liftVertical hP s ⟨t.1, t.2.le⟩) =
    dist (r ⟨t.1, t.2.le⟩) (s ⟨t.1, t.2.le⟩) from vertical hP 0 _ _]

/-- Any common midpoint would lift to a direction in the equator within
a hemisphere of each endpoint. Discreteness rules this out. -/
private theorem transverse_line [ProperSpace Y] [ProperSpace T]
    (hY : IsCAT0 Y) (hT : IsCAT0 T) (hP : AxisProduct P) (hc : ∀ t, P t b = c t)
    (he : Ends c p q) (hy : y ∈ Equator p q) (hz : z ∈ Equator p q) (hyz : y ≠ z)
    (hdisc : ∀ a ∈ Equator p q, ∀ d ∈ Equator p q, a ≠ d → titsAngle a d = Real.pi)
    (r s : GeodesicRay b)
    (hr : ∃ A : ℝ, ∀ t : NNReal, dist (y t) (P 0 (r t)) ≤ A)
    (hs : ∃ B : ℝ, ∀ t : NNReal, dist (z t) (P 0 (s t)) ≤ B) :
    ∃ l : ℝ → T, IsGeodesicLine l ∧ Ends l r s := by
  apply line_of_no_midpoint hT r s
  intro m hm₁ hm₂
  obtain ⟨w, _, _, _, _, hw, _⟩ := exists_ray_from_asymptotic hY o (liftVertical hP m)
  have hb : ∃ B : ℝ, ∀ t : NNReal, dist (w t) (P 0 (m t)) ≤ B := ⟨_, hw⟩
  have hf := side_frame hP hc he (r := m.toFun) hb
  obtain ⟨hp, hq, _⟩ := frame_angles hY (side_metric hP m.dist_eq) hf half_angle hf.2.2
  have heq : w ∈ Equator p q := ⟨hp, by linarith⟩
  have hshort (a : GeodesicRay o) (ha : a ∈ Equator p q) (hh : titsAngle w a ≤ Real.pi / 2) :
      w = a := by
    by_contra hne
    linarith [hdisc w heq a ha hne, Real.pi_pos]
  exact hyz ((hshort y hy ((vertical_angle hY hP m r hb hr).trans_le hm₁)).symm.trans
    (hshort z hz ((vertical_angle hY hP m s hb hs).trans_le hm₂)))

/-! ### The parallel-set splitting

The transverse space is the intersection of the two zero horoballs.
For synchronously parametrized parallels the CAT(0) quadrilateral
inequality makes the squared distance minus the squared time difference
midpoint concave. A common Busemann coordinate bounds it below.
-/

private def Parallel (c l : ℝ → Y) : Prop :=
  ∃ B : ℝ, ∀ t, dist (l t) (c t) ≤ B

private theorem parallel_dist (hY : IsCAT0 Y) {d : ℝ → Y}
    (hc : IsGeodesicLine c) (hd : IsGeodesicLine d) (h : Parallel c d)
    (s t : ℝ) : dist (d s) (c s) = dist (d t) (c t) := by
  obtain ⟨B, hB⟩ := h
  have le (s t : ℝ) : dist (d s) (c s) ≤ dist (d t) (c t) := by
    have step (e : ℝ) (he : |e| = 1) (u : NNReal) :
        dist (d (t + e * u)) (c (t + e * u)) ≤ dist (d t) (c t) := by
      let r : GeodesicRay (d t) := ⟨fun v => d (t + e * v), by simp, fun v w => by
        rw [hd, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, he, one_mul]⟩
      have hl : IsGeodesicLine (fun x => c (t + e * x)) := by
        intro x y
        rw [hc, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, he, one_mul]
      simpa [r] using dist_ray_line_le_base hY (ξ := r) hl ⟨B, fun v => hB _⟩ u
    rcases le_total t s with ht | ht
    · have hh := step 1 (by simp) (s - t).toNNReal
      rwa [Real.coe_toNNReal _ (sub_nonneg.mpr ht), one_mul, add_sub_cancel] at hh
    · have hh := step (-1) (by simp) (t - s).toNNReal
      rwa [Real.coe_toNNReal _ (sub_nonneg.mpr ht), neg_one_mul, ← sub_eq_add_neg,
        sub_sub_cancel] at hh
  exact le_antisymm (le s t) (le t s)

private theorem quadrilateral (hY : IsCAT0 Y) (a b u v : Y) :
    dist a u ^ 2 + dist b v ^ 2 ≤
      dist a b ^ 2 + dist b u ^ 2 + dist u v ^ 2 + dist v a ^ 2 := by
  obtain ⟨m, hm⟩ := exists_midpoint_cn hY a u
  have hb := hm b
  have hv := hm v
  rw [dist_comm u b] at hb
  rw [dist_comm a v] at hv
  have ht := dist_triangle_left b v m
  nlinarith [sq_nonneg (dist m b - dist m v), dist_nonneg (x := b) (y := v)]

private theorem parallel_quad (hY : IsCAT0 Y) {d : ℝ → Y}
    (hc : IsGeodesicLine c) (hd : IsGeodesicLine d) (h : Parallel c d)
    (s t : ℝ) :
    dist (d (s + t)) (c 0) ^ 2 + dist (d (s - t)) (c 0) ^ 2 ≤
      2 * dist (d s) (c 0) ^ 2 + 2 * t ^ 2 := by
  let D := fun r => d (s + r)
  have hD : IsGeodesicLine D := by
    intro a b
    rw [hd, add_sub_add_left_eq_sub]
  have par (a : ℝ) : Parallel c (fun r => d (a + r)) := by
    obtain ⟨B, hB⟩ := h
    refine ⟨|a| + B, fun r => (dist_triangle _ (d r) _).trans (add_le_add ?_ (hB r))⟩
    rw [hd, add_sub_cancel_right]
  have h₁ : dist (d (s + t)) (c t) = dist (d s) (c 0) := by
    simpa [D] using parallel_dist hY hc hD (par s) t 0
  have h₂ : dist (d s) (c t) = dist (d (s - t)) (c 0) := by
    have hl : IsGeodesicLine (fun r => d (s - t + r)) := by
      intro a b
      rw [hd, add_sub_add_left_eq_sub]
    simpa using parallel_dist hY hc hl (par (s - t)) t 0
  have hq := quadrilateral hY (d (s + t)) (d s) (c 0) (c t)
  rw [h₂, hd, hc, dist_comm (c t), h₁, sq_abs, sq_abs, add_sub_cancel_left, zero_sub,
    neg_sq] at hq
  linarith

private theorem constant_of_midconcave (f : ℝ → ℝ) (h₀ : ∀ t, 0 ≤ f t)
    (h : ∀ s t, f (s + t) + f (s - t) ≤ 2 * f s) (a b : ℝ) : f a = f b := by
  have le (a b : ℝ) : f a ≤ f b := by
    by_contra! hab
    let δ := f a - f b
    have hp : 0 < δ := sub_pos.mpr hab
    let x (n : ℕ) := a + n * (b - a)
    have step (n : ℕ) : f (x (n+1)) ≤ f (x n) - δ := by
      induction n with
      | zero => simp [x, δ]
      | succ n ih =>
        have hh := h (x (n+1)) (b - a)
        rw [show x (n+1) + (b-a) = x (n+1+1) by simp [x]; ring,
          show x (n+1) - (b-a) = x n by simp [x]; ring] at hh
        linarith
    have bound (n : ℕ) : f (x n) ≤ f a - n * δ := by
      induction n with
      | zero => simp [x]
      | succ n ih =>
        rw [Nat.cast_succ]
        linarith [step n]
    obtain ⟨n, hn⟩ := exists_nat_gt (f a / δ)
    linarith [(div_lt_iff₀ hp).mp hn, bound n, h₀ (x n)]
  exact le_antisymm (le a b) (le b a)

private theorem Parallel.symm {d : ℝ → Y} (h : Parallel c d) : Parallel d c := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, fun t => (dist_comm _ _).trans_le (hB t)⟩

private theorem Parallel.trans {d e : ℝ → Y} (h : Parallel c d) (h' : Parallel d e) :
    Parallel c e := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨A, hA⟩ := h'
  exact ⟨A + B, fun t => (dist_triangle _ (d t) _).trans (add_le_add (hA t) (hB t))⟩

private theorem Parallel.shifted {d : ℝ → Y} (h : Parallel c d) (hd : IsGeodesicLine d)
    (s : ℝ) : Parallel c (fun r => d (s + r)) := by
  obtain ⟨B, hB⟩ := h
  refine ⟨|s| + B, fun r => (dist_triangle _ (d r) _).trans (add_le_add ?_ (hB r))⟩
  rw [hd, add_sub_cancel_right]

private theorem shift_line {d : ℝ → Y} (hd : IsGeodesicLine d) (s : ℝ) :
    IsGeodesicLine (fun r => d (s + r)) := by
  intro a b
  rw [hd, add_sub_add_left_eq_sub]

private theorem busemann_along (hY : IsCAT0 Y) {d : ℝ → Y} (hd : IsGeodesicLine d)
    (h : Parallel c d) (u : GeodesicRay o) (hu : ∀ t : NNReal, u t = c t) (s : ℝ) :
    busemannRay o u (d s) = busemannRay o u (d 0) - s := by
  have step (a b : ℝ) (hab : a ≤ b) :
      busemannRay o u (d b) = busemannRay o u (d a) - (b - a) := by
    let r : GeodesicRay (d a) := ⟨fun t => d (a + t), by simp, fun t w => shift_line hd a t w⟩
    obtain ⟨B, hB⟩ := h.shifted hd a
    have h₁ := busemann_slope_le hY u u _ r (C := B)
      (fun t => by rw [hu]; exact hB t) (b - a).toNNReal
    simp [r, angle_refl, Real.coe_toNNReal _ (sub_nonneg.mpr hab)] at h₁
    have h₂ := (abs_le.mp (busemann_lipschitz u (d b) (d a))).1
    rw [hd, abs_of_nonneg (sub_nonneg.mpr hab)] at h₂
    linarith
  rcases le_total 0 s with hs | hs
  · simpa using step 0 s hs
  · linarith [step s 0 hs]

private theorem aligned_dist (hY : IsCAT0 Y) {d e : ℝ → Y}
    (hd : IsGeodesicLine d) (he : IsGeodesicLine e) (h : Parallel e d)
    (u : GeodesicRay o) (hu : ∀ t, busemannRay o u (d t) = -t)
    (hu₀ : busemannRay o u (e 0) = 0) (s t : ℝ) :
    dist (d s) (e t) ^ 2 = (s - t) ^ 2 + dist (d 0) (e 0) ^ 2 := by
  let f := fun a => dist (d a) (e 0) ^ 2 - a ^ 2
  have hn (a : ℝ) : 0 ≤ f a := by
    have ha := busemann_lipschitz u (d a) (e 0)
    rw [hu, hu₀, sub_zero, abs_neg] at ha
    exact sub_nonneg.mpr (sq_le_sq.mpr (ha.trans (le_abs_self _)))
  have hconc (a b : ℝ) : f (a + b) + f (a - b) ≤ 2 * f a := by
    unfold f
    linarith [parallel_quad hY he hd h a b]
  have hf := constant_of_midconcave f hn hconc (s - t) 0
  have hs := parallel_dist hY he (shift_line hd (s - t)) (h.shifted hd _) t 0
  simp only [sub_add_cancel, add_zero] at hs
  rw [hs]
  unfold f at hf
  linarith

/-- Every parallel line lies in the zero set of the Busemann sum. -/
private theorem sum_nonpos (hY : IsCAT0 Y) (hc : IsGeodesicLine c)
    (u v : GeodesicRay o) (hu : ∀ t : NNReal, u t = c t) (hv : ∀ t : NNReal, v t = c (-(t : ℝ)))
    {d : ℝ → Y} (hd : IsGeodesicLine d) (h : Parallel c d) :
    busemannRay o u (d 0) + busemannRay o v (d 0) ≤ 0 := by
  by_contra! hp
  let A := busemannRay o u (d 0) + busemannRay o v (d 0)
  have hA : 0 < A := hp
  obtain ⟨T, hT⟩ := exists_gt (dist (c 0) (d 0) ^ 2 / A)
  have ht : 0 ≤ T := (div_nonneg (sq_nonneg _) hA.le).trans hT.le
  have lower (r : GeodesicRay o) :
      2 * T * busemannRay o r (d 0) ≤ dist (r ⟨T, ht⟩) (d 0) ^ 2 - T ^ 2 := by
    have hh : busemannRay o r (d 0) ≤ dist (d 0) (r ⟨T, ht⟩) - T := busemann_le _ _ _
    rw [dist_comm (d 0)] at hh
    nlinarith [sq_nonneg (dist (r ⟨T, ht⟩) (d 0) - T)]
  have h₁ := lower u
  have h₂ := lower v
  erw [hu] at h₁
  erw [hv] at h₂
  have hq := parallel_quad hY hd hc h.symm 0 T
  rw [zero_add, zero_sub] at hq
  have hgt := (div_lt_iff₀ hA).mp hT
  unfold A at hgt
  linarith!

private theorem convex_cat (hY : IsCAT0 Y) {U : Set Y} (hU : IsClosedConvex U) :
    IsCAT0 U := by
  constructor
  · intro a b
    obtain ⟨γ, hγ⟩ := hY.1 a.val b.val
    let δ : ℝ → U := fun t => if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      ⟨γ t, hU.2 _ a.property _ b.property γ hγ t ht⟩ else a
    have he (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (δ t).val = γ t := by
      simp only [δ, dite_eq_left ht]
    refine ⟨δ, Subtype.ext ((he _ (by norm_num)).trans hγ.1),
      Subtype.ext ((he _ (by norm_num)).trans hγ.2.1), fun s hs t ht => ?_⟩
    change dist (δ s).val (δ t).val = _
    rw [he s hs, he t ht]
    exact hγ.2.2 s hs t ht
  · intro x y z γ η hγ hη
    exact hY.2 x.val y.val z.val (fun t => (γ t).val) (fun t => (η t).val)
      ⟨congrArg Subtype.val hγ.1, congrArg Subtype.val hγ.2.1, hγ.2.2⟩
      ⟨congrArg Subtype.val hη.1, congrArg Subtype.val hη.2.1, hη.2.2⟩

end AxisFlats

open AxisFlats

/-- The parallel-set input is itself a theorem, for every proper CAT(0)
space. Use `AxisFlatInputs.proved Y` to discharge the input in both
axis constructions. -/
theorem AxisFlatInputs.proved (Y : Type u) [MetricSpace Y] : AxisFlatInputs Y where
  parallel := by
    intro inst hY c hl
    let u := plusRay hl
    let v := minusRay hl
    let S := {x | busemannRay _ u x ≤ 0 ∧ busemannRay _ v x ≤ 0}
    have hS : IsClosedConvex S := horoballs_convex hY u v
    let : ProperSpace S := ProperSpace.of_isClosed hS.1
    let b : S := ⟨c 0, by simp [S, busemann_self]⟩
    have hcen (x : S) : busemannRay _ u x.val = 0 := by
      have h : 0 ≤ busemannRay _ u x.val + busemannRay _ v x.val := sum_nonneg hl x.val
      exact le_antisymm x.property.1 (h.trans (add_le_of_nonpos_right x.property.2))
    choose L hL h0 hpar using fun x : S => centered_line hY hl x.val x.property.1 x.property.2
    have par (x : S) : Parallel c (L x) := hpar x
    let P := fun t (x : S) => L x t
    refine ⟨S, inferInstance, inferInstance, b, P, convex_cat hY hS, ?_, ?_, ?_⟩
    · intro s t a d
      have hcoord (r : ℝ) : busemannRay _ u (L a r) = -r := by
        rw [busemann_along hY (hL a) (par a) u (fun _ => rfl), h0, hcen, zero_sub]
      have hd : busemannRay _ u (L d 0) = 0 := by rw [h0, hcen]
      have he := aligned_dist hY (hL a) (hL d) ((par d).symm.trans (par a)) u hcoord hd s t
      rw [h0, h0] at he
      exact he
    · intro t
      apply dist_eq_zero.mp
      exact (parallel_dist hY hl (hL b) (par b) t 0).trans
        (by rw [h0]; exact dist_self _)
    · intro l hline hp
      let s := busemannRay _ u (l 0)
      let d := fun t => l (s + t)
      have hd : IsGeodesicLine d := shift_line hline s
      have hp' : Parallel c d := Parallel.shifted hp hline s
      have hu : busemannRay _ u (d 0) = 0 := by
        unfold d
        rw [add_zero, busemann_along hY hline hp u (fun _ => rfl)]
        exact sub_self _
      have hv := sum_nonpos hY hl u v (fun _ => rfl) (fun _ => rfl) hd hp'
      rw [hu, zero_add] at hv
      let x : S := ⟨d 0, hu.le, hv⟩
      refine ⟨-s, x, ?_⟩
      have he := parallel_dist hY hd (hL x) (hp'.symm.trans (par x)) (-s) 0
      rw [h0, show x.val = d 0 from rfl, dist_self] at he
      have he' := dist_eq_zero.mp he
      simpa [P, d] using he'

variable [ProperSpace Y] {g : Y ≃ᵢ Y} {c : ℝ → Y} {p q y z : GeodesicRay o}

/-- A fixed equatorial direction gives a half-plane on the axis.
The period is realized by the given translating isometry itself. -/
theorem periodic_halfPlane_of_fixed_equator
    (I : AxisFlatInputs Y) (hY : IsCAT0 Y) (hg : Translates g c)
    (he : Ends c p q) (_hpq : titsAngle p q = Real.pi)
    (hy : y ∈ Equator p q) (hfix : ∃ C : ℝ, ∀ t : NNReal, dist (y t) (g (y t)) ≤ C) :
    ∃ D : HalfPlane → Y, Isometry D ∧ Periodic D ∧ ideal o (Set.range D) ⊆ Lune p q y := by
  -- Antipodality is redundant for the ends of an actual line.
  obtain ⟨T, m, pr, b, P, _, hP, hc, hcover⟩ := I.parallel hY c hg.1
  obtain ⟨r, hyr⟩ := transverse_ray hY hg.1 hP hc hcover he hy
  obtain ⟨τ, hτ, hact⟩ := hg.2
  have hf := side_metric hP r.dist_eq
  exact ⟨halfMap (fun s t => P s (r t)), half_isometry hf,
    half_periodic hτ (fixed_ray hY hP hc hact r hyr hfix),
    half_ideal hY hf (side_frame hP hc he hyr)⟩

/-- For a π-discrete equator, distinct directions give a plane along the
axis. Its two halves have precisely the prescribed meridians at infinity. -/
theorem along_plane_of_discrete_equator
    (I : AxisFlatInputs Y) (hY : IsCAT0 Y) (hg : Translates g c)
    (he : Ends c p q) (_hpq : titsAngle p q = Real.pi)
    (hy : y ∈ Equator p q) (hz : z ∈ Equator p q) (hyz : y ≠ z)
    (hdisc : ∀ a ∈ Equator p q, ∀ b ∈ Equator p q, a ≠ b → titsAngle a b = Real.pi) :
    ∃ (a : ℝ) (F : Plane → Y), 0 ≤ a ∧ Along c a F ∧
      ideal o (Set.range F) = Lune p q y ∪ Lune p q z := by
  -- The construction only uses the line and its ends.
  obtain ⟨T, m, pr, b, P, hT, hP, hc, hcover⟩ := I.parallel hY c hg.1
  obtain ⟨r, hr⟩ := transverse_ray hY hg.1 hP hc hcover he hy
  obtain ⟨s, hs⟩ := transverse_ray hY hg.1 hP hc hcover he hz
  obtain ⟨l, hl, hr', hs'⟩ := transverse_line hY hT hP hc he hy hz hyz hdisc r s hr hs
  have hu := transverse_bound hP (d := fun t => l t) hr hr'
  have hd := transverse_bound hP (d := fun t => l (-(t : ℝ))) hs hs'
  exact ⟨dist b (l 0), planeMap P l, dist_nonneg, plane_along hP hc hl,
    plane_ideal hY hP hc he hl hu hd⟩

end StrongTitsCAT0.RankTwo
