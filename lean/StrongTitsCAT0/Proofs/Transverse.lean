-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Proofs.Kesten
public import StrongTitsCAT0.Proofs.CAT0Basics
public import StrongTitsCAT0.Proofs.Regular

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Transverse action in Lemma 5.3

The kernel of the translation character still contains a finitely generated nonamenable
subgroup. On this subgroup the transverse displacement is the *entire* displacement.
The positive-drift full angle range of [STA26] therefore produces an intermediate Tits
angle unless there is a free subgroup. We rule out such an angle by embedding a compact
square in a fixed-basepoint asymptotic cone, as in the proof of Lemma 5.1(2).

-/

@[expose] public section

namespace StrongTitsCAT0

open Filter Topology

namespace Transverse

/-- Extract the subgroup in the ambient group so that Kesten applies directly. -/
theorem exists_fg_in_kernel {Γ : Type*} [Group Γ] (H : Subgroup Γ)
    (β : H →* Multiplicative ℝ) (hH : ¬ IsAmenableGroup H) :
    ∃ (K : Subgroup Γ) (hKH : K ≤ H), Group.FG K ∧ ¬ IsAmenableGroup K ∧
      ∀ k : K, β (Subgroup.inclusion hKH k) = 1 := by
  have hker : ¬ IsAmenableGroup β.ker := by
    intro ham
    apply hH
    apply isAmenableGroup_of_extension β.ker ham
    exact isAmenableGroup_of_mulEquiv (QuotientGroup.quotientKerEquivRange β).symm
      (isAmenableGroup_of_comm fun _ _ => mul_comm _ _)
  obtain ⟨L, hfg, hna⟩ := exists_fg_not_amenable hker
  let i := H.subtype.comp β.ker.subtype
  have hi : Function.Injective i := Subtype.val_injective.comp Subtype.val_injective
  let e := Subgroup.equivMapOfInjective L i hi
  have hle : L.map i ≤ H := by
    rintro _ ⟨x, _, rfl⟩
    exact x.val.property
  refine ⟨L.map i, hle, group_fg_of_mulEquiv e hfg,
    fun ha => hna (isAmenableGroup_of_mulEquiv e.symm ha), ?_⟩
  rintro ⟨_, x, _, rfl⟩
  exact x.property

/-- Convexity lifts the ambient geodesic on the unit interval.
Its values outside this interval can be chosen arbitrarily. -/
theorem isCAT0_subtype {X : Type*} [MetricSpace X] (hX : IsCAT0 X)
    {W : Set X} (hW : IsClosedConvex W) : IsCAT0 W := by
  constructor
  · intro x y
    obtain ⟨γ, hγ⟩ := hX.1 x.val y.val
    let c : ℝ → W := fun t =>
      if ht : t ∈ Set.Icc (0 : ℝ) 1 then ⟨γ t, hW.2 _ x.property _ y.property γ hγ t ht⟩
      else x
    have hc (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (c t).val = γ t := by
      simp only [c, dite_eq_left ht]
    refine ⟨c, Subtype.ext ((hc 0 (Set.left_mem_Icc.mpr zero_le_one)).trans hγ.1),
      Subtype.ext ((hc 1 (Set.right_mem_Icc.mpr zero_le_one)).trans hγ.2.1), ?_⟩
    intro s hs t ht
    change dist (c s).val (c t).val = |s - t| * dist x.val y.val
    rw [hc s hs, hc t ht, hγ.2.2 s hs t ht]
  · have liftSeg {x y : W} {γ : ℝ → W} (h : IsGeodesicSegment x y γ) :
        IsGeodesicSegment x.val y.val (fun t => (γ t).val) :=
      ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2.1, h.2.2⟩
    intro x y z γ η hγ hη
    exact hX.2 _ _ _ _ _ (liftSeg hγ) (liftSeg hη)

/-- A walk sees exactly the same distances on an invariant isometric copy. -/
theorem drift_of_equivariant_isometry {G X Y : Type*} [Group G]
    [MetricSpace X] [MetricSpace Y] [MulAction G X] [MulAction G Y]
    (f : Y → X) (hf : Isometry f) (he : ∀ (g : G) y, g • f y = f (g • y))
    {μ : FinSuppProb G} {o : Y} (h : HasPositiveDrift G X μ (f o)) :
    HasPositiveDrift G Y μ o := by
  have hw (n : ℕ) : walkExpectedDist μ (f o) n = walkExpectedDist μ o n := by
    unfold walkExpectedDist
    exact Finset.sum_congr rfl fun v _ => by rw [he, hf.dist_eq]
  simpa only [HasPositiveDrift, hw] using h

/-- Take the walk on the subgroup in the kernel. The zero slice intertwines the
restricted actions, so the drift transfers without a law of large numbers. -/
theorem exists_intermediate_angle {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [MulAction Γ X] {hact : IsGeometricAction Γ X} (hIn : TransverseInputs Γ X hact)
    (H : Subgroup Γ) (W : Set X) (e : ℝ → W → X)
    (β : H →* Multiplicative ℝ) (act : MulAction H W)
    (hna : ¬ IsAmenableGroup H) (hc : IsClosedConvex W)
    (hsq : ∀ t s (y z : W), dist (e t y) (e s z) ^ 2 = (t - s) ^ 2 + dist y.val z.val ^ 2)
    (he : ∀ (h : H) t (y : W), h.val • e t y = e (t + Multiplicative.toAdd (β h)) (act.smul h y))
    (hnf : ¬ ContainsFreeSubgroup2 H) (o : W) :
    ∃ ξ η : GeodesicRay o, 0 < titsAngle ξ η ∧ titsAngle ξ η < Real.pi := by
  obtain ⟨K, hKH, hfg, hKna, hβ⟩ := exists_fg_in_kernel H β hna
  let : MulAction H W := act
  let : MulAction K W := MulAction.compHom W (Subgroup.inclusion hKH)
  let : ProperSpace W := ProperSpace.of_isClosed hc.1
  have hiso : Isometry (e 0) := by
    apply Isometry.of_dist_eq
    intro y z
    have hd : dist (e 0 y) (e 0 z) ^ 2 = dist y z ^ 2 := by
      change _ = dist y.val z.val ^ 2
      simpa only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_add] using hsq 0 0 y z
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hd
  have heq (k : K) (y : W) : k • e 0 y = e 0 (k • y) := by
    have h := he (Subgroup.inclusion hKH k) 0 y
    rw [hβ k, show Multiplicative.toAdd (1 : Multiplicative ℝ) = 0 from rfl, add_zero] at h
    exact h
  have hki (k : K) : Isometry (fun y : W => k • y) := by
    apply Isometry.of_dist_eq
    intro y z
    rw [← hiso.dist_eq, ← heq, ← heq]
    exact ((hact.2.1 k.val).dist_eq _ _).trans (hiso.dist_eq y z)
  obtain ⟨μ, hsym, hgen⟩ := exists_symm_gen_prob hfg
  have hx := kesten_pos_drift_of_spectral_estimate hact hIn.kesten K (e 0 o) μ hfg hKna hsym hgen
  have hw := drift_of_equivariant_isometry (e 0) hiso heq hx
  have hmid : Real.pi / 2 ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  obtain ⟨ξ, η, hangle⟩ := hIn.sta26_full_angle K W o μ hfg (isCAT0_subtype hact.1 hc)
    hki hsym hgen hw (fun hf => hnf (containsFreeSubgroup2_of_le hKH hf))
    (Real.pi / 2) (Set.Ioo_subset_Icc_self hmid)
  exact ⟨ξ, η, hangle.symm ▸ hmid⟩

/-! ## Fixed-basepoint cones -/

/-- The cone quantifier in `HasAsymptoticConeCompactDimLE` asks for `Z : Type`.
Distances to a countable dense set give small codes even if the space lives higher. -/
private theorem small_space (Y : Type*) [MetricSpace Y] [ProperSpace Y] [Nonempty Y] :
    Small.{0} Y := by
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq Y
  apply small_of_injective (f := fun y : Y => fun n : ℕ => dist y (s n))
  intro y z h
  have he : (fun w => dist y w) = fun w => dist z w :=
    hs.equalizer (continuous_const.dist continuous_id) (continuous_const.dist continuous_id) h
  have := congrFun he z
  simpa using this

/-- Rescaled distances of two admissible sequences are bounded, so their ultralimit exists. -/
private theorem scaled_limit {Y : Type*} [MetricSpace Y] (o : Y)
    (ω : Ultrafilter ℕ) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (x y : ℕ → Y) (hx : ∃ C : ℝ, ∀ n, dist (x n) o ≤ C * r n)
    (hy : ∃ C : ℝ, ∀ n, dist (y n) o ≤ C * r n) :
    ∃ d : ℝ, Tendsto (fun n => (r n)⁻¹ * dist (x n) (y n)) ω (𝓝 d) := by
  obtain ⟨A, ha⟩ := hx
  obtain ⟨B, hb⟩ := hy
  let f := fun n => (r n)⁻¹ * dist (x n) (y n)
  have hf : ∀ n, f n ∈ Set.Icc 0 (A + B) := by
    intro n
    refine ⟨mul_nonneg (inv_nonneg.mpr (hr n).le) dist_nonneg, ?_⟩
    unfold f
    rw [inv_mul_le_iff₀ (hr n)]
    have h := dist_triangle (x n) o (y n)
    rw [dist_comm o] at h
    linarith [ha n, hb n]
  have hmem : ∀ᶠ n in (ω : Filter ℕ), f n ∈ Set.Icc 0 (A + B) := .of_forall hf
  obtain ⟨d, _, hd⟩ := isCompact_Icc.ultrafilter_le_nhds' (ω.map f)
    (show Set.Icc 0 (A + B) ∈ ω.map f from hmem)
  exact ⟨d, hd⟩

/-- The metric quotient map, transported to a small model. -/
private theorem small_metric_quotient (B : Type*) [PseudoMetricSpace B] [Small.{0} B] :
    ∃ (Z : Type) (_ : MetricSpace Z) (f : B → Z),
      Function.Surjective f ∧ ∀ x y, dist (f x) (f y) = dist x y := by
  have : Small.{0} (SeparationQuotient B) := small_of_surjective SeparationQuotient.surjective_mk
  let Z := Shrink.{0} (SeparationQuotient B)
  let e : SeparationQuotient B ≃ Z := equivShrink _
  let : MetricSpace Z := MetricSpace.induced e.symm e.symm.injective inferInstance
  refine ⟨Z, inferInstance, e ∘ SeparationQuotient.mk,
    e.surjective.comp SeparationQuotient.surjective_mk, ?_⟩
  intro x y
  change dist (e.symm (e (SeparationQuotient.mk x))) (e.symm (e (SeparationQuotient.mk y))) = _
  rw [e.symm_apply_apply, e.symm_apply_apply, SeparationQuotient.dist_mk]

/-- Construct a small fixed-basepoint cone by taking the metric quotient
of the pseudometric of rescaled ultralimits on admissible sequences. -/
theorem exists_cone {X : Type*} [MetricSpace X] (W : Set X) [ProperSpace W] (o : W)
    (ω : Ultrafilter ℕ) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop atTop) :
    ∃ (Z : Type) (_ : MetricSpace Z) (cls : (ℕ → W) → Z),
      IsAsymptoticCone W ω r (fun _ => o) Z cls := by
  classical
  let P : (ℕ → W) → Prop := fun x => ∃ C : ℝ, ∀ n, dist (x n) o ≤ C * r n
  let B := {x : ℕ → W // P x}
  have lim (x y : B) := scaled_limit o ω hr x.val y.val x.property y.property
  let D := fun x y => (lim x y).choose
  have hD (x y : B) : Tendsto (fun n => (r n)⁻¹ * dist (x.val n) (y.val n)) ω (𝓝 (D x y)) :=
    (lim x y).choose_spec
  let : PseudoMetricSpace B :=
    { dist := D
      dist_self := fun x => tendsto_nhds_unique (hD x x) (by simp)
      dist_comm := fun x y => tendsto_nhds_unique (hD x y) (by
        simpa only [dist_comm] using hD y x)
      dist_triangle := fun x y z => le_of_tendsto_of_tendsto' (hD x z)
        ((hD x y).add (hD y z)) (fun n => by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (inv_nonneg.mpr (hr n).le)) }
  have : Nonempty W := ⟨o⟩
  have : Small.{0} W := small_space W
  obtain ⟨Z, m, q, hsur, hq⟩ := small_metric_quotient B
  let base : B := ⟨fun _ => o, 0, by simp⟩
  let rep : (ℕ → W) → B := fun x => if h : P x then ⟨x, h⟩ else base
  have hrep (x : ℕ → W) (hx : P x) : rep x = ⟨x, hx⟩ := by simp only [rep, dite_eq_left hx]
  refine ⟨Z, m, q ∘ rep, hr, ht, ?_, ?_⟩
  · intro x y hx hy
    rw [Function.comp_apply, Function.comp_apply, hq, hrep x hx, hrep y hy]
    exact hD ⟨x, hx⟩ ⟨y, hy⟩
  · intro z
    obtain ⟨x, hx⟩ := hsur z
    refine ⟨x.val, x.property, ?_⟩
    rw [Function.comp_apply, hrep x.val x.property]
    exact hx

/-! ## The two distance formulas needed from the Euclidean Tits cone -/

section Chords

variable {Y : Type*} [MetricSpace Y] {o : Y}

/-- The half-chord on the rescaled unit sphere. -/
private noncomputable def chord (ξ η : GeodesicRay o) (t : Set.Ioi (0 : ℝ)) : ℝ :=
  dist (ξ ⟨t.val, t.property.le⟩) (η ⟨t.val, t.property.le⟩) / (2 * t.val)

private theorem ray_base (ξ : GeodesicRay o) (t : NNReal) : dist (ξ t) o = (t : ℝ) := by
  calc
    _ = dist (ξ t) (ξ 0) := by rw [ξ.map_zero']
    _ = _ := by rw [ξ.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)]

private theorem ray_segment (ξ : GeodesicRay o) (t : Set.Ioi (0 : ℝ)) :
    IsGeodesicSegment o (ξ ⟨t.val, t.property.le⟩)
      (fun u => ξ (u * t.val).toNNReal) := by
  refine ⟨by simp [ξ.map_zero'], ?_, fun s hs u hu => ?_⟩
  · simp only [one_mul]
    exact congrArg ξ (NNReal.eq (Real.coe_toNNReal _ t.property.le))
  · erw [ξ.dist_eq, dist_comm o, ray_base ξ, Real.coe_toNNReal _ (mul_nonneg hs.1 t.property.le),
      Real.coe_toNNReal _ (mul_nonneg hu.1 t.property.le), ← sub_mul, abs_mul,
      abs_of_nonneg t.property.le]
    rfl

private theorem monotone_chord (hY : IsCAT0 Y) (ξ η : GeodesicRay o) :
    Monotone (chord ξ η) := by
  intro s t hst
  have hs : 0 < s.val := s.property
  have ht : 0 < t.val := t.property
  have hu : s.val / t.val ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.le ht.le, (div_le_one ht).mpr hst⟩
  have h := dist_geodesic_le_of_same_origin hY (ray_segment ξ t) (ray_segment η t) hu
  have he : (s.val / t.val * t.val).toNNReal = ⟨s.val, hs.le⟩ := by
    rw [div_mul_cancel₀ _ ht.ne']
    exact NNReal.eq (Real.coe_toNNReal _ hs.le)
  rw [he] at h
  unfold chord
  exact (div_le_div_of_nonneg_right h (by positivity : 0 ≤ 2 * s.val)).trans_eq (by field_simp)

private theorem tendsto_chord (hY : IsCAT0 Y) (ξ η : GeodesicRay o) :
    Tendsto (chord ξ η) atTop (𝓝 (Real.sin (titsAngle ξ η / 2))) := by
  have hu (t : Set.Ioi (0 : ℝ)) : chord ξ η t ≤ 1 := by
    apply (div_le_one (mul_pos zero_lt_two t.property)).mpr
    apply (dist_triangle_right _ _ o).trans
    erw [ray_base ξ, ray_base η, two_mul]
    exact le_rfl
  have hb : BddAbove (Set.range (chord ξ η)) := ⟨1, by rintro _ ⟨t, rfl⟩; exact hu t⟩
  have hl : -1 ≤ ⨆ t, chord ξ η t :=
    le_ciSup_of_le hb ⟨1, zero_lt_one⟩ ((neg_nonpos.mpr zero_le_one).trans
      (div_nonneg dist_nonneg (mul_nonneg zero_le_two zero_le_one)))
  change Tendsto _ _ (𝓝 (Real.sin (2 * Real.arcsin (⨆ t, chord ξ η t) / 2)))
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin hl (ciSup_le hu)]
  exact tendsto_atTop_ciSup (monotone_chord hY ξ η) hb

end Chords

/-- The radial and equal-radius cases of the Euclidean Tits-cone embedding
([Kle99, §10.6], cf. Lemma 5.1(2)). They suffice for the collar.
The angular formula is proved using monotonicity of normalized chord lengths. -/
theorem ray_map {X : Type*} [MetricSpace X] {W : Set X} (hW : IsCAT0 W) (o : W)
    {ω : Ultrafilter ℕ} (hω : (ω : Filter ℕ) ≤ atTop)
    {r : ℕ → ℝ} {Z : Type*} [MetricSpace Z] {cls : (ℕ → W) → Z}
    (hc : IsAsymptoticCone W ω r (fun _ => o) Z cls) :
    ∃ F : ℝ → GeodesicRay o → Z,
      (∀ a b, 0 ≤ a → 0 ≤ b → ∀ ξ, dist (F a ξ) (F b ξ) = |a - b|) ∧
      (∀ ξ, F 0 ξ = cls (fun _ => o)) ∧
      ∀ a, 0 < a → ∀ ξ η, dist (F a ξ) (F a η) = 2 * a * Real.sin (titsAngle ξ η / 2) := by
  let x := fun a (ξ : GeodesicRay o) (n : ℕ) => ξ (a * r n).toNNReal
  have hadm {a : ℝ} (ha : 0 ≤ a) (ξ : GeodesicRay o) :
      ∃ C : ℝ, ∀ n, dist (x a ξ n) o ≤ C * r n := by
    refine ⟨a, fun n => ?_⟩
    unfold x
    rw [ray_base, Real.coe_toNNReal _ (mul_nonneg ha (hc.1 n).le)]
  have lim {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ξ η : GeodesicRay o) :
      Tendsto (fun n => (r n)⁻¹ * dist (x a ξ n) (x b η n)) ω
        (𝓝 (dist (cls (x a ξ)) (cls (x b η)))) :=
    hc.2.2.1 _ _ (hadm ha ξ) (hadm hb η)
  refine ⟨fun a ξ => cls (x a ξ), ?_, ?_, ?_⟩
  · intro a b ha hb ξ
    apply tendsto_nhds_unique (lim ha hb ξ ξ)
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    have hr := hc.1 n
    unfold x
    rw [ξ.dist_eq, Real.coe_toNNReal _ (mul_nonneg ha hr.le),
      Real.coe_toNNReal _ (mul_nonneg hb hr.le), ← sub_mul, abs_mul, abs_of_pos hr]
    field_simp
  · intro ξ
    simp [x, ξ.map_zero']
  · intro a ha ξ η
    let t : ℕ → Set.Ioi (0 : ℝ) := fun n => ⟨a * r n, mul_pos ha (hc.1 n)⟩
    have ht : Tendsto t (ω : Filter ℕ) atTop := by
      apply tendsto_atTop.2
      intro b
      exact ((hc.2.1.const_mul_atTop ha).mono_left hω).eventually (eventually_ge_atTop b.val)
    apply tendsto_nhds_unique (lim ha.le ha.le ξ η)
    apply (((tendsto_chord hW ξ η).comp ht).const_mul (2 * a)).congr'
    filter_upwards with n
    have hr := hc.1 n
    have hnn : (a * r n).toNNReal = ⟨(t n).val, (t n).property.le⟩ :=
      NNReal.eq (Real.coe_toNNReal _ (mul_pos ha hr).le)
    dsimp only [Function.comp_apply, x, chord]
    rw [hnn]
    dsimp only [t]
    field_simp

section Square

local notation "I" => Set.Icc (0 : ℝ) 1

/-- An angular segment of positive length less than π gives a compact square.
Stay in the radial interval [1,2] to avoid the collapsed vertex. -/
theorem square_in_cone {X : Type*} [MetricSpace X] {W : Set X} (hW : IsCAT0 W) (o : W)
    {ω : Ultrafilter ℕ} (hω : (ω : Filter ℕ) ≤ atTop)
    {r : ℕ → ℝ} {Z : Type*} [MetricSpace Z] {cls : (ℕ → W) → Z}
    (hc : IsAsymptoticCone W ω r (fun _ => o) Z cls)
    {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) (γ : I → GeodesicRay o)
    (hγ : ∀ s t, titsAngle (γ s) (γ t) = θ * |s.val - t.val|) :
    ∃ K : Set Z, IsCompact K ∧ Nonempty ((I × I) ≃ₜ K) := by
  obtain ⟨F, hrad, hzero, hang⟩ := ray_map hW o hω hc
  let R (s : I) := 1 + s.val
  have hR (s : I) : 0 < R s := add_pos_of_pos_of_nonneg zero_lt_one s.property.1
  let f := fun p : I × I => F (R p.1) (γ p.2)
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun q => tendsto_iff_dist_tendsto_zero.mpr ?_
    let g := fun p : I × I => |R p.1 - R q.1| +
      2 * R q.1 * Real.sin (θ * |p.2.val - q.2.val| / 2)
    have hg : Continuous g := by unfold g R; fun_prop
    refine squeeze_zero (fun _ => dist_nonneg) (g := g) (fun p => ?_) ?_
    · apply (dist_triangle (f p) (F (R q.1) (γ p.2)) (f q)).trans
      unfold f g
      rw [hrad _ _ (hR _).le (hR _).le, hang _ (hR _), hγ]
    · simpa [g] using hg.tendsto q
  have radius (p : I × I) : dist (f p) (cls (fun _ => o)) = R p.1 := by
    unfold f
    rw [← hzero (γ p.2), hrad _ _ (hR _).le le_rfl, sub_zero, abs_of_pos (hR _)]
  have hinj : Function.Injective f := by
    intro p q hpq
    have hr : R p.1 = R q.1 := by rw [← radius p, ← radius q, hpq]
    refine Prod.ext (Subtype.ext (add_left_cancel hr)) (Subtype.ext ?_)
    by_contra hne
    have hpos := mul_pos hθ (abs_pos.mpr (sub_ne_zero.mpr hne))
    have hb : |p.2.val - q.2.val| ≤ 1 := abs_le.mpr
      ⟨by linarith [p.2.property.1, q.2.property.2], by linarith [q.2.property.1, p.2.property.2]⟩
    have hlt := (mul_le_of_le_one_right hθ.le hb).trans_lt hπ
    have hsin := Real.sin_pos_of_pos_of_lt_pi (half_pos hpos) ((half_lt_self hpos).trans hlt)
    have hd := dist_eq_zero.mpr hpq
    unfold f at hd
    rw [hr, hang _ (hR _), hγ] at hd
    exact (mul_pos (mul_pos zero_lt_two (hR q.1)) hsin).ne' hd
  exact ⟨Set.range f, isCompact_range hcont, ⟨(hcont.isClosedEmbedding hinj).isEmbedding.toHomeomorph⟩⟩

end Square

/-- Pull an open refinement on the compact image back to its parameter space.
This direction is local so the module need not import `Carriers`. -/
private theorem dim_of_homeomorph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) {d : ℕ} (h : HasCoveringDimLE B d) : HasCoveringDimLE A d := by
  intro m U ho hc
  obtain ⟨n, V, hop, hcov, href, hord⟩ := h m (fun i => e.symm ⁻¹' U i)
    (fun i => (ho i).preimage e.symm.continuous) (fun b => hc (e.symm b))
  refine ⟨n, fun j => e ⁻¹' V j, fun j => (hop j).preimage e.continuous, fun a => hcov (e a),
    ?_, fun a => hord (e a)⟩
  intro j
  obtain ⟨i, hi⟩ := href j
  refine ⟨i, fun a ha => ?_⟩
  have hm : e.symm (e a) ∈ U i := hi ha
  simpa using hm

section Dimension

local notation "I" => Set.Icc (0 : ℝ) 1

/-- A refinement of order one is pairwise disjoint, so on a connected interval any
nonempty member covers the whole space. Apply this to a cover by two proper opens. -/
theorem interval_not_dim0 : ¬ HasCoveringDimLE I 0 := by
  classical
  let a : I := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let b : I := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  have hne : a ≠ b := fun h => zero_ne_one (congrArg Subtype.val h)
  let c : Fin 2 → I := fun i => if i = 0 then a else b
  let U := fun i => ({c i} : Set I)ᶜ
  have hcov (x : I) : ∃ i, x ∈ U i := by
    by_cases h : x = a
    · exact ⟨1, by simpa [U, c, h] using hne⟩
    · exact ⟨0, by simpa [U, c] using h⟩
  intro hd
  obtain ⟨n, V, ho, hc, hr, hm⟩ := hd 2 U (fun _ => isClosed_singleton.isOpen_compl) hcov
  have huniq {x : I} {j k : Fin n} (hj : x ∈ V j) (hk : x ∈ V k) : j = k :=
    Finset.card_le_one.mp (hm x) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  obtain ⟨j, hj⟩ := hc a
  have hclosed : IsClosed (V j) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨k, hk⟩ := hc x
    refine ⟨V k, ?_, ho k, hk⟩
    intro y hy hyj
    exact hx (huniq hy hyj ▸ hk)
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hfull : V j = Set.univ := IsClopen.eq_univ ⟨hclosed, ho j⟩ ⟨a, hj⟩
  obtain ⟨i, hi⟩ := hr j
  exact hi (show c i ∈ V j by rw [hfull]; trivial) rfl

noncomputable def cube_one_homeomorph :
    {v : EuclideanSpace ℝ (Fin 1) | ∀ i, v i ∈ I} ≃ₜ I where
  toFun v := ⟨v.val 0, v.property 0⟩
  invFun x := ⟨WithLp.toLp 2 (fun _ => x.val), fun _ => x.property⟩
  left_inv v := by
    apply Subtype.ext
    ext i
    exact congrArg (fun j => v.val j) (Subsingleton.elim 0 i)
  right_inv _ := rfl
  continuous_toFun := by
    exact ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
      (continuous_pi fun _ => continuous_subtype_val)

/-- Only this specialization of the existing Hurewicz product theorem is needed. -/
abbrev HurewiczInterval : Prop :=
  HasCoveringDimLE ({v : EuclideanSpace ℝ (Fin 1) | ∀ i, v i ∈ I} × I) 1 → HasCoveringDimLE I 0

/-- The two-dimensional Brouwer–Lebesgue obstruction follows from the (1,1)
case of the Hurewicz product theorem already used in `Carriers`. -/
theorem unit_square_not_dim1_of_hurewicz (hur : HurewiczInterval) :
    ¬ HasCoveringDimLE (I × I) 1 := by
  intro hd
  exact interval_not_dim0 (hur (dim_of_homeomorph
    (cube_one_homeomorph.prodCongr (Homeomorph.refl _)) hd))

/-- A cone dimension bound of one excludes a nondegenerate angular segment.
We only need the constant basepoint, the scales n+1 and one free ultrafilter. -/
theorem no_tits_arc {X : Type*} [MetricSpace X] {W : Set X} [ProperSpace W]
    (hur : HurewiczInterval) (hW : IsCAT0 W) (hd : HasAsymptoticConeCompactDimLE W 1)
    {o : W} {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) (γ : I → GeodesicRay o)
    (hγ : ∀ s t, titsAngle (γ s) (γ t) = θ * |s.val - t.val|) : False := by
  let r : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hr : ∀ n, 0 < r n := fun n => by unfold r; positivity
  have ht : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  obtain ⟨Z, m, cls, hcone⟩ := exists_cone W o (hyperfilter ℕ) hr ht
  obtain ⟨K, hK, ⟨e⟩⟩ := square_in_cone hW o Nat.hyperfilter_le_atTop hcone hθ hπ γ hγ
  have hdim := hd (hyperfilter ℕ) (fun _ hs => hs.notMem_hyperfilter) r (fun _ => o) Z cls hcone K hK
  exact unit_square_not_dim1_of_hurewicz hur (dim_of_homeomorph e hdim)

end Dimension

end Transverse

/-- Lemma 5.3, last step. Finite generation of the whole subgroup is unnecessary
because we extract a finitely generated subgroup of the kernel. -/
theorem sta26_transverse_dim0_free {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [MulAction Γ X] {hact : IsGeometricAction Γ X} (hIn : TransverseInputs Γ X hact)
    (hur : Transverse.HurewiczInterval)
    (H' : Subgroup Γ) (W₂ : Set X) (e : ℝ → W₂ → X)
    (β : H' →* Multiplicative ℝ) (act₂ : MulAction H' W₂)
    (hna : ¬ IsAmenableGroup H')
    (hc : IsClosedConvex W₂) (hne : W₂.Nonempty) (hd : HasAsymptoticConeCompactDimLE W₂ 1)
    (hsq : ∀ t₁ t₂ (y₁ y₂ : W₂),
      dist (e t₁ y₁) (e t₂ y₂) ^ 2 = (t₁ - t₂) ^ 2 + dist y₁.val y₂.val ^ 2)
    (he : ∀ (h : H') t (y : W₂), h.val • e t y =
      e (t + Multiplicative.toAdd (β h)) (act₂.smul h y)) :
    ContainsFreeSubgroup2 H' := by
  by_contra hnf
  obtain ⟨y, hy⟩ := hne
  obtain ⟨ξ, η, hθ, hπ⟩ := Transverse.exists_intermediate_angle hIn H' W₂ e β act₂ hna hc
    hsq he hnf ⟨y, hy⟩
  let : ProperSpace W₂ := ProperSpace.of_isClosed hc.1
  have hW := Transverse.isCAT0_subtype hact.1 hc
  obtain ⟨γ, hγ⟩ := CarrierPeriod.bh99_tits_arc W₂ hW _ ξ η hθ hπ
  exact Transverse.no_tits_arc hur hW hd hθ hπ γ hγ

end StrongTitsCAT0
