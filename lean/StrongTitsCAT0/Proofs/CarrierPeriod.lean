-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Proofs.CarrierLimits
public import StrongTitsCAT0.Proofs.CarrierAxis
public import StrongTitsCAT0.Proofs.Busemann

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace StrongTitsCAT0

open CarrierPeriod

namespace CarrierPeriod

open Filter Topology

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Intrinsic CAT(0) comparison on a closed convex subset. -/
lemma subtype_cat (hcat : IsCAT0 X) {U : Set X} (hU : IsClosedConvex U) :
    IsCAT0 U := by
  constructor
  · intro x y
    obtain ⟨γ, hγ⟩ := hcat.1 x.val y.val
    let δ : ℝ → U := fun t => if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      ⟨γ t, hU.2 _ x.property _ y.property γ hγ t ht⟩ else x
    have he (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (δ t).val = γ t := by simp only [δ, dite_eq_left ht]
    refine ⟨δ, Subtype.ext ((he _ (by norm_num)).trans hγ.1),
      Subtype.ext ((he _ (by norm_num)).trans hγ.2.1), fun s hs t ht => ?_⟩
    change dist (δ s).val (δ t).val = _
    rw [he s hs, he t ht]
    exact hγ.2.2 s hs t ht
  · intro x y z γ η hγ hη
    exact hcat.2 x.val y.val z.val (fun t => (γ t).val) (fun t => (η t).val)
      ⟨congrArg Subtype.val hγ.1, congrArg Subtype.val hγ.2.1, hγ.2.2⟩
      ⟨congrArg Subtype.val hη.1, congrArg Subtype.val hη.2.1, hη.2.2⟩

/-- Transfer the conclusion of 5.1(4) to the metric on the limit itself. -/
lemma intrinsic_bound {U : Set X} {Λ : ℝ}
    (h : ∀ f g : Plane → X, IsFlat 2 f → IsFlat 2 g →
      Set.range f ⊆ U → Set.range g ⊆ U →
      (∃ C : ℝ, ∀ u, dist (f u) (g u) ≤ C) →
      Metric.infDist (f 0) (Set.range g) ≤ Λ) : ParallelBound U Λ := by
  intro f g hf hg hfg
  let i : U → X := Subtype.val
  have hi : Isometry i := isometry_subtype_coe
  apply le_trans _ (h (i ∘ f) (i ∘ g) (hi.comp hf) (hi.comp hg)
    (Set.range_subset_iff.mpr fun u => (f u).property)
    (Set.range_subset_iff.mpr fun u => (g u).property) hfg)
  apply (Metric.le_infDist (Set.range_nonempty _)).mpr
  rintro _ ⟨u, rfl⟩
  exact Metric.infDist_le_dist_of_mem (Set.mem_range_self (f := g) u)

/-- The shift of a fixed vector becomes defined in the half-plane at large height. -/
noncomputable def raised (h : ℝ) (u : Plane) : HalfPlane :=
  if hu : 0 ≤ (xy 0 h + u) 1 then ⟨xy 0 h + u, hu⟩ else origin

lemma eventually_raised {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (u : Plane) :
    ∀ᶠ n in atTop, (raised (h n) u).val = xy 0 (h n) + u := by
  filter_upwards [hh.eventually (eventually_ge_atTop (-u 1))] with n hn
  have hu : 0 ≤ (xy 0 (h n) + u) 1 := by
    change 0 ≤ h n + u 1
    linarith
  simp only [raised, dite_eq_left hu]

/-- Concrete finite portion of an exit ray, parametrized about its exit time.
Only a uniform error on the indicated interval is needed for parallelism. -/
def ExitWindow (H : HalfPlane → Y) (v : Plane) (A B h : ℝ) (n : ℕ) : Prop :=
  ∃ L : ℝ → Y,
    (∀ s t : ℝ, |s| ≤ n → |t| ≤ n → dist (L s) (L t) = |s - t|) ∧
    (∀ z, A ≤ dist (L 0) (H z)) ∧
    ∀ s : ℝ, |s| ≤ n → ∀ z : HalfPlane, z.val = xy 0 h + s • v →
      dist (L s) (H z) ≤ B

/-- All sufficiently high horizontal slices carry an exit on each prescribed scale. -/
def HighExits (H : HalfPlane → Y) (A : ℝ) : Prop :=
  ∃ B : ℝ, ∀ v ∈ branchDirections H, ∀ n : ℕ,
    ∀ᶠ h : ℝ in atTop, ExitWindow H v A B h n

/-- A common ultrafilter on the extracted subsequence keeps every evaluation of the
half-plane and all the parametrized exit rays synchronized. -/
private noncomputable def ω : Ultrafilter ℕ := Ultrafilter.of atTop

private lemma omega_le : (ω : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

/-- Local Hausdorff convergence puts each bounded sequence's ultralimit in the carrier. -/
private lemma limit_mem [ProperSpace X] {U : Set X} (hU : IsClosed U) (hne : U.Nonempty)
    {D : ℕ → Set X} (hLH : LocalHausdorffTendsto D U)
    (x : ℕ → X) (hx : ∀ n, x n ∈ D n) (p : X) (R : ℝ)
    (hb : ∀ᶠ n in (ω : Filter ℕ), dist (x n) p ≤ R) :
    ∃ z : U, Tendsto x (ω : Filter ℕ) (𝓝 z.val) := by
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall p R).ultrafilter_le_nhds (ω.map x)
    (le_principal_iff.mpr (mem_map.mpr hb))
  have ht : Tendsto x (ω : Filter ℕ) (𝓝 z) := hz
  suffices z ∈ U from ⟨⟨z, this⟩, ht⟩
  apply (hU.mem_iff_infDist_zero hne).mpr
  apply le_antisymm _ Metric.infDist_nonneg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := hLH z 0 (ε / 2) (by linarith)
  obtain ⟨n, hn, hn'⟩ := (((eventually_ge_atTop N).filter_mono omega_le).and
    (Metric.tendsto_nhds.mp ht (ε / 2) (by linarith))).exists
  have ha := (abs_lt.mp (hN n hn z (Metric.mem_closedBall_self le_rfl))).1
  have hb' : Metric.infDist z (D n) ≤ dist z (x n) := Metric.infDist_le_dist_of_mem (hx n)
  rw [dist_comm] at hb'
  linarith

private lemma nonparallel {v w : Plane} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hv' : 0 < v 1) (hw' : 0 < w 1) (hne : v ≠ w) :
    ¬ ∃ c : ℝ, v = c • w := by
  rintro ⟨c, rfl⟩
  change 0 < c * w 1 at hv'
  have hc : 0 < c := pos_of_mul_pos_left hv' hw'.le
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, hw, mul_one] at hv
  exact hne (by rw [hv, one_smul])

section Limits

variable [ProperSpace X] {U : Set X} {ρ : ℕ → Y → X}
    {H : HalfPlane → Y} {h : ℕ → ℝ} {p : X} {R : ℝ}

/-- Pass from translated half-planes to a full 2-flat in the local Hausdorff limit. -/
private lemma limit_flat (hU : IsClosedConvex U) (hne : U.Nonempty)
    (hLH : LocalHausdorffTendsto (fun n => Set.range (ρ n)) U)
    (hi : ∀ n, Isometry (ρ n)) (hH : Isometry H) (hh : Tendsto h atTop atTop)
    (hb : ∀ n, dist (ρ n (H (raised (h n) 0))) p ≤ R) :
    ∃ F : Plane → U, IsFlat 2 F ∧ dist (F 0).val p ≤ R ∧
      ∀ u, Tendsto (fun n => ρ n (H (raised (h n) u))) (ω : Filter ℕ) (𝓝 (F u).val) := by
  let f := fun n u => ρ n (H (raised (h n) u))
  have hd (u v : Plane) : ∀ᶠ n in atTop, dist (f n u) (f n v) = dist u v := by
    filter_upwards [eventually_raised hh u, eventually_raised hh v] with n hu hv
    dsimp only [f]
    rw [(hi n).dist_eq, hH.dist_eq, Subtype.dist_eq, hu, hv, dist_add_left]
  have he (u : Plane) : ∃ z : U, Tendsto (fun n => f n u) (ω : Filter ℕ) (𝓝 z.val) := by
    apply limit_mem hU.1 hne hLH _ (fun n => Set.mem_range_self _) p (dist u 0 + R)
    filter_upwards [(hd u 0).filter_mono omega_le] with n hn
    exact (dist_triangle (f n u) (f n 0) p).trans (add_le_add hn.le (hb n))
  choose F hF using he
  refine ⟨F, Isometry.of_dist_eq (fun u v => ?_), ?_, hF⟩
  · exact tendsto_nhds_unique ((hF u).dist (hF v))
      (tendsto_const_nhds.congr' (((hd u v).filter_mono omega_le).mono fun _ h => h.symm))
  · exact le_of_tendsto ((hF 0).dist tendsto_const_nhds) (Eventually.of_forall hb)

/-- The same filter produces a complete line in the *same* limit carrier. At its
origin it stays at least A away from every point of the full limiting flat. -/
private lemma limit_line (hU : IsClosedConvex U) (hne : U.Nonempty)
    (hLH : LocalHausdorffTendsto (fun n => Set.range (ρ n)) U)
    (hi : ∀ n, Isometry (ρ n)) (hh : Tendsto h atTop atTop)
    (F : Plane → U)
    (hF : ∀ u, Tendsto (fun n => ρ n (H (raised (h n) u))) (ω : Filter ℕ) (𝓝 (F u).val))
    {v : Plane} {A B : ℝ} (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hex : ∀ n, ExitWindow H v A B (h n) (φ n)) :
    ∃ L : ℝ → U, IsGeodesicLine L ∧ A ≤ Metric.infDist (L 0) (Set.range F) ∧
      ∀ s : ℝ, dist (L s) (F (s • v)) ≤ B := by
  unfold ExitWindow at hex
  choose l hl ha hb using hex
  let y := fun n s => ρ n (l n s)
  have hlarge (s : ℝ) : ∀ᶠ n in atTop, |s| ≤ (φ n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop _)
  have hnear (s : ℝ) : ∀ᶠ n in atTop,
      dist (y n s) (ρ n (H (raised (h n) (s • v)))) ≤ B := by
    filter_upwards [hlarge s, eventually_raised hh (s • v)] with n hn hn'
    dsimp only [y]
    rw [(hi n).dist_eq]
    exact hb n s hn _ hn'
  have he (s : ℝ) : ∃ z : U, Tendsto (fun n => y n s) (ω : Filter ℕ) (𝓝 z.val) := by
    -- A fixed evaluation of the approximating flat is bounded on our ultrafilter.
    obtain ⟨p, hp⟩ : ∃ p : X, Tendsto (fun n => ρ n (H (raised (h n) (s • v))))
        (ω : Filter ℕ) (𝓝 p) := ⟨_, hF _⟩
    apply limit_mem hU.1 hne hLH _ (fun n => Set.mem_range_self _) p (B + 1)
    filter_upwards [(hnear s).filter_mono omega_le, Metric.tendsto_nhds.mp hp 1 one_pos]
      with n hn hn'
    exact (dist_triangle _ _ _).trans (add_le_add hn hn'.le)
  choose L hL using he
  refine ⟨L, fun s t => ?_, ?_, fun s => ?_⟩
  · apply tendsto_nhds_unique ((hL s).dist (hL t))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hlarge s).filter_mono omega_le, (hlarge t).filter_mono omega_le]
      with n hs ht
    dsimp only [y]
    rw [(hi n).dist_eq, hl n s t hs ht]
  · apply (Metric.le_infDist (Set.range_nonempty _)).mpr
    rintro _ ⟨u, rfl⟩
    apply ge_of_tendsto ((hL 0).dist (hF u))
    filter_upwards with n
    dsimp only [y]
    rw [(hi n).dist_eq]
    exact ha n _
  · exact le_of_tendsto ((hL s).dist (hF _)) ((hnear s).filter_mono omega_le)

end Limits

/-- The local Hausdorff compactness and uniform bound needed for recentering. The
isometric maps need not take the carrier onto itself. -/
def Recenter (Y X : Type*) [MetricSpace Y] [MetricSpace X] (Λ : ℝ) : Prop :=
  ∃ (p : X) (R : ℝ), ∀ y : ℕ → Y, ∃ (φ : ℕ → ℕ) (ρ : ℕ → Y → X) (U : Set X),
    StrictMono φ ∧ (∀ n, Isometry (ρ n)) ∧ (∀ n, dist (ρ n (y (φ n))) p ≤ R) ∧
    IsClosedConvex U ∧ U.Nonempty ∧
    LocalHausdorffTendsto (fun n => Set.range (ρ n)) U ∧ ParallelBound U Λ

/-- The recentering step for the carrier. The translates are ambient, even if the
isometry witnessing periodicity is defined only on W. -/
lemma recenter_carrier {Γ : Type*} [Group Γ] [ProperSpace X] [Nonempty X] [MulAction Γ X]
    (hact : IsGeometricAction Γ X) {W : Set X} (hW : IsClosedConvex W) {Λ : ℝ}
    (hΛ : ∀ (g : ℕ → Γ) (U : Set X), IsClosedConvex U → U.Nonempty →
      LocalHausdorffTendsto (fun n => (fun x : X => g n • x) '' W) U →
      ∀ f k : Plane → X, IsFlat 2 f → IsFlat 2 k → Set.range f ⊆ U → Set.range k ⊆ U →
        (∃ C : ℝ, ∀ u, dist (f u) (k u) ≤ C) → Metric.infDist (f 0) (Set.range k) ≤ Λ) :
    Recenter W X Λ := by
  obtain ⟨K, hK, hcover⟩ := hact.2.2.2
  let p : X := Classical.arbitrary X
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall p
  refine ⟨p, R, fun y => ?_⟩
  have hm (n : ℕ) : ∃ g : Γ, dist (g • (y n).val) p ≤ R := by
    obtain ⟨g, k, hk, he⟩ := hcover (y n).val
    refine ⟨g⁻¹, ?_⟩
    rw [← he, inv_smul_smul]
    exact hR hk
  choose g hg using hm
  let x n := g n • (y n).val
  obtain ⟨φ, U, hφ, hU, hne, hLH⟩ := local_hausdorff_subseq_of_bounded hact W hW g x
    (fun n => ⟨_, (y n).property, rfl⟩)
    ⟨p, R, fun n => (dist_comm p (x n)).le.trans (hg n)⟩
  refine ⟨φ, fun n w => g (φ n) • w.val, U, hφ,
    fun n => (hact.2.1 _).comp isometry_subtype_coe, fun n => hg _, hU, hne, ?_,
    intrinsic_bound (hΛ (g ∘ φ) U hU hne hLH)⟩
  simpa only [Set.image_eq_range] using hLH

/-- For the whole space, any cocompact family of isometries suffices. -/
lemma recenter_univ (K : Set X) (hK : IsCompact K) (p : X)
    (hc : ∀ x : X, ∃ g : X ≃ᵢ X, g x ∈ K) {Λ : ℝ} (hΛ : ParallelBound X Λ) :
    Recenter X X Λ := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall p
  refine ⟨p, R, fun y => ?_⟩
  choose g hg using fun n => hc (y n)
  refine ⟨id, fun n => g n, Set.univ, strictMono_id, fun n => (g n).isometry,
    fun n => hR (hg n), ⟨isClosed_univ, fun _ _ _ _ _ _ _ _ => trivial⟩, ⟨p, trivial⟩,
    ?_, intrinsic_bound (fun f k hf hk _ _ => hΛ f k hf hk)⟩
  intro x r ε hε
  refine ⟨0, fun n _ z _ => ?_⟩
  dsimp only
  rw [(g n).surjective.range_eq, sub_self, abs_zero]
  exact hε

/-- The new limiting and packing argument of 5.2, separated from the exit construction. -/
theorem finite_of_high_exits [ProperSpace X] (hcat : IsCAT0 X)
    (hPeriod : CarrierPeriodInputs X) {Λ : ℝ} (hr : Recenter Y X Λ)
    (H : HalfPlane → Y) (hH : Isometry H) (hex : HighExits H (Λ + 2)) :
    (branchDirections H).Finite := by
  classical
  obtain ⟨B, hB⟩ := hex
  obtain ⟨p, R, hr⟩ := hr
  obtain ⟨N, hN⟩ := lemma_5_2_properness_packing p (B + R)
  by_contra hinf
  obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
  have he (n : ℕ) : ∃ h : ℝ, n ≤ h ∧ ∀ v ∈ S, ExitWindow H v (Λ + 2) B h n := by
    have ha : ∀ᶠ h : ℝ in atTop, ∀ v ∈ S, ExitWindow H v (Λ + 2) B h n :=
      (eventually_all_finset S).mpr fun v hv => hB v (hS hv) n
    exact ((eventually_ge_atTop (n : ℝ)).and ha).exists
  choose h hh he using he
  obtain ⟨φ, ρ, U, hφ, hi, hb, hU, hne, hLH, hΛ⟩ :=
    hr (fun n => H (raised (h n) 0))
  have htop : Tendsto (h ∘ φ) atTop atTop :=
    (tendsto_atTop_mono hh tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop
  obtain ⟨F, hf, h0, hF⟩ := limit_flat hU hne hLH hi hH htop hb
  have hlines (v : S) := limit_line hU hne hLH hi htop F hF φ hφ
    (fun n => he (φ n) v v.property)
  choose L hL hd hpar using hlines
  let : ProperSpace U := ProperSpace.of_isClosed hU.1
  let x (v : S) : X := (L v 0).val
  have hsep (v w : S) (hvw : v ≠ w) : 2 ≤ dist (x v) (x w) := by
    obtain ⟨hv, hv', _⟩ := hS v.property
    obtain ⟨hw, hw', _⟩ := hS w.property
    exact hPeriod.sta26_separation U (subtype_cat hcat hU) hΛ F hf v w hv hw
      (nonparallel hv hw hv' hw' (fun e => hvw (Subtype.ext e))) _ _ (hd v)
      (L v) (hL v) rfl ⟨B, hpar v⟩ (L w) (hL w) rfl ⟨B, hpar w⟩
  have hx : Function.Injective x := by
    intro v w heq
    by_contra hn
    have := hsep v w hn
    rw [heq, dist_self] at this
    norm_num at this
  have hle : (S.attach.image x).card ≤ N := by
    apply hN
    · intro z hz
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
      have hb' := hpar v 0
      rw [zero_smul] at hb'
      exact (dist_triangle (x v) (F 0).val p).trans (add_le_add hb' h0)
    · intro z hz z' hz' hne'
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz'
      exact hsep v w (fun e => hne' (congrArg x e))
  rw [Finset.card_image_of_injective _ hx, Finset.card_attach, hcard] at hle
  exact Nat.not_succ_le_self N hle

/-! ### Projections and the prior exit construction (STA26, Proposition 2.8)

The following nearest-point helpers and convexity proof are adapted from the companion
development in `SubgroupsCAT0Tits.Proofs.PeriodicHalfPlane`. -/

private lemma flat_segment {H : HalfPlane → Y} (hH : Isometry H) (u v : HalfPlane) :
    ∃ δ : ℝ → Y, IsGeodesicSegment (H u) (H v) δ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ z : HalfPlane, z.val = (1 - t) • u.val + t • v.val ∧
        δ t = H z := by
  let δ : ℝ → Y := fun s =>
    if hs : s ∈ Set.Icc (0 : ℝ) 1 then
      H ⟨(1 - s) • u.1 + s • v.1, by
        change 0 ≤ ((1 - s) • u.1 + s • v.1) 1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg (by linarith [hs.2]) u.2) (mul_nonneg hs.1 v.2)⟩
    else H u
  have hδ : IsGeodesicSegment (H u) (H v) δ := by
    refine ⟨by simp [δ], by simp [δ], fun s₁ hs₁ s₂ hs₂ => ?_⟩
    simp only [δ, hs₁, hs₂, ↓reduceDIte]
    rw [hH.dist_eq, hH.dist_eq]
    change dist ((1 - s₁) • u.1 + s₁ • v.1) ((1 - s₂) • u.1 + s₂ • v.1) =
      |s₁ - s₂| * dist u.1 v.1
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : ((1 - s₁) • u.1 + s₁ • v.1) - ((1 - s₂) • u.1 + s₂ • v.1) =
        (s₁ - s₂) • (v.1 - u.1) := by module
    rw [hsub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
  refine ⟨δ, hδ, fun t ht => ?_⟩
  simp only [δ, ht, ↓reduceDIte]
  exact ⟨_, rfl, rfl⟩

/-- Closedness and geodesic convexity of the image of a flat half-plane `H : HalfPlane → X`. -/
lemma isClosedConvex_range_halfPlane {X : Type*} [MetricSpace X] (hcat : IsCAT0 X)
    {H : HalfPlane → X} (hH : Isometry H) :
    IsClosedConvex (Set.range H) := by
  have hclosed_H : IsClosed {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 1} :=
    isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have : CompleteSpace HalfPlane := hclosed_H.completeSpace_coe
  refine ⟨hH.isClosedEmbedding.isClosed_range, ?_⟩
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ γ hγ t ht
  obtain ⟨δ, hδ, he⟩ := flat_segment hH u v
  obtain ⟨z, _, hz⟩ := he t ht
  refine ⟨z, hz.symm.trans ?_⟩
  exact dist_le_zero.mp (by simpa using dist_geodesic_le_of_same_origin hcat hδ hγ ht)

private noncomputable def rayAt {o : Y} (ξ : GeodesicRay o) (s : ℝ) :=
  ξ s.toNNReal

private lemma rayAt_dist {o : Y} (ξ : GeodesicRay o) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) : dist (rayAt ξ s) (rayAt ξ t) = |s - t| := by
  rw [rayAt, rayAt, ξ.dist_eq, Real.coe_toNNReal _ hs, Real.coe_toNNReal _ ht]

private lemma angle_bound {o : Y} (ξ η : GeodesicRay o) {d : ℝ} (hd : 0 ≤ d)
    (he : titsAngle ξ η = d) {t : ℝ} (ht : 0 ≤ t) :
    dist (rayAt ξ t) (rayAt η t) ≤ t * d := by
  have h := dist_rays_le_two_mul_sin_half_titsAngle ξ η t.toNNReal
  rw [he, Real.coe_toNNReal _ ht] at h
  have hsin := mul_le_mul_of_nonneg_left (Real.sin_le (show 0 ≤ d / 2 by positivity)) ht
  exact h.trans (by linarith)

private lemma affine_seg {Z : Type*} [MetricSpace Z] (f : ℝ → Z) (a b : ℝ)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (f (a + s * b)) (f (a + t * b)) = |(a + s * b) - (a + t * b)|) :
    IsGeodesicSegment (f a) (f (a + b)) (fun t => f (a + t * b)) := by
  refine ⟨by simp, by simp, fun s hs t ht => ?_⟩
  have hd := hf 0 (by norm_num) 1 (by norm_num)
  simp only [zero_mul, add_zero, one_mul] at hd
  rw [hf s hs t ht, hd, show a + s * b - (a + t * b) = (s - t) * b by ring,
    show a - (a + b) = -b by ring, abs_mul, abs_neg]

private lemma ray_seg {o : Y} (ξ : GeodesicRay o) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ a + b) :
    IsGeodesicSegment (rayAt ξ a) (rayAt ξ (a + b)) (fun t => rayAt ξ (a + t * b)) := by
  have h (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ a + t * b := by
    nlinarith [ht.1, ht.2]
  exact affine_seg _ _ _ fun s hs t ht => rayAt_dist ξ (h s hs) (h t ht)

section ExitTime

variable [ProperSpace Y] {o : Y} {C : Set Y}

/-- A ray based in C has nondecreasing ratio of distance to C over time. -/
private lemma dist_ratio (hcat : IsCAT0 Y) (hC : IsClosedConvex C) (ho : o ∈ C)
    (ξ : GeodesicRay o) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    Metric.infDist (rayAt ξ s) C * t ≤ s * Metric.infDist (rayAt ξ t) C := by
  let q := nearestProj hC.1 ⟨o, ho⟩ (rayAt ξ t)
  have hq : q ∈ C := nearestProj_mem _ _ _
  obtain ⟨η, hη⟩ := hcat.1 o q
  have hu : s / t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hs ht.le, (div_le_one ht).mpr hst⟩
  have hγ := ray_seg ξ 0 t le_rfl (by linarith)
  have h0 : rayAt ξ 0 = o := by simp [rayAt, ξ.map_zero']
  rw [h0, zero_add] at hγ
  have h := dist_geodesic_le_of_same_origin hcat hγ hη hu
  have heq : dist (rayAt ξ t) q = Metric.infDist (rayAt ξ t) C :=
    dist_nearestProj_eq_infDist hC.1 ⟨o, ho⟩ _
  rw [zero_add, div_mul_cancel₀ _ ht.ne', heq] at h
  have hp := (Metric.infDist_le_dist_of_mem (hC.2 o ho q hq η hη _ hu)).trans h
  rwa [div_mul_eq_mul_div, le_div_iff₀ ht] at hp

private lemma exit_time (hcat : IsCAT0 Y) (hC : IsClosedConvex C) (ho : o ∈ C)
    (ξ : GeodesicRay o) (hout : ∃ t : NNReal, ξ t ∉ C) {A : ℝ} (hA : 0 < A) :
    ∃ t : ℝ, 0 < t ∧ Metric.infDist (rayAt ξ t) C = A := by
  obtain ⟨s, hs⟩ := hout
  have hpos : 0 < Metric.infDist (ξ s) C :=
    lt_of_le_of_ne Metric.infDist_nonneg
      (Ne.symm fun e => hs ((hC.1.mem_iff_infDist_zero ⟨o, ho⟩).mpr e))
  obtain ⟨n, hn⟩ := exists_nat_gt (max (s : ℝ) ((s : ℝ) * A / Metric.infDist (ξ s) C))
  have hlt : (s : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn' := (div_lt_iff₀ hpos).mp ((le_max_right _ _).trans_lt hn)
  have h := dist_ratio hcat hC ho ξ (s := (s : ℝ)) s.property hlt.le (lt_of_le_of_lt s.property hlt)
  have hs' : rayAt ξ s = ξ s := by simp [rayAt]
  rw [hs'] at h
  have hbig : A ≤ Metric.infDist (rayAt ξ n) C := by
    by_contra! hlt'
    rw [mul_comm] at h
    exact (not_le_of_gt hn') (h.trans (mul_le_mul_of_nonneg_left hlt'.le s.property))
  have hcont : Continuous (fun t : ℝ => Metric.infDist (rayAt ξ t) C) :=
    (Metric.continuous_infDist_pt (s := C)).comp
      (ξ.toContinuousMap.continuous.comp continuous_real_toNNReal)
  have hzero : Metric.infDist (rayAt ξ 0) C = 0 :=
    Metric.infDist_zero_of_mem (by simpa [rayAt, ξ.map_zero'] using ho)
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (Nat.cast_nonneg n) hcont.continuousOn
    (show A ∈ Set.Icc _ _ from ⟨hzero.le.trans hA.le, hbig⟩)
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, he⟩
  rintro rfl
  exact hA.ne (hzero.symm.trans he)

end ExitTime

section Arc

variable [ProperSpace Y] {o : Y} {C : Set Y} {ε A : ℝ}
  {α : ℝ → GeodesicRay o}

/-- The reciprocal exit times, scaled by A, are 1-Lipschitz on the punctured arc. -/
private lemma exit_slope (hcat : IsCAT0 Y) (hC : IsClosedConvex C) (ho : o ∈ C)
    (hA : 0 < A) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (ξ η : GeodesicRay o)
    (hx : Metric.infDist (rayAt ξ t) C = A) (hy : Metric.infDist (rayAt η u) C = A)
    {d : ℝ} (hd : 0 ≤ d) (he : titsAngle ξ η = d) : A / t - A / u ≤ d := by
  rcases le_total t u with htu | hut
  · have h := dist_ratio hcat hC ho ξ ht.le htu hu
    rw [hx] at h
    have hxy : Metric.infDist (rayAt ξ u) C ≤ A + u * d := by
      rw [← hy]
      exact Metric.infDist_le_infDist_add_dist.trans (add_le_add le_rfl
        (angle_bound ξ η hd he hu.le))
    rw [div_sub_div _ _ ht.ne' hu.ne', div_le_iff₀ (mul_pos ht hu)]
    linarith [mul_le_mul_of_nonneg_left hxy ht.le]
  · exact (sub_nonpos.mpr (div_le_div_of_nonneg_left hA.le hu hut)).trans hd

/-- Positive exit times vary continuously along the punctured Tits arc. -/
private lemma exit_times (hcat : IsCAT0 Y) (hC : IsClosedConvex C) (ho : o ∈ C)
    (hA : 0 < A)
    (hang : ∀ r ∈ Set.Icc (0 : ℝ) ε, ∀ s ∈ Set.Icc (0 : ℝ) ε,
      titsAngle (α r) (α s) = |r - s|)
    (hout : ∀ r ∈ Set.Ioc (0 : ℝ) ε, ∃ t : NNReal, α r t ∉ C) :
    ∃ T : ℝ → ℝ, ContinuousOn T (Set.Ioc 0 ε) ∧
      ∀ r ∈ Set.Ioc (0 : ℝ) ε, 0 < T r ∧ Metric.infDist (rayAt (α r) (T r)) C = A := by
  have he (r : ℝ) : ∃ t : ℝ, 0 < t ∧
      (r ∈ Set.Ioc (0 : ℝ) ε → Metric.infDist (rayAt (α r) t) C = A) := by
    by_cases hr : r ∈ Set.Ioc (0 : ℝ) ε
    · obtain ⟨t, ht, h⟩ := exit_time hcat hC ho _ (hout r hr) hA
      exact ⟨t, ht, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => (hr h).elim⟩
  choose T hT hhit using he
  have hle (r : ℝ) (hr : r ∈ Set.Ioc 0 ε) (s : ℝ) (hs : s ∈ Set.Ioc 0 ε) :
      A / T r - A / T s ≤ |r - s| :=
    exit_slope hcat hC ho hA (hT r) (hT s) _ _ (hhit r hr) (hhit s hs)
      (abs_nonneg _) (hang r ⟨hr.1.le, hr.2⟩ s ⟨hs.1.le, hs.2⟩)
  have hl : LipschitzOnWith 1 (fun r => A / T r) (Set.Ioc 0 ε) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr s hs
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    have hsr := hle s hs r hr
    rw [abs_sub_comm] at hsr
    exact abs_le.mpr ⟨by linarith, hle r hr s hs⟩
  refine ⟨T, ?_, fun r hr => ⟨hT r, hhit r hr⟩⟩
  have hc : ContinuousOn (fun r => A / (A / T r)) (Set.Ioc 0 ε) :=
    continuousOn_const.div hl.continuousOn fun r _ => (div_pos hA (hT r)).ne'
  exact hc.congr fun r _ => by dsimp only; field_simp

omit [ProperSpace Y] in
/-- The evaluation map along the exit times is continuous. -/
private lemma exit_cont
    (hang : ∀ r ∈ Set.Icc (0 : ℝ) ε, ∀ s ∈ Set.Icc (0 : ℝ) ε,
      titsAngle (α r) (α s) = |r - s|)
    {T : ℝ → ℝ} (hc : ContinuousOn T (Set.Ioc 0 ε))
    (hT : ∀ r ∈ Set.Ioc 0 ε, 0 < T r) :
    ContinuousOn (fun r => rayAt (α r) (T r)) (Set.Ioc 0 ε) := by
  intro r hr
  have h0 : Tendsto (fun s => dist (T s) (T r) + T r * dist s r)
      (𝓝[Set.Ioc 0 ε] r) (𝓝 0) := by
    simpa using ((hc r hr).dist (tendsto_const_nhds (x := T r))).add
      ((tendsto_const_nhds (x := T r)).mul
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioc 0 ε) (a := r))).dist
          (tendsto_const_nhds (x := r))))
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin, h0.eventually (gt_mem_nhds hδ)] with s hs h
  refine lt_of_le_of_lt ((dist_triangle _ (rayAt (α s) (T r)) _).trans ?_) h
  rw [Real.dist_eq, Real.dist_eq, rayAt_dist _ (hT s hs).le (hT r hr).le]
  exact add_le_add le_rfl (angle_bound _ _ (abs_nonneg _)
    (hang s ⟨hs.1.le, hs.2⟩ r ⟨hr.1.le, hr.2⟩) (hT r hr).le)

end Arc

private lemma proj_to_plane [ProperSpace Y] (hcat : IsCAT0 Y)
    {H : HalfPlane → Y} (hH : Isometry H) :
    ∃ P : Y → HalfPlane, Continuous P ∧
      ∀ x, dist x (H (P x)) = Metric.infDist x (Set.range H) := by
  have hC := isClosedConvex_range_halfPlane hcat hH
  have hne : (Set.range H).Nonempty := ⟨_, Set.mem_range_self origin⟩
  choose P hP using fun x => nearestProj_mem hC.1 hne x
  have hp : LipschitzWith 1 P := by
    apply LipschitzWith.mk_one
    intro x y
    rw [← hH.dist_eq, hP, hP]
    exact nearestProj_lipschitz hcat hC hne x y
  exact ⟨P, hp.continuous, fun x => by rw [hP]; exact dist_nearestProj_eq_infDist _ _ _⟩

private lemma norm_sq (v : Plane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [sq_abs]

private lemma height_le_dist (p q : Plane) : p 1 - q 1 ≤ dist p q := by
  rw [dist_eq_norm]
  have h := norm_sq (p - q)
  simp only [PiLp.sub_apply] at h
  nlinarith [sq_nonneg (p 0 - q 0), norm_nonneg (p - q)]

/-- A point of the ideal ray in the model half-plane. -/
private noncomputable def radial (v : Plane) (hv : 0 < v 1) {t : ℝ} (ht : 0 ≤ t) : HalfPlane :=
  ⟨t • v, by simpa using mul_nonneg ht hv.le⟩

/-- Choose the very same height for all directions, with any prescribed angular
accuracy. The threshold height can depend on the direction and the accuracy. -/
private lemma high_projections [ProperSpace Y] (hcat : IsCAT0 Y)
    {H : HalfPlane → Y} (hH : Isometry H)
    {A : ℝ} (hA : 0 < A) {v : Plane} (hv : v ∈ branchDirections H)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in atTop, ∃ (ξ : GeodesicRay (H origin)) (t : ℝ) (q : HalfPlane),
      0 < t ∧ q.val 1 = h ∧ dist (rayAt ξ t) (H q) = A ∧
      (∀ z, A ≤ dist (rayAt ξ t) (H z)) ∧
      ∀ (s : ℝ) (_hs : 0 ≤ s), ∀ z : HalfPlane, z.val = s • v →
        dist (rayAt ξ s) (H z) ≤ s * δ := by
  obtain ⟨_, hv, ε, α, hε, _, ha, hang, hout⟩ := hv
  obtain ⟨T, hc, hT⟩ := exit_times hcat (isClosedConvex_range_halfPlane hcat hH)
    (Set.mem_range_self origin) hA hang hout
  obtain ⟨P, hp, hP⟩ := proj_to_plane hcat hH
  let x (r : ℝ) := rayAt (α r) (T r)
  let y (r : ℝ) := (P (x r)).val 1
  have hy : ContinuousOn y (Set.Ioc (0 : ℝ) ε) :=
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp hp)).comp_continuousOn
        (exit_cont hang hc (fun r hr => (hT r hr).1))
  have hnear (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) ε) (s : ℝ) (hs : 0 ≤ s) :
      dist (rayAt (α r) s) (H (radial v hv hs)) ≤ s * r := by
    have hh := hang r ⟨hr.1.le, hr.2⟩ 0 ⟨le_rfl, hε.le⟩
    rw [sub_zero, abs_of_pos hr.1] at hh
    have he : rayAt (α 0) s = H (radial v hv hs) := by
      rw [rayAt, ha]
      exact congrArg H (Subtype.ext (by simp [radial, Real.coe_toNNReal _ hs]))
    rw [← he]
    exact angle_bound _ _ hr.1.le hh hs
  let d := min (min δ ε) (v 1 / 4)
  have hd : 0 < d := lt_min (lt_min hδ hε) (by positivity)
  have hde : d ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hdδ : d ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hybig (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) d) : A * v 1 ≤ 2 * y r * r := by
    have hr' : r ∈ Set.Ioc (0 : ℝ) ε := ⟨hr.1, hr.2.trans hde⟩
    obtain ⟨ht, hhit⟩ := hT r hr'
    let z := radial v hv ht.le
    have hb : dist (x r) (H z) ≤ T r * r := hnear r hr' _ ht.le
    have ha' : A ≤ T r * r :=
      hhit.ge.trans ((Metric.infDist_le_dist_of_mem (Set.mem_range_self z)).trans hb)
    have hdist : dist (x r) (H (P (x r))) = A := (hP _).trans hhit
    have hstep : T r * v 1 - y r ≤ T r * r + A := by
      have hh : z.val 1 - (P (x r)).val 1 ≤ dist (H z) (H (P (x r))) := by
        rw [hH.dist_eq]
        exact height_le_dist _ _
      rw [dist_comm (x r)] at hb
      exact hh.trans ((dist_triangle _ (x r) _).trans (add_le_add hb hdist.le))
    have hsmall : r ≤ v 1 / 4 := hr.2.trans (min_le_right _ _)
    have hlow : T r * v 1 ≤ 2 * y r := by
      linarith [mul_le_mul_of_nonneg_left hsmall ht.le]
    linarith only [mul_le_mul_of_nonneg_right hlow hr.1.le,
      mul_le_mul_of_nonneg_right ha' hv.le]
  filter_upwards [eventually_ge_atTop (y d)] with h hh
  let a := min d (A * v 1 / (2 * (|h| + 1)))
  have ha0 : 0 < a := lt_min hd (by positivity)
  have had : a ≤ d := min_le_left _ _
  have hha : h ≤ y a := by
    have hb : a * (2 * (|h| + 1)) ≤ A * v 1 :=
      (le_div_iff₀ (by positivity : 0 < 2 * (|h| + 1))).mp (min_le_right _ _)
    have hbig := hybig a ⟨ha0, had⟩
    apply le_of_mul_le_mul_right _ ha0
    linarith [mul_le_mul_of_nonneg_right (le_abs_self h) ha0.le]
  have hs : Set.Icc a d ⊆ Set.Ioc (0 : ℝ) ε :=
    fun _ hr => ⟨ha0.trans_le hr.1, hr.2.trans hde⟩
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' had (hy.mono hs)
    (show h ∈ Set.Icc (y d) (y a) from ⟨hh, hha⟩)
  obtain ⟨ht, hhit⟩ := hT r (hs hr)
  refine ⟨α r, T r, P (x r), ht, he, (hP _).trans hhit,
    fun z => hhit.ge.trans (Metric.infDist_le_dist_of_mem (Set.mem_range_self z)), ?_⟩
  intro s hs' z hz
  have heq : z = radial v hv hs' := Subtype.ext hz
  rw [heq]
  exact (hnear r (hs hr) s hs').trans (mul_le_mul_of_nonneg_left (hr.2.trans hdδ) hs')

section Translations

private lemma shift_add (s t : ℝ) (z : HalfPlane) :
    shift s (shift t z) = shift (t + s) z := by
  apply Subtype.ext
  change z.val + xy t 0 + xy s 0 = z.val + xy (t + s) 0
  rw [add_assoc]
  congr 1
  ext i
  fin_cases i <;> simp [xy]

private lemma shift_zero (z : HalfPlane) : shift 0 z = z := by
  apply Subtype.ext
  have h : xy 0 0 = 0 := by ext i; fin_cases i <;> simp [xy]
  simp [shift, h]

private lemma inv_shift {H : HalfPlane → Y} {a : Y ≃ᵢ Y} {τ : ℝ}
    (ha : ∀ z, a (H z) = H (shift τ z)) (z : HalfPlane) :
    a.symm (H z) = H (shift (-τ) z) := by
  apply a.injective
  rw [a.apply_symm_apply, ha, shift_add, neg_add_cancel, shift_zero]

private lemma nat_shift {H : HalfPlane → Y} {a : Y ≃ᵢ Y} {τ : ℝ}
    (ha : ∀ z, a (H z) = H (shift τ z)) (n : ℕ) :
    ∃ b : Y ≃ᵢ Y, ∀ z, b (H z) = H (shift (n * τ) z) := by
  induction n with
  | zero =>
    refine ⟨IsometryEquiv.refl Y, fun z => ?_⟩
    rw [Nat.cast_zero, zero_mul, shift_zero]
    rfl
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b.trans a, fun z => ?_⟩
    change a (b (H z)) = _
    rw [hb, ha, shift_add, Nat.cast_succ, add_mul, one_mul]

/-- Apply a power of the periodic isometry so the horizontal position of the
projection belongs to the chosen fundamental interval. -/
private lemma one_period {H : HalfPlane → Y} {a : Y ≃ᵢ Y} {τ : ℝ}
    (ha : ∀ z, a (H z) = H (shift τ z)) (hτ : 0 < τ) (q : HalfPlane) :
    ∃ (b : Y ≃ᵢ Y) (e : ℝ), (∀ z, b (H z) = H (shift e z)) ∧
      ‖(shift e q).val - xy 0 (q.val 1)‖ ≤ τ := by
  let k : ℤ := ⌊q.val 0 / τ⌋
  have hpow (j : ℤ) : ∃ b : Y ≃ᵢ Y, ∀ z, b (H z) = H (shift (-(j : ℝ) * τ) z) := by
    cases j with
    | ofNat n =>
      simpa [neg_mul] using nat_shift (inv_shift ha) n
    | negSucc n =>
      simpa using nat_shift ha (n + 1)
  obtain ⟨b, hb⟩ := hpow k
  refine ⟨b, -(k : ℝ) * τ, hb, ?_⟩
  have hle : (k : ℝ) * τ ≤ q.val 0 := (le_div_iff₀ hτ).mp (Int.floor_le _)
  have hlt : q.val 0 < ((k : ℝ) + 1) * τ := (div_lt_iff₀ hτ).mp (Int.lt_floor_add_one _)
  have he : ‖(shift (-(k : ℝ) * τ) q).val - xy 0 (q.val 1)‖ ^ 2 =
      (q.val 0 - (k : ℝ) * τ) ^ 2 := by
    rw [norm_sq]
    simp [shift, xy, sub_eq_add_neg]
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hle)
    (show q.val 0 - (k : ℝ) * τ ≤ τ by linarith) 2
  nlinarith

end Translations

/-- Interpolation on the forward or backward half of the interval [0,2t]. -/
private lemma window_parameter {s t : ℝ} (ht : 0 < t) (hs : |s| ≤ t) :
    ∃ b u : ℝ, 0 ≤ t + b ∧ t + b ≤ 2 * t ∧ u ∈ Set.Icc (0 : ℝ) 1 ∧
      u * b = s ∧ u * t = |s| := by
  have hu : |s| / t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (abs_nonneg _) ht.le, (div_le_one ht).mpr hs⟩
  have he := div_mul_cancel₀ |s| ht.ne'
  rcases le_total 0 s with h | h
  · exact ⟨t, _, by linarith, by linarith, hu, he.trans (abs_of_nonneg h), he⟩
  · exact ⟨-t, _, by linarith, by linarith, hu, by rw [mul_neg, he, abs_of_nonpos h, neg_neg], he⟩

/-- Track the direction on a two-sided interval by comparison with the segments
in H from the exit foot to the model ray at times 0 and 2t. This avoids any
basepoint-change theorem at infinity. -/
private lemma track_exit (hcat : IsCAT0 Y) {H : HalfPlane → Y} (hH : Isometry H)
    {v : Plane} (hv : 0 < v 1) {a : Y ≃ᵢ Y} {e τ : ℝ}
    (ha : ∀ z, a (H z) = H (shift e z))
    {ξ : GeodesicRay (H origin)} {t A δ : ℝ} {q : HalfPlane}
    (ht : 0 < t) (hδ : 0 < δ)
    (hq : ‖(shift e q).val - xy 0 (q.val 1)‖ ≤ τ)
    (hA : dist (rayAt ξ t) (H q) = A) (hAt : A ≤ t * δ)
    (hnear : ∀ (s : ℝ) (_ : 0 ≤ s), ∀ z : HalfPlane, z.val = s • v →
      dist (rayAt ξ s) (H z) ≤ s * δ)
    {s : ℝ} (hs : |s| ≤ t) (hsmall : |s| * δ ≤ 1)
    (z : HalfPlane) (hz : z.val = xy 0 (q.val 1) + s • v) :
    dist (a (rayAt ξ (t + s))) (H z) ≤ A + τ + 4 := by
  obtain ⟨b, u, hb, hbt, hu, hub, hut⟩ := window_parameter ht hs
  let r := radial v hv hb
  obtain ⟨γ, hγ, hseg⟩ := flat_segment hH q r
  obtain ⟨m, hm, hm'⟩ := hseg u hu
  have herr : u * (2 * t * δ) ≤ 2 := by
    rw [show u * (2 * t * δ) = 2 * (u * t) * δ by ring, hut]
    linarith
  have h1 : dist (rayAt ξ (t + s)) (H m) ≤ A + 2 := by
    have hc := dist_geodesic_convex hcat (ray_seg ξ t b ht.le hb) hγ hu
    rw [hub, hm', hA] at hc
    have hd : dist (rayAt ξ (t + b)) (H r) ≤ 2 * t * δ :=
      (hnear _ hb r rfl).trans (mul_le_mul_of_nonneg_right hbt hδ.le)
    have hpos : 0 ≤ A := hA ▸ dist_nonneg
    linarith [mul_le_mul_of_nonneg_left hd hu.1, mul_nonneg hu.1 hpos]
  have hqv : ‖t • v - q.val‖ ≤ 2 * t * δ := by
    let r₀ := radial v hv ht.le
    have hd := dist_triangle (H r₀) (rayAt ξ t) (H q)
    rw [hH.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_comm (H r₀), hA] at hd
    exact hd.trans (by linarith [hnear t ht.le r₀ rfl])
  have h2 : dist (H (shift e m)) (H z) ≤ τ + 2 := by
    have hid : (shift e m).val - z.val =
        ((shift e q).val - xy 0 (q.val 1)) + u • (t • v - q.val) := by
      change m.val + xy e 0 - z.val = (q.val + xy e 0 - xy 0 (q.val 1)) + _
      rw [hm, hz, show r.val = (t + b) • v from rfl, ← hub]
      module
    rw [hH.dist_eq, Subtype.dist_eq, dist_eq_norm, hid]
    refine (norm_add_le _ _).trans (add_le_add hq ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
    exact (mul_le_mul_of_nonneg_left hqv hu.1).trans herr
  have h3 := dist_triangle (a (rayAt ξ (t + s))) (a (H m)) (H z)
  rw [a.isometry.dist_eq, ha] at h3
  linarith

/-- STA26 Proposition 2.8, exit and horizontal translation steps. Each n-window
has the same error bound, independent of n, height, and direction. -/
theorem high_exits [ProperSpace Y] (hcat : IsCAT0 Y)
    (H : HalfPlane → Y) (hH : Isometry H) (hper : Periodic H)
    {A : ℝ} (hA : 1 ≤ A) : HighExits H A := by
  obtain ⟨a, τ, hτ, ha⟩ := hper
  refine ⟨A + τ + 4, fun v hv n => ?_⟩
  let δ := 1 / ((n : ℝ) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδn : (n : ℝ) * δ ≤ 1 := by
    unfold δ
    rw [← mul_div_assoc, mul_one, div_le_one (by positivity : (0 : ℝ) < n + 1)]
    linarith
  filter_upwards [high_projections hcat hH (show 0 < A by linarith) hv hδ] with h he
  obtain ⟨ξ, t, q, ht, hq, hD, hfar, hnear⟩ := he
  obtain ⟨e, _⟩ := hv.2
  have hAt : A ≤ t * δ :=
    (hfar (radial v e ht.le)).trans (hnear t ht.le _ rfl)
  have hnt : (n : ℝ) ≤ t :=
    le_of_mul_le_mul_right (hδn.trans (hA.trans hAt)) hδ
  obtain ⟨b, x, hb, hx⟩ := one_period ha hτ q
  refine ⟨fun s => b (rayAt ξ (t + s)), ?_, ?_, ?_⟩
  · intro s r hs hr
    have hs' := (abs_le.mp (hs.trans hnt)).1
    have hr' := (abs_le.mp (hr.trans hnt)).1
    rw [b.isometry.dist_eq, rayAt_dist _ (by linarith) (by linarith), add_sub_add_left_eq_sub]
  · intro z
    have h' : b (H (shift (-x) z)) = H z := by
      rw [hb, shift_add, neg_add_cancel, shift_zero]
    dsimp only
    rw [add_zero, ← h', b.isometry.dist_eq]
    exact hfar _
  · intro s hs z hz
    rw [← hq] at hz
    exact track_exit hcat hH e hb ht hδ hx hD hAt hnear (hs.trans hnt)
      ((mul_le_mul_of_nonneg_right hs hδ.le).trans hδn) z hz

end CarrierPeriod

/-- Lemma 5.2, finiteness on the open ideal semicircle. -/
theorem lemma_5_2_carrier_period {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] {hact : IsGeometricAction Γ X} {W : Set X}
    (hIn : CarrierExternalInputs Γ X hact W) (hPeriod : CarrierPeriodInputs X)
    (hW_conv : IsClosedConvex W) (hW_ne : W.Nonempty)
    (hW_dim : HasAsymptoticConeCompactDimLE W 2)
    (H : HalfPlane → W) (hH : Isometry H) (hper : Periodic H) :
    (branchDirections H).Finite := by
  obtain ⟨Λ, hΛ, hbound⟩ := lemma_5_1_uniform_parallel_flats hW_ne hW_dim hIn
  have : ProperSpace W := ProperSpace.of_isClosed hW_conv.1
  exact finite_of_high_exits hact.1 hPeriod (recenter_carrier hact hW_conv hbound) H hH
    (high_exits (subtype_cat hact.1 hW_conv) H hH hper (by linarith))

/-- The whole-space version uses cocompactness of the full isometry group.
No discrete group action or dimension hypothesis is required. -/
theorem lemma_5_2_period_cocompact {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (hPeriod : CarrierPeriodInputs X)
    (hc : ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : X ≃ᵢ X, g x ∈ K)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hbound : ParallelBound X Λ)
    (H : HalfPlane → X) (hH : Isometry H) (hper : Periodic H) :
    (branchDirections H).Finite := by
  obtain ⟨K, hK, hmove⟩ := hc
  exact finite_of_high_exits hcat hPeriod (recenter_univ K hK (H origin) hmove hbound) H hH
    (high_exits hcat H hH hper (by linarith))

namespace CarrierPeriod

/-! ### Intrinsic proof of STA26 Lemma 2.7

This section constructs the separation input. We use the parallel set cut out by the
two Busemann functions. Instead of invoking a splitting theorem, we build the required
parallel plane one line at a time and check the metric using the CAT(0) quadrilateral
inequality. The convexity helpers follow the companion proof. -/

open Filter Topology

variable {Y : Type*} [MetricSpace Y]

/-- Distance to a closed convex subset is convex along geodesic segments in a CAT(0) space. -/
private lemma infDist_geodesic_convex {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) {C : Set X} (hC_conv : IsClosedConvex C) (hC_ne : C.Nonempty)
    {x y : X} {γ : ℝ → X} (hγ : IsGeodesicSegment x y γ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Metric.infDist (γ t) C ≤ (1 - t) * Metric.infDist x C + t * Metric.infDist y C := by
  let px := nearestProj hC_conv.1 hC_ne x
  let py := nearestProj hC_conv.1 hC_ne y
  obtain ⟨η, hη⟩ := hcat.1 px py
  have hηt : η t ∈ C := hC_conv.2 px (nearestProj_mem hC_conv.1 hC_ne x)
    py (nearestProj_mem hC_conv.1 hC_ne y) η hη t ht
  have hconv := dist_geodesic_convex hcat hγ hη ht
  rw [dist_nearestProj_eq_infDist hC_conv.1 hC_ne x,
    dist_nearestProj_eq_infDist hC_conv.1 hC_ne y] at hconv
  exact (Metric.infDist_le_dist_of_mem hηt).trans hconv

/-- A bounded convex function `ℝ → ℝ` is constant. -/
private lemma bounded_convex_const {f : ℝ → ℝ} {B : ℝ}
    (hconv : ∀ (a b u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      f ((1 - u) * a + u * b) ≤ (1 - u) * f a + u * f b)
    (hbdd : ∀ t : ℝ, f t ≤ B) (s t : ℝ) :
    f s = f t := by
  have hle : ∀ a b : ℝ, f b ≤ f a := by
    intro a b
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ((max 0 (B - f a)) / ε)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    let u : ℝ := 1 / ((k : ℝ) + 1)
    have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hk_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
    have hc := hconv a (a + ((k : ℝ) + 1) * (b - a)) u hu
    have harg : (1 - u) * a + u * (a + ((k : ℝ) + 1) * (b - a)) = b := by
      dsimp only [u]; field_simp [hk_pos.ne']; ring
    rw [harg] at hc
    have h1 : (1 - u) * f a + u * f (a + ((k : ℝ) + 1) * (b - a)) ≤ f a + u * max 0 (B - f a) := by
      have hB : f (a + ((k : ℝ) + 1) * (b - a)) ≤ B := hbdd _
      have h2 : f (a + ((k : ℝ) + 1) * (b - a)) - f a ≤ max 0 (B - f a) :=
        le_trans (by linarith) (le_max_right 0 (B - f a))
      have h3 := mul_le_mul_of_nonneg_left h2 hu.1
      linarith
    have h2 : u * max 0 (B - f a) < ε := by
      dsimp only [u]
      rw [one_div, inv_mul_lt_iff₀ hk_pos]
      have h3 := (div_lt_iff₀ hε).mp hk
      linarith
    linarith
  exact le_antisymm (hle t s) (hle s t)

private lemma line_segment {L : ℝ → Y} (hL : IsGeodesicLine L) (a b : ℝ) :
    IsGeodesicSegment (L a) (L b) (fun t => L ((1 - t) * a + t * b)) := by
  refine ⟨by simp, by simp, fun s _ t _ => ?_⟩
  rw [hL, hL, show (1 - s) * a + s * b - ((1 - t) * a + t * b) =
    (s - t) * (b - a) by ring, abs_mul, abs_sub_comm b a]

private lemma parallel_dist (hcat : IsCAT0 Y) {L M : ℝ → Y}
    (hL : IsGeodesicLine L) (hM : IsGeodesicLine M)
    {C : ℝ} (hb : ∀ t, dist (L t) (M t) ≤ C) (s t : ℝ) :
    dist (L s) (M s) = dist (L t) (M t) :=
  bounded_convex_const (fun a b _ hu => dist_geodesic_convex hcat
    (line_segment hL a b) (line_segment hM a b) hu) hb s t

private lemma quadrilateral (hcat : IsCAT0 Y) (a b c d : Y) :
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  obtain ⟨m, hm⟩ := exists_midpoint_cn hcat a c
  have h1 := hm b
  have h2 := hm d
  rw [dist_comm c b] at h1
  rw [dist_comm a d] at h2
  have h3 := dist_triangle b m d
  rw [dist_comm b m] at h3
  have h4 := pow_le_pow_left₀ dist_nonneg h3 2
  nlinarith only [h1, h2, h4, sq_nonneg (dist m b - dist m d)]

private lemma line_midpoint (hcat : IsCAT0 Y) {L : ℝ → Y} (hL : IsGeodesicLine L)
    (t : ℝ) (z : Y) :
    2 * dist (L 0) z ^ 2 + 2 * t ^ 2 ≤ dist (L t) z ^ 2 + dist (L (-t)) z ^ 2 := by
  obtain ⟨m, hm⟩ := exists_midpoint_cn hcat (L t) (L (-t))
  have h := hm (L 0)
  rw [hL, hL, hL, sq_abs, sq_abs, sq_abs] at h
  have he : m = L 0 := dist_eq_zero.mp (by nlinarith [sq_nonneg (dist m (L 0))])
  have h' := hm z
  rw [he, hL, sq_abs] at h'
  linarith

/-- A line parallel to the model line lies on the zero level of its Busemann sum.
Apply the quadrilateral inequality at opposite times, then take midpoints. -/
private lemma bsum_le_zero (hcat : IsCAT0 Y) {o : Y} (u v : GeodesicRay o)
    {M : ℝ → Y} (hM : IsGeodesicLine M)
    (hu : ∀ t : NNReal, u t = M t) (hv : ∀ t : NNReal, v t = M (-t))
    {L : ℝ → Y} (hL : IsGeodesicLine L) {B : ℝ} (hb : ∀ t, dist (L t) (M t) ≤ B) :
    busemannRay o u (L 0) + busemannRay o v (L 0) ≤ 0 := by
  by_contra! hpos
  let b := busemannRay o u (L 0) + busemannRay o v (L 0)
  obtain ⟨n, hn⟩ := exists_nat_gt (B ^ 2 / b)
  let t := (n : ℝ)
  have ht : 0 ≤ t := Nat.cast_nonneg n
  have hlarge : B ^ 2 < t * b := (div_lt_iff₀ hpos).mp hn
  have hb' : b ≤ dist (L 0) (M t) + dist (L 0) (M (-t)) - 2 * t := by
    have hp := busemann_le u (L 0) ⟨t, ht⟩
    have hm := busemann_le v (L 0) ⟨t, ht⟩
    erw [hu ⟨t, ht⟩] at hp
    erw [hv ⟨t, ht⟩] at hm
    change busemannRay o u (L 0) ≤ dist (L 0) (M t) - t at hp
    change busemannRay o v (L 0) ≤ dist (L 0) (M (-t)) - t at hm
    unfold b
    linarith
  have hq := quadrilateral hcat (L t) (L (-t)) (M (-t)) (M t)
  rw [hL, hM, sq_abs, sq_abs, dist_comm (M t) (L t)] at hq
  have hs (s : ℝ) := pow_le_pow_left₀ dist_nonneg (hb s) 2
  have hsum : dist (L 0) (M t) ^ 2 + dist (L 0) (M (-t)) ^ 2 ≤ 2 * t ^ 2 + 2 * B ^ 2 := by
    linarith only [hq, hs t, hs (-t), line_midpoint hcat hL t (M t),
      line_midpoint hcat hL t (M (-t))]
  nlinarith only [hsum, hlarge, mul_le_mul_of_nonneg_left hb' ht,
    sq_nonneg (dist (L 0) (M t) - t), sq_nonneg (dist (L 0) (M (-t)) - t)]

/-- Parallel set of a line, including its intrinsic through-line property. -/
private lemma parallel_set [ProperSpace Y] (hcat : IsCAT0 Y)
    {M : ℝ → Y} (hM : IsGeodesicLine M) :
    ∃ P : Set Y, IsClosedConvex P ∧
      (∀ L : ℝ → Y, IsGeodesicLine L → (∃ B, ∀ t, dist (L t) (M t) ≤ B) → L 0 ∈ P) ∧
      ∀ x ∈ P, ∃ L : ℝ → Y, IsGeodesicLine L ∧ L 0 = x ∧
        ∃ B, ∀ t, dist (L t) (M t) ≤ B := by
  let u : GeodesicRay (M 0) := ⟨fun t => M t, rfl, fun s t => hM _ _⟩
  let v : GeodesicRay (M 0) := ⟨fun t => M (-t), by simp, fun s t => by
    rw [hM, neg_sub_neg, abs_sub_comm]⟩
  let f (x : Y) := busemannRay (M 0) u x + busemannRay (M 0) v x
  have hn (x : Y) : 0 ≤ f x := by
    apply ge_of_tendsto ((busemann_tendsto_nat u x).add (busemann_tendsto_nat v x))
    filter_upwards with n
    have h := dist_triangle (M n) x (M (-(n : ℝ)))
    rw [hM, sub_neg_eq_add, abs_of_nonneg (by positivity), dist_comm (M n)] at h
    simp only [u, v, NNReal.coe_natCast]
    linarith
  refine ⟨{x | f x ≤ 0}, ⟨isClosed_le ((continuous_busemannRay u).add
    (continuous_busemannRay v)) continuous_const, ?_⟩, ?_, ?_⟩
  · intro x hx y hy γ hγ t ht
    change f x ≤ 0 at hx
    change f y ≤ 0 at hy
    change f (γ t) ≤ 0
    have he : f (γ t) ≤ (1 - t) * f x + t * f y := by
      unfold f
      linarith only [busemann_convex hcat u hγ ht, busemann_convex hcat v hγ ht]
    exact he.trans (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hx)
      (mul_nonpos_of_nonneg_of_nonpos ht.1 hy))
  · rintro L hL ⟨B, hb⟩
    exact bsum_le_zero hcat u v hM (fun _ => rfl) (fun _ => rfl) hL hb
  · intro x hx
    change f x ≤ 0 at hx
    obtain ⟨L, hL, h0, ⟨A, ha⟩, ⟨B, hb⟩⟩ :=
      geodesicLine_of_busemann_sum_min hcat u v x (fun z => hx.trans (hn z))
    refine ⟨L, hL, h0, max A B, fun t => ?_⟩
    rw [dist_comm]
    rcases le_total 0 t with ht | ht
    · exact (ha ⟨t, ht⟩).trans (le_max_left _ _)
    · have h : dist (M (- -t)) (L (- -t)) ≤ B := hb ⟨-t, neg_nonneg.mpr ht⟩
      rw [neg_neg] at h
      exact h.trans (le_max_right _ _)

private lemma line_convex (hcat : IsCAT0 Y) {L : ℝ → Y} (hL : IsGeodesicLine L) :
    IsClosedConvex (Set.range L) := by
  have hi : Isometry L := Isometry.of_dist_eq fun s t => (hL s t).trans (Real.dist_eq _ _).symm
  refine ⟨hi.isClosedEmbedding.isClosed_range, ?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ γ hγ t ht
  exact ⟨_, dist_le_zero.mp (by
    simpa using dist_geodesic_le_of_same_origin hcat (line_segment hL a b) hγ ht)⟩

/-- A line at bounded distance from P has constant distance to P. Projection
preserves speed because projection back to the original line is nonexpanding. -/
private lemma project_line [ProperSpace Y] (hcat : IsCAT0 Y)
    {L : ℝ → Y} (hL : IsGeodesicLine L) {P : Set Y}
    (hP : IsClosedConvex P) (hne : P.Nonempty) {C : ℝ}
    (hb : ∀ t, Metric.infDist (L t) P ≤ C) :
    ∃ K : ℝ → Y, IsGeodesicLine K ∧ (∀ t, K t ∈ P) ∧
      ∀ t, dist (L t) (K t) = Metric.infDist (L 0) P := by
  let K t := nearestProj hP.1 hne (L t)
  have hk (t) : K t ∈ P := nearestProj_mem _ _ _
  have hconst (s t : ℝ) : dist (L s) (K s) = Metric.infDist (L t) P :=
    (dist_nearestProj_eq_infDist hP.1 hne (L s)).trans
      (bounded_convex_const (fun a b _ hu => infDist_geodesic_convex hcat hP hne
        (line_segment hL a b) hu) hb s t)
  refine ⟨K, ?_, hk, fun t => hconst t 0⟩
  have hl := line_convex hcat hL
  have hne' : (Set.range L).Nonempty := Set.range_nonempty _
  have hback (s) : nearestProj hl.1 hne' (K s) = L s := by
    have hmin : ∀ y ∈ Set.range L, dist (K s) (L s) ≤ dist (K s) y := by
      rintro _ ⟨t, rfl⟩
      rw [dist_comm, hconst s t, dist_comm]
      exact Metric.infDist_le_dist_of_mem (hk s)
    have hsq := nearest_proj_sq_add_le hcat hl (Set.mem_range_self s) hmin
      (nearestProj_mem hl.1 hne' (K s))
    have hle := nearestProj_le hl.1 hne' (K s) (Set.mem_range_self s)
    rw [dist_comm (L s) (nearestProj _ _ _)] at hsq
    exact dist_eq_zero.mp (by nlinarith [pow_le_pow_left₀ dist_nonneg hle 2])
  intro s t
  rw [← hL]
  apply le_antisymm (nearestProj_lipschitz hcat hP hne _ _)
  have h := nearestProj_lipschitz hcat hl hne' (K s) (K t)
  rwa [hback, hback] at h

private lemma flat_line {F : Plane → Y} (hF : IsFlat 2 F) {v : Plane}
    (hv : ‖v‖ = 1) (x : Plane) :
    IsGeodesicLine (fun t : ℝ => F (x + t • v)) := by
  intro s t
  rw [hF.dist_eq, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one,
    Real.norm_eq_abs]

/-- Start with a line K in the parallel set of w. Sweep it in direction w. The
resulting family of lines has a uniform distance bound from the model plane. -/
private lemma sweep (hcat : IsCAT0 Y)
    {F : Plane → Y} (hF : IsFlat 2 F) {v w : Plane} (hw : ‖w‖ = 1)
    {K : ℝ → Y} (hK : IsGeodesicLine K) {C : ℝ}
    (hk : ∀ s, dist (K s) (F (s • v)) ≤ C)
    (hlines : ∀ s, ∃ L : ℝ → Y, IsGeodesicLine L ∧ L 0 = K s ∧
      ∃ B, ∀ t : ℝ, dist (L t) (F (t • w)) ≤ B) :
    ∃ G : ℝ → ℝ → Y, G 0 0 = K 0 ∧ (∀ s, IsGeodesicLine (G s)) ∧
      (∀ t, IsGeodesicLine (fun s => G s t)) ∧
      ∀ s t : ℝ, dist (G s t) (F (s • v + t • w)) ≤ C := by
  choose G hg h0 B hb using hlines
  refine ⟨G, h0 0, hg, ?_, ?_⟩
  · intro t s r
    have h (u : ℝ) : dist (G s u) (G r u) ≤ B s + B r := by
      apply (dist_triangle _ (F (u • w)) _).trans
      rw [dist_comm _ (G r u)]
      exact add_le_add (hb s _) (hb r _)
    rw [parallel_dist hcat (hg s) (hg r) h t 0, h0, h0, hK]
  · intro s t
    have h (u : ℝ) : dist (G s u) (F (s • v + u • w)) ≤ B s + ‖s • v‖ := by
      apply (dist_triangle _ (F (u • w)) _).trans
      rw [hF.dist_eq, dist_comm (u • w), dist_eq_norm, add_sub_cancel_right]
      exact add_le_add (hb s _) le_rfl
    have he := parallel_dist hcat (hg s) (flat_line hF hw (s • v)) h t 0
    simpa [h0] using he.le.trans (by simpa [h0] using hk s : dist (G s 0)
      (F (s • v + (0 : ℝ) • w)) ≤ C)

private lemma shift_line {L : ℝ → Y} (hL : IsGeodesicLine L) (a : ℝ) :
    IsGeodesicLine (fun t => L (t + a)) := fun s t => by
  rw [hL, add_sub_add_right_eq_sub]

section Grid

variable {G : ℝ → ℝ → Y} {F : Plane → Y} {v w : Plane} {C : ℝ}

/-- The length of every displacement is independent of the point at which it is based. -/
private lemma grid_translation (hcat : IsCAT0 Y) (hF : IsFlat 2 F)
    (hr : ∀ s, IsGeodesicLine (G s)) (hc : ∀ t, IsGeodesicLine (fun s => G s t))
    (hb : ∀ s t : ℝ, dist (G s t) (F (s • v + t • w)) ≤ C)
    (s t a b : ℝ) : dist (G s t) (G (s + a) (t + b)) = dist (G 0 0) (G a b) := by
  have hu (p q : ℝ) :
      dist (G p q) (G (p + a) (q + b)) ≤ C + (‖a • v + b • w‖ + C) := by
    refine (dist_triangle _ (F (p • v + q • w)) _).trans (add_le_add (hb _ _) ?_)
    refine (dist_triangle _ (F ((p + a) • v + (q + b) • w)) _).trans ?_
    rw [hF.dist_eq, dist_comm _ (G _ _), dist_comm (p • v + q • w), dist_eq_norm,
      show (p + a) • v + (q + b) • w - (p • v + q • w) = a • v + b • w by module]
    exact add_le_add le_rfl (hb _ _)
  have h1 := parallel_dist hcat (hc t) (shift_line (hc (t + b)) a) (fun p => hu p t) s 0
  have h2 := parallel_dist hcat (hr 0) (shift_line (hr (0 + a)) b) (hu 0) t 0
  simpa only [zero_add] using h1.trans h2

/-- Iterating the same displacement rules out shortening of either diagonal. -/
private lemma grid_lower (hcat : IsCAT0 Y) (hF : IsFlat 2 F)
    (hr : ∀ s, IsGeodesicLine (G s)) (hc : ∀ t, IsGeodesicLine (fun s => G s t))
    (hb : ∀ s t : ℝ, dist (G s t) (F (s • v + t • w)) ≤ C)
    (s t p q : ℝ) :
    ‖(p - s) • v + (q - t) • w‖ ≤ dist (G s t) (G p q) := by
  let a := p - s
  let b := q - t
  let D := dist (G 0 0) (G a b)
  have he : dist (G s t) (G p q) = D := by
    simpa [a, b, D] using grid_translation hcat hF hr hc hb s t a b
  rw [he]
  have hn (n : ℕ) : dist (G 0 0) (G ((n : ℝ) * a) ((n : ℝ) * b)) ≤ n * D := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul, add_mul, one_mul]
      apply (dist_triangle _ (G ((n : ℝ) * a) ((n : ℝ) * b)) _).trans
      exact add_le_add ih (grid_translation hcat hF hr hc hb _ _ a b).le
  change ‖a • v + b • w‖ ≤ D
  by_contra! hlt
  obtain ⟨n, hn'⟩ := exists_nat_gt ((C + C) / (‖a • v + b • w‖ - D))
  have hbig := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn'
  let z := ((n : ℝ) * a) • v + ((n : ℝ) * b) • w
  have h0 : dist (F 0) (G 0 0) ≤ C := by simpa [dist_comm] using hb 0 0
  have h1 : dist (F 0) (F z) ≤ C + (n * D + C) :=
    (dist_triangle _ (G 0 0) _).trans (add_le_add h0
      ((dist_triangle _ _ _).trans (add_le_add (hn n) (hb _ _))))
  have hz : z = (n : ℝ) • (a • v + b • w) := by unfold z; module
  rw [hF.dist_eq, dist_zero_left, hz, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)] at h1
  linarith

/-- The CAT(0) quadrilateral inequality together with the Euclidean parallelogram
identity now forces equality on both diagonals. -/
private lemma grid_metric (hcat : IsCAT0 Y) (hF : IsFlat 2 F)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hr : ∀ s, IsGeodesicLine (G s)) (hc : ∀ t, IsGeodesicLine (fun s => G s t))
    (hb : ∀ s t : ℝ, dist (G s t) (F (s • v + t • w)) ≤ C)
    (s t p q : ℝ) :
    dist (G s t) (G p q) = dist (s • v + t • w) (p • v + q • w) := by
  rw [dist_comm (s • v + t • w), dist_eq_norm,
    show p • v + q • w - (s • v + t • w) = (p - s) • v + (q - t) • w by module]
  apply le_antisymm _ (grid_lower hcat hF hr hc hb s t p q)
  have h1 := quadrilateral hcat (G s t) (G p t) (G p q) (G s q)
  have hd (a b c : ℝ) : dist (G a c) (G b c) = |a - b| := hc c a b
  rw [hd, hr p, hd, hr s, sq_abs, sq_abs, sq_abs, sq_abs] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (grid_lower hcat hF hr hc hb p t s q) 2
  let x := (p - s) • v
  let y := (q - t) • w
  have h3 : ‖x + y‖ ^ 2 + ‖(s - p) • v + (q - t) • w‖ ^ 2 =
      2 * ((p - s) ^ 2 + (q - t) ^ 2) := by
    have hx : ‖x‖ ^ 2 = (p - s) ^ 2 := by
      unfold x
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
    have hy : ‖y‖ ^ 2 = (q - t) ^ 2 := by
      unfold y
      rw [norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs]
    rw [show (s - p) • v + (q - t) • w = y - x by unfold x y; module]
    rw [norm_sq] at hx hy
    rw [norm_sq, norm_sq]
    simp only [PiLp.add_apply, PiLp.sub_apply]
    linarith only [hx, hy]
  change dist (G s t) (G p q) ≤ ‖x + y‖
  nlinarith only [h1, h2, h3, norm_nonneg (x + y)]

end Grid

private lemma coordinates {v w : Plane} (hw : ‖w‖ = 1) (hnp : ¬ ∃ c : ℝ, v = c • w)
    (z : Plane) : ∃ s t : ℝ, s • v + t • w = z := by
  have hdet : v 0 * w 1 - v 1 * w 0 ≠ 0 := by
    intro he
    apply hnp
    by_cases h : w 0 = 0
    · have h1 : w 1 ≠ 0 := by
        intro h'
        have hx := norm_sq w
        norm_num [hw, h, h'] at hx
      refine ⟨v 1 / w 1, ?_⟩
      ext i
      fin_cases i <;> simp only [PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
      · field_simp
        linarith
      · field_simp
    · refine ⟨v 0 / w 0, ?_⟩
      ext i
      fin_cases i <;> simp only [PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
      · field_simp
      · field_simp
        linarith
  refine ⟨(z 0 * w 1 - z 1 * w 0) / (v 0 * w 1 - v 1 * w 0),
    (v 0 * z 1 - v 1 * z 0) / (v 0 * w 1 - v 1 * w 0), ?_⟩
  ext i
  fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Fin.zero_eta, Fin.mk_one] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet] <;> ring

private lemma parallel_plane (hcat : IsCAT0 Y)
    {F : Plane → Y} (hF : IsFlat 2 F) {v w : Plane} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hnp : ¬ ∃ c : ℝ, v = c • w)
    {K : ℝ → Y} (hK : IsGeodesicLine K) {C : ℝ}
    (hk : ∀ s, dist (K s) (F (s • v)) ≤ C)
    (hlines : ∀ s, ∃ L : ℝ → Y, IsGeodesicLine L ∧ L 0 = K s ∧
      ∃ B, ∀ t : ℝ, dist (L t) (F (t • w)) ≤ B) :
    ∃ E : Plane → Y, IsFlat 2 E ∧ E 0 = K 0 ∧ ∀ z, dist (E z) (F z) ≤ C := by
  obtain ⟨G, h0, hr, hc, hb⟩ := sweep hcat hF hw hK hk hlines
  choose s t hst using coordinates hw hnp
  refine ⟨fun z => G (s z) (t z), Isometry.of_dist_eq (fun z z' => ?_), ?_, fun z => ?_⟩
  · rw [grid_metric hcat hF hv hw hr hc hb, hst, hst]
  · rw [← h0]
    exact dist_eq_zero.mp (by rw [grid_metric hcat hF hv hw hr hc hb, hst]; simp)
  · exact (show dist (G (s z) (t z)) (F z) ≤ C by
      simpa only [hst] using hb (s z) (t z))

end CarrierPeriod

/-- STA26 Lemma 2.7 on arbitrary proper CAT(0) subspaces. No uniform bound in
the ambient space is used. This discharges the separate input of 5.2. -/
theorem carrierPeriodInputs (X : Type*) [MetricSpace X] : CarrierPeriodInputs X := by
  constructor
  intro U _ hcat Λ hΛ F hF v w hv hw hnp x y hx L hL hL0 hLv M hM hM0 hMw
  obtain ⟨C, hc⟩ := hLv
  have hwline : IsGeodesicLine (fun t : ℝ => F (t • w)) := by
    simpa only [zero_add] using CarrierPeriod.flat_line hF hw 0
  obtain ⟨P, hp, hin, hlines⟩ := CarrierPeriod.parallel_set hcat hwline
  have hy : y ∈ P := hM0 ▸ hin M hM hMw
  have hplane (z : Plane) : F z ∈ P := by
    have h := hin _ (CarrierPeriod.flat_line hF hw z)
      ⟨‖z‖, fun t => by rw [hF.dist_eq, dist_eq_norm, add_sub_cancel_right]⟩
    simpa using h
  have hnear (t : ℝ) : Metric.infDist (L t) P ≤ C :=
    (Metric.infDist_le_dist_of_mem (hplane (t • v))).trans (hc t)
  obtain ⟨K, hK, hk, hd⟩ := CarrierPeriod.project_line hcat hL hp ⟨y, hy⟩ hnear
  have hkv (s : ℝ) : dist (K s) (F (s • v)) ≤ C + C := by
    refine (dist_triangle _ (L s) _).trans (add_le_add ?_ (hc s))
    rw [dist_comm, hd]
    exact hnear 0
  obtain ⟨E, he, he0, heF⟩ := CarrierPeriod.parallel_plane hcat hF hv hw hnp hK hkv
    (fun s => hlines _ (hk s))
  have hb := hΛ E F he hF ⟨_, heF⟩
  rw [he0] at hb
  have ht : Metric.infDist x (Set.range F) ≤ Metric.infDist (K 0) (Set.range F) +
      dist x (K 0) := Metric.infDist_le_infDist_add_dist
  have h0 := hd 0
  rw [hL0] at h0
  have hxy : Metric.infDist x P ≤ dist x y := Metric.infDist_le_dist_of_mem hy
  linarith only [hx, ht, hb, h0, hxy]

end StrongTitsCAT0
