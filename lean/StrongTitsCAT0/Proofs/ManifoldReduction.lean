-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Proofs.FourManifolds
public import StrongTitsCAT0.Proofs.BoundaryConsequences

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Finset.Preimage
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 2.3. Geometric reductions for Theorem 1.1

The entry point is `StrongTitsCAT0.theorem_1_1_reduction`.
`ManifoldInputs.toData` constructs the rank dichotomy used in the final proof.

* An equivariant de Rham product, dimension additivity and Brouwer's theorem
  give the product interface. The ambient action gives factor cocompactness.
* In the irreducible case, rank rigidity and Cartan's dimension bound exclude
  higher rank. The walk and the component classification are independent inputs.
* The proof constructs the component action, the two parallel-set actions,
  and a bound on the transverse factor. It uses compactness of bounded balls
  to turn unboundedness into a ray.
* Ambient cocompactness and local finiteness give finitely many singular angles.
  The meridian charts then give a uniform lower bound on pole distances.

Classical results are parameters of `ManifoldInputs`. In particular the
differential geometry of universal covers and the STA26 hitting-law results
are not developed here. The theorem in FourManifolds supplies the final subgroup
arguments, including the fixed transverse slice and the rank-three case.
-/

@[expose] public section

namespace StrongTitsCAT0.ManifoldReduction

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Brouwer's invariance of domain, needed only on whole Euclidean spaces. -/
def InvarianceOfDomain : Prop :=
  ∀ n : ℕ, n ≤ 4 → ∀ f : E n → E n, Continuous f → Function.Injective f →
    IsOpen (Set.range f)

/-- Coordinate subflats obtained by prepending zero coordinates. -/
theorem subflat {n d : ℕ} (h : n ≤ d) : ∃ i : E n → E d, Isometry i := by
  induction d, h using Nat.le_induction with
  | base => exact ⟨id, fun _ _ => rfl⟩
  | @succ d _ ih =>
    obtain ⟨i, hi⟩ := ih
    let j : E d → E (d + 1) := fun v => WithLp.toLp 2 (Fin.cons 0 (fun k => v k))
    have hj : Isometry j := by
      refine Isometry.of_dist_eq fun u v => ?_
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_succ]
      simp [j]
    exact ⟨j ∘ i, hj.comp hi⟩

/-- The global chart is supplied by Cartan--Hadamard. A full-dimensional
flat is open by Brouwer, and closed by completeness, so it fills the space. -/
theorem full_flat_surjective {X : Type*} [MetricSpace X] {n : ℕ}
    (hdom : InvarianceOfDomain) (hn : n ≤ 4) (chart : X ≃ₜ E n)
    {f : E n → X} (hf : IsFlat n f) : Function.Surjective f := by
  have ho : IsOpen (Set.range f) := by
    have hh := hdom n hn (chart ∘ f) (chart.continuous.comp hf.continuous)
      (chart.injective.comp hf.injective)
    simpa only [Set.range_comp, Set.preimage_image_eq _ chart.injective] using
      hh.preimage chart.continuous
  let _ : ConnectedSpace X := chart.connectedSpace_iff.mpr inferInstance
  have hwhole := IsClopen.eq_univ (s := Set.range f) ⟨hf.isClosedEmbedding.isClosed_range, ho⟩
    (Set.range_nonempty f)
  exact Set.range_eq_univ.mp hwhole

/-- This applies both to the universal cover and to its non-Euclidean factors. -/
theorem rank_lt_dimension {X : Type*} [MetricSpace X] {n : ℕ}
    (hdom : InvarianceOfDomain) (hn : n ≤ 4) (chart : X ≃ₜ E n)
    (hne : ¬ Nonempty (E n ≃ᵢ X)) {b : ℕ} (hb : n ≤ b + 1) :
    HasFlatRankLE X b := by
  intro d f hf
  by_contra! h
  obtain ⟨i, hi⟩ := subflat (show n ≤ d by omega)
  have hfi : Isometry (f ∘ i) := hf.comp hi
  exact hne ⟨⟨Equiv.ofBijective (f ∘ i)
    ⟨hfi.injective, full_flat_surjective hdom hn chart hfi⟩, hfi⟩⟩

/-! ## Rays and parallel sets -/

/-- A proper unbounded CAT(0) space has a ray from every point. Only existence
of segments is used in addition to properness. -/
theorem ray_of_unbounded {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (hY : IsCAT0 Y) (o : Y) (hu : ¬ Bornology.IsBounded (Set.univ : Set Y)) :
    Nonempty (GeodesicRay o) := by
  have far (n : ℕ) : ∃ y : Y, (n : ℝ) < dist o y := by
    by_contra! h
    apply hu
    refine (Metric.isBounded_iff_subset_closedBall o).mpr ⟨n, fun y _ => ?_⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact h y
  choose y hy using far
  choose γ hγ using fun n => hY.1 o (y n)
  let L (n : ℕ) := dist o (y n)
  have hL (n : ℕ) : 0 < L n := lt_of_le_of_lt (Nat.cast_nonneg n) (hy n)
  let clip (n : ℕ) (s : ℝ) := min (max s 0) (L n)
  have hclip (n : ℕ) (s : ℝ) : clip n s / L n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (le_min (le_max_right _ _) (hL n).le) (hL n).le,
      (div_le_one (hL n)).mpr (min_le_right _ _)⟩
  let F (n : ℕ) (s : ℝ) := γ n (clip n s / L n)
  have hdist (n : ℕ) (s t : ℝ) : dist (F n s) (F n t) = |clip n s - clip n t| := by
    dsimp only [F]
    rw [(hγ n).2.2 _ (hclip n s) _ (hclip n t), ← sub_div, abs_div, abs_of_pos (hL n)]
    exact div_mul_cancel₀ _ (hL n).ne'
  have hlip (n : ℕ) (s t : ℝ) : dist (F n s) (F n t) ≤ |s - t| := by
    rw [hdist]
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    exact max_le (abs_max_sub_max_le_abs _ _ _) (by simp)
  have hzero (n : ℕ) : F n 0 = o := by simp [F, clip, (hL n).le, (hγ n).1]
  obtain ⟨ψ, σ, hψ, hσ, _⟩ := extract_1lip_limit o F hlip 0 (fun n => by simp [hzero])
  refine ⟨⟨fun t => σ t, ?_, ?_⟩⟩
  · have ht := hσ 0
    simp only [hzero] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · intro s t
    have top : Filter.Tendsto (fun k => L (ψ k)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun k => (hy (ψ k)).le)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hψ.tendsto_atTop)
    apply tendsto_nhds_unique ((hσ s).dist (hσ t))
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.tendsto_atTop.mp top (max (s : ℝ) (t : ℝ))] with k hk
    rw [hdist, show clip (ψ k) s = s from by
      simp [clip, min_eq_left ((le_max_left _ _).trans hk)],
      show clip (ψ k) t = t from by
        simp [clip, min_eq_left ((le_max_right _ _).trans hk)]]


section Boundary

variable {X : Type*} [MetricSpace X] {o : X}

/-- Sublinear errors from moving basepoints do not obstruct the strict
angle bound. We only need the slope 3/2, strictly between √2 and 2. -/
theorem angle_lt_pi_of_dist_bound (hX : IsCAT0 X) (ξ η : GeodesicRay o)
    (B : ℝ) (hB : ∀ t : NNReal, dist (ξ t) (η t) ≤ 3 / 2 * (t : ℝ) + B) :
    titsAngle ξ η < Real.pi := by
  suffices hu : (⨆ s : Set.Ioi (0 : ℝ),
      dist (ξ ⟨s.1, s.2.le⟩) (η ⟨s.1, s.2.le⟩) / (2 * s.1)) ≤ 7 / 8 by
    unfold titsAngle
    linarith [Real.arcsin_lt_pi_div_two.mpr (hu.trans_lt (by norm_num : (7 : ℝ) / 8 < 1))]
  apply ciSup_le
  intro s
  let T := s.1 + 4 * |B|
  have hs : 0 < s.1 := s.2
  have hsT : s.1 ≤ T := by dsimp [T]; linarith [abs_nonneg B]
  have hT := hs.trans_le hsT
  let t : NNReal := ⟨T, hT.le⟩
  let r (q : GeodesicRay o) (u : ℝ) := q (Real.toNNReal (u * T))
  have segment (q : GeodesicRay o) : IsGeodesicSegment o (q t) (r q) := by
    refine ⟨by simp [r, q.map_zero'], ?_, fun a ha b hb => ?_⟩
    · exact congrArg q (NNReal.eq (by rw [one_mul, Real.coe_toNNReal _ hT.le]; rfl))
    · dsimp only [r]
      rw [q.dist_eq, dist_comm o, ray_dist_base, Real.coe_toNNReal _ (mul_nonneg ha.1 hT.le),
        Real.coe_toNNReal _ (mul_nonneg hb.1 hT.le), ← sub_mul, abs_mul, abs_of_pos hT]
      rfl
  have he (q : GeodesicRay o) : r q (s.1 / T) = q ⟨s.1, hs.le⟩ := by
    exact congrArg q (NNReal.eq (by rw [div_mul_cancel₀ _ hT.ne', Real.coe_toNNReal _ hs.le]; rfl))
  have h := dist_geodesic_le_of_same_origin hX (segment ξ) (segment η)
    (show s.1 / T ∈ Set.Icc (0 : ℝ) 1 from
      ⟨div_nonneg hs.le hT.le, (div_le_one hT).mpr hsT⟩)
  rw [he, he] at h
  have hlarge : dist (ξ t) (η t) ≤ 7 / 4 * T := by
    have ht := hB t
    change dist (ξ t) (η t) ≤ 3 / 2 * T + B at ht
    dsimp [T] at ht ⊢
    linarith [le_abs_self B]
  apply (div_le_iff₀ (by linarith : 0 < 2 * s.1)).mpr
  calc
    _ ≤ s.1 / T * (7 / 4 * T) := h.trans (mul_le_mul_of_nonneg_left hlarge
      (div_nonneg hs.le hT.le))
    _ = _ := by rw [← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hT.ne']; ring

abbrev Component (o : X) (C : Type*) [MetricSpace C] := TitsBoundaryComponent o C

/-- Rays asymptotic to a ray in the flat based at its origin. -/
def flatBoundary (o : X) {d : ℕ} (f : E d → X) : Set (GeodesicRay o) :=
  {ξ | ∃ (u : GeodesicRay (0 : E d)) (B : ℝ),
    ∀ t : NNReal, dist (ξ t) (f (u t)) ≤ B}

variable [ProperSpace X] {C : Type*} [MetricSpace C]

/-- In the parallel product, a transverse ray would have endpoint at angular
distance less than π from a horizontal endpoint. It is thus in the component,
but cannot stay a bounded distance from any horizontal ray. -/
theorem no_transverse_ray {Y : Type*} [MetricSpace Y] {d : ℕ}
    (hX : IsCAT0 X) (c : Component o C) (y : Y) (e : E d → Y → X)
    (he : ∀ u v a b, dist (e u a) (e v b) ^ 2 = dist u v ^ 2 + dist a b ^ 2)
    (hc : Set.range c.embed = flatBoundary o (fun u => e u y)) :
    ¬ Nonempty (GeodesicRay y) := by
  rintro ⟨ρ⟩
  let _ := c.connected
  obtain ⟨p⟩ := (inferInstance : Nonempty C)
  have horiz (x : C) : c.embed x ∈ flatBoundary o (fun u => e u y) := by
    rw [← hc]; exact Set.mem_range_self x
  obtain ⟨u, B, hu⟩ := horiz p
  let v : GeodesicRay (e 0 y) :=
    { toFun := fun t => e 0 (ρ t)
      map_zero' := by rw [ρ.map_zero']
      dist_eq := by
        intro s t
        have h := he 0 0 (ρ s) (ρ t)
        rw [dist_self, ρ.dist_eq, zero_pow (by norm_num), zero_add] at h
        exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp h }
  obtain ⟨ξ, _, _, _, _, hξ, _⟩ := exists_ray_from_asymptotic hX o v
  have hsq (w : GeodesicRay (0 : E d)) (t : NNReal) :
      dist (e (w t) y) (v t) ^ 2 = (t : ℝ) ^ 2 + (t : ℝ) ^ 2 := by
    change dist (e (w t) y) (e 0 (ρ t)) ^ 2 = _
    rw [he, ray_dist_base, dist_comm y, ray_dist_base]
  have htri (x : C) (w : GeodesicRay (0 : E d)) (t : NNReal) :
      dist (c.embed x t) (ξ t) ≤ dist (c.embed x t) (e (w t) y) +
        dist (e (w t) y) (v t) + dist o (e 0 y) := by
    refine (dist_triangle _ (v t) _).trans (add_le_add (dist_triangle _ _ _) ?_)
    rw [dist_comm]; exact hξ t
  have hang : titsAngle (c.embed p) ξ < Real.pi := by
    apply angle_lt_pi_of_dist_bound hX _ _ (B + dist o (e 0 y))
    intro t
    have hv : dist (e (u t) y) (v t) ≤ 3 / 2 * (t : ℝ) := by
      apply (sq_le_sq₀ dist_nonneg (mul_nonneg (by norm_num) t.2)).mp
      rw [hsq]
      ring_nf
      exact mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg _)
    linarith [htri p u t, hu t]
  obtain ⟨x, hx⟩ := c.closed p ξ hang
  obtain ⟨w, D, hw⟩ := horiz x
  obtain ⟨n, hn⟩ := exists_nat_gt (D + dist o (e 0 y))
  let t : NNReal := n
  have ht : D + dist o (e 0 y) < (t : ℝ) := by simpa [t] using hn
  have hl : (t : ℝ) ≤ dist (e (w t) y) (v t) := by
    apply (sq_le_sq₀ t.2 dist_nonneg).mp
    rw [hsq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hw' := hw t
  rw [hx, dist_comm] at hw'
  linarith [dist_triangle (e (w t) y) (ξ t) (v t), hξ t]

end Boundary


/-! ## Intersecting walls and singular angles -/

/-- The wall facts from Schroeder, Hummel--Schroeder and Xie used below.
An angle off the locus of distinct intersecting pairs is irrelevant.
Cocompactness on X suffices, so no orbit list or stabilizer action is required. -/
structure Walls (Γ X : Type*) [Group Γ] [MetricSpace X] [MulAction Γ X] where
  W : Type
  act : MulAction Γ W
  carrier : W → Set X
  nonempty : ∀ w, (carrier w).Nonempty
  local_fin : LocallyFinite carrier
  equivariant : ∀ g : Γ, ∀ w x, g • x ∈ carrier (g • w) ↔ x ∈ carrier w
  angle : W → W → ℝ
  invariant : ∀ (g : Γ) w v, angle (g • w) (g • v) = angle w v
  range : ∀ w v, w ≠ v → (carrier w ∩ carrier v).Nonempty →
    angle w v ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)

namespace Walls

variable {Γ X : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]

def meets (A : Walls Γ X) (w v : A.W) : Prop :=
  w ≠ v ∧ (A.carrier w ∩ A.carrier v).Nonempty

/-- Recenter *the intersection point* in the compact set witnessing
cocompactness. Both recentered walls then lie in a single finite list. -/
theorem finite_pair_representatives (A : Walls Γ X) (hact : IsGeometricAction Γ X) :
    ∃ P : Set (A.W × A.W), P.Finite ∧
      ∀ w v, A.meets w v → ∃ g : Γ, (A.act.smul g w, A.act.smul g v) ∈ P := by
  let _ := A.act
  obtain ⟨K, hK, hcover⟩ := hact.2.2.2
  have hf := A.local_fin.finite_nonempty_inter_compact hK
  refine ⟨_, hf.prod hf, ?_⟩
  rintro w v ⟨_, x, hw, hv⟩
  obtain ⟨g, k, hk, rfl⟩ := hcover x
  have move (u : A.W) (hu : g • k ∈ A.carrier u) : k ∈ A.carrier (g⁻¹ • u) := by
    simpa only [inv_smul_smul] using (A.equivariant g⁻¹ u _).mpr hu
  exact ⟨g⁻¹, ⟨k, move w hw, hk⟩, ⟨k, move v hv, hk⟩⟩

def angles (A : Walls Γ X) : Set ℝ :=
  {a | ∃ w v, A.meets w v ∧ a = A.angle w v}

theorem finite_angles (A : Walls Γ X) (hact : IsGeometricAction Γ X) :
    A.angles.Finite := by
  obtain ⟨P, hP, rep⟩ := A.finite_pair_representatives hact
  apply (hP.image (fun p => A.angle p.1 p.2)).subset
  rintro _ ⟨w, v, h, rfl⟩
  obtain ⟨g, hg⟩ := rep w v h
  exact ⟨_, hg, A.invariant g w v⟩

/-- Meridian lengths and the two possible subarcs of an intersection circle. -/
def edgeLength (A : Walls Γ X) (l : ℝ) : Prop :=
  l = Real.pi ∨ ∃ a ∈ A.angles, l = a ∨ l = Real.pi - a

theorem edge_lower_bound (A : Walls Γ X) (hact : IsGeometricAction Γ X) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ Real.pi ∧ ∀ l, A.edgeLength l → δ ≤ l := by
  have hangle : ∀ a ∈ A.angles, a ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) := by
    rintro _ ⟨w, v, h, rfl⟩
    exact A.range w v h.1 h.2
  obtain ⟨δ, hδ, hmin⟩ := Set.exists_min_image _ id ((A.finite_angles hact).insert Real.pi)
    ⟨_, Set.mem_insert _ _⟩
  have hpos : 0 < δ := by
    rcases Set.mem_insert_iff.mp hδ with rfl | h
    · exact Real.pi_pos
    · exact (hangle _ h).1
  have hpi : δ ≤ Real.pi := hmin _ (Set.mem_insert _ _)
  refine ⟨δ, hpos, hpi, ?_⟩
  rintro _ (rfl | ⟨a, ha, h⟩)
  · exact hpi
  have hle : δ ≤ a := hmin _ (Set.mem_insert_of_mem _ ha)
  rcases h with rfl | rfl
  · exact hle
  · linarith [(hangle a ha).2]

end Walls

/-! ## Wall boundaries -/

/-- Only the local interval data in the wall-boundary description are needed.
The complete interval is isometric in the Tits metric (it lies in a wall).
Its interior is open and contains no pole. -/
structure EdgeThrough {C : Type*} [MetricSpace C] (V : Set C) (p : C) where
  L : ℝ
  arc : ℝ → C
  iso : ∀ s ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Icc (0 : ℝ) L,
    dist (arc s) (arc t) = |s - t|
  inside : p ∈ arc '' Set.Ioo (0 : ℝ) L
  open_arc : IsOpen (arc '' Set.Ioo (0 : ℝ) L)
  no_poles : ∀ t ∈ Set.Ioo (0 : ℝ) L, arc t ∉ V

section Edges

variable {C : Type*} [MetricSpace C] {V : Set C} {p : C}

/-- A connected set meeting the open edge and its complement must hit a tip. -/
theorem EdgeThrough.exit (e : EdgeThrough V p) {K : Set C} (hk : IsPreconnected K)
    (hp : p ∈ K) (hv : (K ∩ V).Nonempty) : e.arc 0 ∈ K ∨ e.arc e.L ∈ K := by
  have hc : ContinuousOn e.arc (Set.Icc 0 e.L) := by
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    refine ⟨ε, hε, fun t ht h => ?_⟩
    rwa [e.iso t ht s hs, ← Real.dist_eq]
  have hcl : closure (e.arc '' Set.Ioo 0 e.L) ⊆ e.arc '' Set.Icc 0 e.L :=
    (isCompact_Icc.image_of_continuousOn hc).isClosed.closure_subset_iff.mpr
      (Set.image_mono Set.Ioo_subset_Icc_self)
  by_contra! h
  obtain ⟨v, hvK, hvV⟩ := hv
  have hs : K ⊆ e.arc '' Set.Ioo 0 e.L := by
    apply hk.subset_of_closure_inter_subset e.open_arc ⟨p, hp, e.inside⟩
    rintro x ⟨hx, hxK⟩
    obtain ⟨t, ht, rfl⟩ := hcl hx
    refine ⟨t, ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩, rfl⟩
    · rintro rfl; exact h.1 hxK
    · intro he; rw [he] at hxK; exact h.2 hxK
  obtain ⟨t, ht, rfl⟩ := hs hvK
  exact e.no_poles t ht hvV

/-- Any nonconstant subarc contains a non-pole, since there are just
countably many walls. This does not assume discreteness of the pole set. -/
theorem exists_nonpole (hV : V.Countable) {a b : C} {γ : ℝ → C}
    (hg : IsUnitGeodesic a b γ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t ≤ dist a b) : ∃ u ∈ Set.Ioo s t, γ u ∉ V := by
  by_contra! h
  have hsub : Set.Ioo s t ⊆ dist a '' V := by
    intro u hu
    exact ⟨γ u, h u hu, dist_isUnitGeodesic_left hg
      ⟨hs.trans hu.1.le, hu.2.le.trans ht⟩⟩
  exact hst.not_ge (Cardinal.Real.Ioo_countable_iff.mp ((hV.image _).mono hsub))

/-- A geodesic between different poles crosses at least one whole edge. -/
theorem vertex_separation (hV : V.Countable) {δ : ℝ}
    (hedge : ∀ p ∉ V, ∃ e : EdgeThrough V p, δ ≤ e.L)
    {a b : C} (ha : a ∈ V) (hb : b ∈ V) (hne : a ≠ b)
    {γ : ℝ → C} (hg : IsUnitGeodesic a b γ) : δ ≤ dist a b := by
  obtain ⟨t, ht, hp⟩ := exists_nonpole hV hg le_rfl (dist_pos.mpr hne) le_rfl
  obtain ⟨e, hδ⟩ := hedge (γ t) hp
  have hc := continuousOn_isUnitGeodesic hg
  have hl := e.exit (isPreconnected_Icc.image γ (hc.mono
      (Set.Icc_subset_Icc le_rfl ht.2.le))) ⟨t, ⟨ht.1.le, le_rfl⟩, rfl⟩
      ⟨a, ⟨0, ⟨le_rfl, ht.1.le⟩, hg.1⟩, ha⟩
  have hr := e.exit (isPreconnected_Icc.image γ (hc.mono
      (Set.Icc_subset_Icc ht.1.le le_rfl))) ⟨t, ⟨le_rfl, ht.2.le⟩, rfl⟩
      ⟨b, ⟨_, ⟨ht.2.le, le_rfl⟩, hg.2.1⟩, hb⟩
  have hd (x y : C) (hx : x ∈ γ '' Set.Icc 0 t) (hy : y ∈ γ '' Set.Icc t (dist a b)) :
      (x = y → x = γ t) ∧ dist x y ≤ dist a b := by
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    have huv := hu.2.trans hv.1
    have heq := hg.2.2 u ⟨hu.1, hu.2.trans ht.2.le⟩ v ⟨ht.1.le.trans hv.1, hv.2⟩
    rw [abs_of_nonpos (sub_nonpos.mpr huv)] at heq
    refine ⟨?_, by linarith [hu.1, hv.2]⟩
    intro h
    rw [h, dist_self] at heq
    have hut : u = t := by linarith [hu.2, hv.1]
    rw [hut]
  obtain ⟨r, hr', he⟩ := e.inside
  have hL := hr'.1.trans hr'.2
  have hlen : dist (e.arc 0) (e.arc e.L) = e.L := by
    rw [e.iso _ ⟨le_rfl, hL.le⟩ _ ⟨hL.le, le_rfl⟩, zero_sub, abs_neg, abs_of_pos hL]
  rcases hl with hl | hl <;> rcases hr with hr | hr
  · have h := (hd _ _ hl hr).1 rfl
    have h0 := e.iso 0 ⟨le_rfl, hL.le⟩ r ⟨hr'.1.le, hr'.2.le⟩
    rw [he, h, dist_self, zero_sub, abs_neg, abs_of_pos hr'.1] at h0
    exact (hr'.1.ne h0).elim
  · exact hδ.trans (hlen ▸ (hd _ _ hl hr).2)
  · rw [dist_comm] at hlen
    exact hδ.trans (hlen ▸ (hd _ _ hl hr).2)
  · have h := (hd _ _ hl hr).1 rfl
    have h0 := e.iso e.L ⟨hL.le, le_rfl⟩ r ⟨hr'.1.le, hr'.2.le⟩
    rw [he, h, dist_self, abs_of_pos (sub_pos.mpr hr'.2)] at h0
    linarith [hr'.2]

end Edges


/-- The open-arc condition of the metric graph interface follows from local
edge charts. The two points at radius r on a short subarc exhaust the points
at that radius in the chart. -/
theorem open_subarc {C : Type*} [MetricSpace C] {V : Set C}
    (hedge : ∀ p ∉ V, Nonempty (EdgeThrough V p))
    (q : ℝ → C) (l : ℝ)
    (hq : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ t ∈ Set.Icc (0 : ℝ) l, dist (q s) (q t) = |s - t|)
    (hv : ∀ t ∈ Set.Ioo (0 : ℝ) l, q t ∉ V) : IsOpen (q '' Set.Ioo 0 l) := by
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨e⟩ := hedge _ (hv t ht)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp e.open_arc _ e.inside
  refine ⟨min ε (min t (l - t)), lt_min hε (lt_min ht.1 (sub_pos.mpr ht.2)), ?_⟩
  intro x hx
  let r := dist x (q t)
  have hr : 0 ≤ r := dist_nonneg
  have hlt : r < ε ∧ r < t ∧ r < l - t := by
    simpa only [Metric.mem_ball, lt_min_iff] using hx
  rcases hr.eq_or_lt with h0 | hpos
  · have heq : x = q t := dist_eq_zero.mp h0.symm
    exact ⟨t, ht, heq.symm⟩
  have hm : t - r ∈ Set.Ioo 0 l := ⟨by linarith [hlt.2.1], by linarith [ht.2]⟩
  have hp : t + r ∈ Set.Ioo 0 l := ⟨by linarith [ht.1], by linarith [hlt.2.2]⟩
  have coord (z : C) (hz : dist z (q t) = r) :
      ∃ u ∈ Set.Ioo 0 e.L, e.arc u = z := hb (Metric.mem_ball.mpr (hz.trans_lt hlt.1))
  have hi := @Set.Ioo_subset_Icc_self ℝ _ 0 l
  have dm : dist (q (t-r)) (q t) = r := by
    rw [hq _ (hi hm) _ (hi ht), abs_of_nonpos (by linarith)]; ring
  have dp : dist (q (t+r)) (q t) = r := by
    rw [hq _ (hi hp) _ (hi ht), add_sub_cancel_left, abs_of_nonneg hr]
  obtain ⟨a, ha, ea⟩ := coord (q (t-r)) dm
  obtain ⟨b, hb', eb⟩ := coord (q (t+r)) dp
  obtain ⟨c, hc, ec⟩ := coord x rfl
  obtain ⟨d, hd, ed⟩ := e.inside
  have he (u : ℝ) (hu : u ∈ Set.Ioo 0 e.L) (hz : dist (e.arc u) (q t) = r) :
      |u - d| = r := by
    rw [← e.iso _ (Set.Ioo_subset_Icc_self hu) _ (Set.Ioo_subset_Icc_self hd), ed]
    exact hz
  have hca := abs_eq_abs.mp ((he c hc (by rw [ec])).trans (he a ha (ea ▸ dm)).symm)
  have hcb := abs_eq_abs.mp ((he c hc (by rw [ec])).trans (he b hb' (eb ▸ dp)).symm)
  have hab : a ≠ b := by
    intro h
    have hx' := hq _ (hi hm) _ (hi hp)
    rw [← ea, ← eb, h, dist_self, abs_of_neg (by linarith)] at hx'
    linarith
  have h : c = a ∨ c = b := by
    rcases hca with h | h
    · left; linarith
    rcases hcb with h' | h'
    · right; linarith
    · exact (hab (by linarith)).elim
  rcases h with h | h
  · exact ⟨_, hm, ea.symm.trans ((congrArg e.arc h.symm).trans ec)⟩
  · exact ⟨_, hp, eb.symm.trans ((congrArg e.arc h.symm).trans ec)⟩


/-- Metric facts used from the Tits boundary theorem and the CAT(1)
geodesic theorem (BH99, II.9 and II.1.4). The last field is continuous
dependence of the short geodesic on its endpoint, stopped at distance t.
There is no assumption about cycles, vertices or the shape of triangles. -/
structure TitsMetric (C : Type*) [MetricSpace C] : Prop where
  complete : CompleteSpace C
  length : ∀ (x y : C) (ε : ℝ), 0 < ε →
    ∃ α : ℝ → C, ContinuousOn α (Set.Icc (0 : ℝ) 1) ∧ α 0 = x ∧ α 1 = y ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, dist x (α s) + dist (α s) y ≤ dist x y + ε
  geodesic : ∀ x y : C, dist x y < Real.pi → ∃ γ : ℝ → C, IsUnitGeodesic x y γ
  radial : ∀ (a : C) (t : ℝ), 0 ≤ t → ∃ R : C → C,
    ContinuousOn R (Metric.ball a Real.pi) ∧
    ∀ z, dist a z < Real.pi → ∀ γ, IsUnitGeodesic a z γ → R z = γ (min t (dist a z))



/-- A wall meridian in the description of alternative (iv) (Sch89, HS98,
Xie04 §5.2). The interior contains at most one other pole, in the case
of an intersection circle. Its acute distance to the endpoint pair is
the singular angle. Away from poles the meridian contains a neighborhood.
No metric graph, edge lengths or discreteness are assumed. -/
structure Meridian {Γ X : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]
    (A : Walls Γ X) {o : X} {C : Type*} [MetricSpace C] (c : Component o C)
    (V : Set C) (pole : A.W → Bool → GeodesicRay o) (p : C) where
  w : A.W
  m : ℝ → C
  start : c.embed (m 0) = pole w false
  finish : c.embed (m Real.pi) = pole w true
  iso : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
    dist (m s) (m t) = |s - t|
  inside : p ∈ m '' Set.Ioo 0 Real.pi
  chart : ∀ t ∈ Set.Ioo 0 Real.pi, m t ∉ V →
    ∃ r : ℝ, 0 < r ∧ Metric.ball (m t) r ⊆ m '' Set.Icc 0 Real.pi
  cross : ∀ t ∈ Set.Ioo 0 Real.pi, m t ∈ V →
    ∃ v i, A.meets w v ∧ c.embed (m t) = pole v i ∧
      A.angle w v = min t (Real.pi - t)
  unique : ∀ s ∈ Set.Ioo 0 Real.pi, m s ∈ V →
    ∀ t ∈ Set.Ioo 0 Real.pi, m t ∈ V → s = t

/-- All marked points are wall poles and the local description above
covers the rest of the component. -/
structure WallCharts {Γ X : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]
    (A : Walls Γ X) {o : X} {C : Type*} [MetricSpace C] (c : Component o C) where
  V : Set C
  pole : A.W → Bool → GeodesicRay o
  poles : ∀ p, p ∈ V ↔ ∃ w i, pole w i = c.embed p
  meridian : ∀ p ∉ V, Nonempty (Meridian A c V pole p)

/-- Cut a meridian at its interior pole, if any. This gives the three
possible lengths π, α and π-α and proves openness of the resulting arc. -/
theorem WallCharts.edge {Γ X : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]
    {A : Walls Γ X} {o : X} {C : Type*} [MetricSpace C] {c : Component o C}
    (P : WallCharts A c) (p : C) (hp : p ∉ P.V) :
    ∃ e : EdgeThrough P.V p, A.edgeLength e.L := by
  obtain ⟨M⟩ := P.meridian p hp
  obtain ⟨s, hs, he⟩ := M.inside
  have cut (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ Real.pi) (h : s ∈ Set.Ioo a b)
      (clear : ∀ t ∈ Set.Ioo a b, M.m t ∉ P.V) (hl : A.edgeLength (b-a)) :
      ∃ e : EdgeThrough P.V p, A.edgeLength e.L := by
    have shift (t : ℝ) (ht : t ∈ Set.Ioo 0 (b-a)) : t+a ∈ Set.Ioo a b :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have sub (t : ℝ) (ht : t ∈ Set.Icc 0 (b-a)) : t+a ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨⟨b-a, fun t => M.m (t+a), ?_, ?_, ?_, fun t ht => clear _ (shift _ ht)⟩, hl⟩
    · intro u hu v hv
      rw [M.iso _ (sub u hu) _ (sub v hv), add_sub_add_right_eq_sub]
    · exact ⟨s-a, ⟨sub_pos.mpr h.1, sub_lt_sub_right h.2 a⟩, by simpa using he⟩
    · apply Metric.isOpen_iff.mpr
      rintro _ ⟨t, ht, rfl⟩
      have ht' := shift t ht
      obtain ⟨r, hr, hball⟩ := M.chart _ ⟨ha.trans_lt ht'.1, ht'.2.trans_le hb⟩ (clear _ ht')
      refine ⟨min r (min t (b-a-t)), lt_min hr (lt_min ht.1 (sub_pos.mpr ht.2)), ?_⟩
      intro z hz
      rw [Metric.mem_ball, lt_min_iff, lt_min_iff] at hz
      obtain ⟨u, hu, rfl⟩ := hball (Metric.mem_ball.mpr hz.1)
      have hd := hz.2
      rw [M.iso _ hu _ (sub t (Set.Ioo_subset_Icc_self ht)), abs_lt, abs_lt] at hd
      exact ⟨u-a, ⟨by linarith [hd.1.1], by linarith [hd.2.2]⟩, by simp⟩
  by_cases cross : ∃ t ∈ Set.Ioo 0 Real.pi, M.m t ∈ P.V
  · obtain ⟨t, ht, hv⟩ := cross
    obtain ⟨v, _, hm, _, hang⟩ := M.cross t ht hv
    have hα : min t (Real.pi - t) ∈ A.angles := ⟨M.w, v, hm, hang.symm⟩
    have hne : s ≠ t := by rintro rfl; exact hp (he ▸ hv)
    rcases lt_or_gt_of_ne hne with h | h
    · apply cut 0 t le_rfl ht.2.le ⟨hs.1, h⟩
      · intro u hu hv'
        exact hu.2.ne (M.unique u ⟨hu.1, hu.2.trans ht.2⟩ hv' t ht hv)
      · refine Or.inr ⟨_, hα, ?_⟩
        rcases le_total t (Real.pi-t) with h' | h'
        · left; rw [min_eq_left h', sub_zero]
        · right; rw [min_eq_right h']; ring
    · apply cut t Real.pi ht.1.le le_rfl ⟨h, hs.2⟩
      · intro u hu hv'
        exact hu.1.ne (M.unique t ht hv u ⟨ht.1.trans hu.1, hu.2⟩ hv')
      · refine Or.inr ⟨_, hα, ?_⟩
        rcases le_total t (Real.pi-t) with h' | h'
        · right; rw [min_eq_left h']
        · left; rw [min_eq_right h']
  · push Not at cross
    exact cut 0 Real.pi le_rfl le_rfl hs cross (Or.inl (sub_zero _))

/-- Assemble the graph used by Theorem 2.4 from the raw wall geometry.
Uniqueness, pole separation and the open-subarc property imply the
no-short-cycle theorem of the metric graph module. -/
theorem wall_graph {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [MulAction Γ X]
    (hact : IsGeometricAction Γ X) {A : Walls Γ X} {o : X} {C : Type*} [MetricSpace C]
    {c : Component o C} (D : TitsMetric C) (P : WallCharts A c) :
    Nonempty (CompleteCAT1MetricGraph C) := by
  have hw := A.local_fin.countable_univ A.nonempty
  have hp : P.V.Countable := by
    have h := hw.biUnion (fun w _ => Set.countable_range (P.pole w))
    apply (h.preimage c.inj).mono
    intro p hp
    obtain ⟨w, i, hi⟩ := (P.poles p).mp hp
    exact Set.mem_biUnion (Set.mem_univ w) ⟨i, hi⟩
  have he (p : C) (hv : p ∉ P.V) : Nonempty (EdgeThrough P.V p) := by
    obtain ⟨e, _⟩ := P.edge p hv
    exact ⟨e⟩
  obtain ⟨δ, hδ, hπ, hmin⟩ := A.edge_lower_bound hact
  refine ⟨⟨D.complete, D.length, ?_, δ, hδ, P.V, ?_, ?_⟩⟩
  · intro x y hxy
    refine ⟨D.geodesic x y hxy, ?_⟩
    intro α β ha hb t ht
    obtain ⟨R, _, hR⟩ := D.radial x t ht.1
    have h := (hR y hxy α ha).symm.trans (hR y hxy β hb)
    rwa [min_eq_left ht.2] at h
  · intro a ha b hb hne
    by_cases h : dist a b < Real.pi
    · obtain ⟨γ, hγ⟩ := D.geodesic a b h
      apply vertex_separation hp _ ha hb hne hγ
      intro p hv
      obtain ⟨e, hl⟩ := P.edge p hv
      exact ⟨e, hmin _ hl⟩
    · exact hπ.trans (le_of_not_gt h)
  · exact fun q l _ _ => open_subarc he q l


/-! ## The walk and the invariant component -/

section Dynamics

variable {X G C : Type*} [MetricSpace X] [Group G] [MulAction G X]
    [MetricSpace C] {o : X}

/-- Asymptotic equivariance, without presupposing an action on components. -/
def Moves (g : G) (ξ η : GeodesicRay o) : Prop :=
  ∃ B : ℝ, ∀ t : NNReal, dist (η t) (g • ξ t) ≤ B

theorem Moves.unique (hX : IsCAT0 X) {g : G} {ξ η ζ : GeodesicRay o}
    (h : Moves g ξ η) (h' : Moves g ξ ζ) : η = ζ := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨D, hD⟩ := h'
  refine geodesicRay_eq_of_bounded_dist hX ⟨B+D, fun t => ?_⟩
  apply (dist_triangle _ (g • ξ t) _).trans
  rw [dist_comm _ (ζ t)]
  exact add_le_add (hB t) (hD t)

theorem Moves.mul (hi : ∀ g : G, Isometry (fun x : X => g • x))
    {g k : G} {ξ η ζ : GeodesicRay o} (h : Moves g η ζ) (h' : Moves k ξ η) :
    Moves (g * k) ξ ζ := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨D, hD⟩ := h'
  refine ⟨B+D, fun t => ?_⟩
  rw [mul_smul]
  apply (dist_triangle _ (g • η t) _).trans
  exact add_le_add (hB t) (((hi g).dist_eq _ _).trans_le (hD t))

/-- A translated ray can always be rebased. -/
theorem exists_move [ProperSpace X] (hX : IsCAT0 X) {g : G}
    (hi : Isometry (fun x : X => g • x)) (ξ : GeodesicRay o) :
    ∃ η, Moves g ξ η := by
  let q : GeodesicRay (g • o) :=
    { toFun := fun t => g • ξ t
      map_zero' := by rw [ξ.map_zero']
      dist_eq := fun s t => (hi.dist_eq _ _).trans (ξ.dist_eq s t) }
  obtain ⟨η, _, _, _, _, h, _⟩ := exists_ray_from_asymptotic hX o q
  exact ⟨η, _, h⟩

/-- A translated component which meets C equals C. Here we only need the
forward containment. Propagate from the meeting point by short Tits steps. -/
theorem move_component [ProperSpace X] (hX : IsCAT0 X) {g : G}
    (hi : Isometry (fun x : X => g • x)) (c : Component o C)
    (hmeet : ∃ p q : C, Moves g (c.embed p) (c.embed q)) :
    ∀ x : C, ∃ y : C, Moves g (c.embed x) (c.embed y) := by
  let S := {x : C | ∃ y : C, Moves g (c.embed x) (c.embed y)}
  have step (x y : C) (hx : x ∈ S) (hxy : dist x y < Real.pi / 3) : y ∈ S := by
    obtain ⟨z, B, hB⟩ := hx
    obtain ⟨η, D, hD⟩ := exists_move hX hi (c.embed y)
    have hang : titsAngle (c.embed z) η < Real.pi := by
      apply angle_lt_pi_of_dist_bound hX _ _ (B + D)
      intro t
      have hs : Real.sin (titsAngle (c.embed x) (c.embed y) / 2) ≤ 1 / 2 := by
        rw [← Real.sin_pi_div_six]
        apply Real.sin_le_sin_of_le_of_le_pi_div_two
        · linarith [Real.pi_pos, titsAngle_nonneg (c.embed x) (c.embed y)]
        · linarith [Real.pi_pos]
        · linarith [c.angle_le x y]
      have hdist : dist (g • c.embed x t) (g • c.embed y t) ≤ (t : ℝ) := by
        apply (hi.dist_eq _ _).trans_le
        apply (dist_rays_le_two_mul_sin_half_titsAngle _ _ t).trans
        exact (mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) t.2)).trans_eq
          (by ring_nf; rfl)
      have h₁ := dist_triangle (c.embed z t) (g • c.embed x t) (η t)
      have h₂ := dist_triangle (g • c.embed x t) (g • c.embed y t) (η t)
      rw [dist_comm _ (η t)] at h₂
      have h₃ : 0 ≤ (t : ℝ) := t.2
      linarith [hB t, hD t, dist_comm (g • c.embed y t) (η t),
        dist_comm (g • c.embed x t) (η t)]
    obtain ⟨w, hw⟩ := c.closed z η hang
    exact ⟨w, D, by rw [hw]; exact hD⟩
  have ho : IsOpen S := Metric.isOpen_iff.mpr fun x hx =>
    ⟨_, div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 3), fun y hy =>
      step x y hx (by rwa [Metric.mem_ball, dist_comm] at hy)⟩
  have hc : IsClosed S := isOpen_compl_iff.mp (Metric.isOpen_iff.mpr fun x hx =>
    ⟨_, div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 3), fun y hy h => hx (step y x h hy)⟩)
  let _ := c.connected
  have he : S = Set.univ := IsClopen.eq_univ ⟨hc, ho⟩ hmeet
  intro x
  change x ∈ S
  rw [he]
  trivial

/-- [STA26, §3.1, Lemmas 2.2 and 3.4 and Proposition 3.5], prior to
choosing the invariant Tits component. -/
structure WalkSupport (o : X) (μ : FinSuppProb G) extends BoundaryLaws (H := G) o where
  support_eq : S = RankTwo.HittingSupport o μ

variable {μ : FinSuppProb G}

/-- The half-angle argument of Lemma 2.1 before an action on C is
available. Cone compactness upgrades the dense realization to all pairs. -/
theorem WalkSupport.contained (W : WalkSupport (X := X) o μ)
    (hno : ¬ ContainsFreeSubgroup2 G) (c : Component o C)
    (hmeet : ∃ p : C, c.embed p ∈ W.S) : W.S ⊆ Set.range c.embed := by
  obtain ⟨p, hp⟩ := hmeet
  let r := Real.pi / 2
  have hr : r ∈ Set.Icc (Real.pi - W.thetaM) W.thetaM := ⟨by dsimp [r]; linarith [W.thetaM_ge], W.thetaM_ge⟩
  let F : Set ((GeodesicRay o × GeodesicRay o) × GeodesicRay o) :=
    ((W.S ×ˢ W.S) ×ˢ W.M) ∩ {z | titsAngle z.1.1 z.2 ≤ r} ∩
      {z | titsAngle z.2 z.1.2 ≤ Real.pi - r}
  have hf : IsCompact F :=
    (((W.S_compact.prod W.S_compact).prod W.M_compact).inter_right
      ((isClosed_titsAngle_le r).preimage ((continuous_fst.comp continuous_fst).prodMk
        continuous_snd))).inter_right
      ((isClosed_titsAngle_le (Real.pi-r)).preimage
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  have hsub : W.S ×ˢ W.S ⊆ Prod.fst '' F := by
    apply ((W.dense_realized_angles hno).1 r hr).trans
    apply (hf.image continuous_fst).isClosed.closure_subset_iff.mpr
    rintro ⟨x,y⟩ ⟨hx, hy, z, hz, hxz, hzy⟩
    exact ⟨((x,y),z), ⟨⟨⟨⟨hx, hy⟩, hz⟩, hxz⟩, hzy⟩, rfl⟩
  intro ξ hξ
  obtain ⟨⟨⟨_, _⟩, q⟩, ⟨⟨_, h₁⟩, h₂⟩, eq⟩ := hsub
    (show (c.embed p, ξ) ∈ W.S ×ˢ W.S from ⟨hp, hξ⟩)
  cases eq
  change titsAngle (c.embed p) q ≤ Real.pi / 2 at h₁
  change titsAngle q ξ ≤ Real.pi - Real.pi / 2 at h₂
  obtain ⟨y, rfl⟩ := c.closed p q (by linarith [Real.pi_pos])
  exact c.closed y ξ (by linarith [Real.pi_pos])

end Dynamics


/-- Build the actual action on the component meeting the support. The group
laws follow from uniqueness of the ray from o in each asymptotic class. -/
theorem component_action {X G C : Type*} [MetricSpace X] [ProperSpace X]
    [Group G] [MulAction G X] [MetricSpace C] {o : X}
    (W : BoundaryLaws (H := G) o) (hX : IsCAT0 X)
    (hi : ∀ g : G, Isometry (fun x : X => g • x))
    (c : Component o C) (hS : W.S ⊆ Set.range c.embed) :
    ∃ (_act : MulAction G C) (B : MetricGraphBoundaryInput (C := C) (H := G) o),
      B.embed = c.embed ∧ B.S = W.S := by
  obtain ⟨x₀, hx₀⟩ := W.S_nonempty
  obtain ⟨p, rfl⟩ := hS hx₀
  have hp := hx₀
  have move (g : G) (x : C) : ∃ y : C, Moves g (c.embed x) (c.embed y) := by
    obtain ⟨η, hη, hm⟩ := W.S_inv g _ hp
    obtain ⟨y, rfl⟩ := hS hη
    exact move_component hX (hi g) c ⟨p, y, hm⟩ x
  choose σ hσ using move
  let act : MulAction G C :=
    { smul := σ
      one_smul := fun x => c.inj ((hσ 1 x).unique hX ⟨0, fun t => by simp⟩)
      mul_smul := fun g k x => c.inj
        ((hσ (g*k) x).unique hX (Moves.mul hi (hσ g (σ k x)) (hσ k x))) }
  exact ⟨act, {
    embed := c.embed
    embed_inj := c.inj
    embed_cont := c.cont
    embed_equivar := hσ
    component_closed := c.closed
    tits_eq_angle_of_lt_pi := c.short
    angle_le_tits := c.angle_le
    toBoundaryLaws := W
    meets_C := ⟨_, hp, p, rfl⟩ }, rfl, rfl⟩

/-- The diameter pair from Lemma 2.1 is also antipodal for the angle. -/
theorem antipodal_of_boundary_input {X G C : Type*} [MetricSpace X] [ProperSpace X]
    [Group G] [MulAction G X] [MetricSpace C] [MulAction G C] {o : X}
    (B : MetricGraphBoundaryInput (C := C) (H := G) o) (hno : ¬ ContainsFreeSubgroup2 G) :
    ∃ p q : C, titsAngle (B.embed p) (B.embed q) = Real.pi := by
  obtain ⟨p, q, _, _, hd⟩ := (lemma_2_1 B hno).2
  refine ⟨p, q, le_antisymm ((B.angle_le_tits p q).trans_eq hd) ?_⟩
  by_contra! h
  linarith [B.tits_eq_angle_of_lt_pi p q h]


/-! ## From parallel flats to a product action -/

/-- Geometric part of the parallel-set theorem (BH99, II.2.14, iterated
for flats, with the common-boundary characterization of parallel flats).
The last clause only puts each flat in a slice. No subgroup, action on
either factor, or boundedness assertion occurs in this input. -/
structure ParallelProduct {X : Type*} [MetricSpace X] (o : X) {d : ℕ} (f : E d → X) where
  Y : Type
  metric : MetricSpace Y
  proper : ProperSpace Y
  cat : IsCAT0 Y
  y₀ : Y
  e : E d → Y → X
  origin : ∀ u, e u y₀ = f u
  sq : ∀ u v y z, dist (e u y) (e v z) ^ 2 = dist u v ^ 2 + dist y z ^ 2
  slices : ∀ g : E d → X, IsFlat d g → flatBoundary o g = flatBoundary o f →
    ∃ y : Y, ∀ u, ∃ v, g u = e v y

namespace ParallelProduct

variable {X G C : Type*} [MetricSpace X] [Group G] [MulAction G X]
    [MetricSpace C] {o : X} {d : ℕ} {f : E d → X}

theorem bounded [ProperSpace X] (P : ParallelProduct o f) (hX : IsCAT0 X)
    (c : Component o C) (hc : Set.range c.embed = flatBoundary o f) :
    let _ := P.metric
    Bornology.IsBounded (Set.univ : Set P.Y) := by
  let _ := P.metric
  let _ := P.proper
  by_contra hu
  apply no_transverse_ray hX c P.y₀ P.e P.sq _ (ray_of_unbounded P.cat P.y₀ hu)
  simp only [P.origin, hc]

theorem slice_flat (P : ParallelProduct o f) (y : P.Y) :
    IsFlat d (fun u => P.e u y) := by
  let _ := P.metric
  refine Isometry.of_dist_eq fun u v => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  simpa using P.sq u v y y

theorem injective (P : ParallelProduct o f) {u v : E d} {y z : P.Y}
    (h : P.e u y = P.e v z) : u = v ∧ y = z := by
  let _ := P.metric
  have ht := P.sq u v y z
  rw [h, dist_self] at ht
  constructor <;> apply dist_eq_zero.mp <;> nlinarith [sq_nonneg (dist u v), sq_nonneg (dist y z)]

theorem slice_boundary (P : ParallelProduct o f) (y : P.Y) :
    flatBoundary o (fun u => P.e u y) = flatBoundary o f := by
  let _ := P.metric
  have hi (u : E d) : dist (P.e u y) (f u) = dist y P.y₀ := by
    rw [← P.origin]
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simpa using P.sq u u y P.y₀
  ext ξ
  constructor
  · rintro ⟨u, B, hb⟩
    refine ⟨u, B + dist y P.y₀, fun t =>
      (dist_triangle _ (P.e (u t) y) _).trans (add_le_add (hb t) (hi _).le)⟩
  · rintro ⟨u, B, hb⟩
    refine ⟨u, B + dist y P.y₀, fun t =>
      (dist_triangle _ (f (u t)) _).trans (add_le_add (hb t) ?_)⟩
    rw [dist_comm]; exact (hi _).le

theorem translate_boundary {g : G} (hi : Isometry (fun x : X => g • x))
    {ξ η : GeodesicRay o} (hm : Moves g ξ η) (l : E d → X) :
    η ∈ flatBoundary o (fun u => g • l u) ↔ ξ ∈ flatBoundary o l := by
  obtain ⟨B, hb⟩ := hm
  constructor
  · rintro ⟨u, D, hd⟩
    refine ⟨u, B+D, fun t => ?_⟩
    rw [← hi.dist_eq (ξ t) (l (u t))]
    exact (dist_triangle _ (η t) _).trans
      (add_le_add ((dist_comm _ _).trans_le (hb t)) (hd t))
  · rintro ⟨u, D, hd⟩
    refine ⟨u, B+D, fun t => ?_⟩
    exact (dist_triangle _ (g • ξ t) _).trans
      (add_le_add (hb t) ((hi.dist_eq _ _).trans_le (hd t)))

variable [ProperSpace X] [MulAction G C]

/-- Component invariance forces preservation of the parallel family. -/
theorem permutes_slices (P : ParallelProduct o f) (hX : IsCAT0 X)
    (hi : ∀ g : G, Isometry (fun x : X => g • x)) (c : Component o C)
    (hm : ∀ (g : G) x, Moves g (c.embed x) (c.embed (g • x)))
    (hc : Set.range c.embed = flatBoundary o f) (g : G) (y : P.Y) :
    ∃ z : P.Y, ∀ u, ∃ v, g • P.e u y = P.e v z := by
  let l : E d → X := fun u => P.e u y
  apply P.slices (fun u => g • l u) ((hi g).comp (P.slice_flat y))
  have hl : flatBoundary o l = Set.range c.embed := (P.slice_boundary y).trans hc.symm
  rw [← hc]
  ext η
  constructor
  · intro hη
    obtain ⟨ξ, hh⟩ := exists_move hX (hi g⁻¹) η
    have hg : Moves g ξ η := by
      obtain ⟨D, hd⟩ := hh
      refine ⟨D, fun t => ?_⟩
      have h := ((hi g).dist_eq _ _).trans_le (hd t)
      simpa only [smul_inv_smul, dist_comm (g • ξ t)] using h
    obtain ⟨p, rfl⟩ := hl ▸ (translate_boundary (hi g) hg l).mp hη
    exact ⟨g • p, (hm g p).unique hX hg⟩
  · rintro ⟨p, rfl⟩
    have h := hm g (g⁻¹ • p)
    rw [smul_inv_smul] at h
    apply (translate_boundary (hi g) h l).mpr
    rw [hl]
    exact Set.mem_range_self _

/-- Distance to the next fiber cannot increase under translation. Applying
the inverse gives equality, and the Euclidean coordinate is then forced
to be independent of the transverse coordinate. -/
theorem product_action (P : ParallelProduct o f) (hX : IsCAT0 X)
    (hi : ∀ g : G, Isometry (fun x : X => g • x)) (c : Component o C)
    (hm : ∀ (g : G) x, Moves g (c.embed x) (c.embed (g • x)))
    (hc : Set.range c.embed = flatBoundary o f) :
    let _ := P.metric
    ∃ (F : MulAction G (E d)) (T : MulAction G P.Y),
      (∀ g, Isometry (fun u => F.smul g u)) ∧ (∀ g, Isometry (fun y => T.smul g y)) ∧
      ∀ g u y, g • P.e u y = P.e (F.smul g u) (T.smul g y) := by
  let _ := P.metric
  choose τ hτ using P.permutes_slices hX hi c hm hc
  choose φ hφ using hτ
  have one (y : P.Y) (u : E d) : φ 1 y u = u ∧ τ 1 y = y := by
    apply P.injective
    rw [← hφ, one_smul]
  have mul (g k : G) (y : P.Y) (u : E d) :
      φ (g*k) y u = φ g (τ k y) (φ k y u) ∧ τ (g*k) y = τ g (τ k y) := by
    apply P.injective
    rw [← hφ, mul_smul, hφ, hφ]
  let T : MulAction G P.Y := {
    smul := τ
    one_smul := fun y => (one y 0).2
    mul_smul := fun g k y => (mul g k y 0).2 }
  have he (g : G) (y z : P.Y) (u : E d) :
      dist (φ g y u) (φ g z u) ^ 2 + dist (τ g y) (τ g z) ^ 2 = dist y z ^ 2 := by
    rw [← P.sq, ← hφ, ← hφ, (hi g).dist_eq, P.sq, dist_self, zero_pow (by norm_num), zero_add]
  have hle (g : G) (y z : P.Y) : dist (τ g y) (τ g z) ≤ dist y z := by
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    linarith [he g y z 0, sq_nonneg (dist (φ g y 0) (φ g z 0))]
  have hT (g : G) : Isometry (τ g) := by
    refine Isometry.of_dist_eq fun y z => le_antisymm (hle g y z) ?_
    have h := hle g⁻¹ (τ g y) (τ g z)
    rwa [← (mul g⁻¹ g y 0).2, ← (mul g⁻¹ g z 0).2, inv_mul_cancel,
      (one y 0).2, (one z 0).2] at h
  have hconst (g : G) (y : P.Y) (u : E d) : φ g y u = φ g P.y₀ u := by
    have h := he g y P.y₀ u
    rw [(hT g).dist_eq] at h
    apply dist_eq_zero.mp
    exact sq_eq_zero_iff.mp (by linarith)
  let F : MulAction G (E d) := {
    smul := fun g => φ g P.y₀
    one_smul := fun u => (one P.y₀ u).1
    mul_smul := fun g k u => (mul g k P.y₀ u).1.trans (hconst _ _ _) }
  refine ⟨F, T, ?_, hT, ?_⟩
  · intro g
    refine Isometry.of_dist_eq fun u v => ?_
    have h := (hi g).dist_eq (P.e u P.y₀) (P.e v P.y₀)
    rw [hφ, hφ, (P.slice_flat (τ g P.y₀)).dist_eq, (P.slice_flat P.y₀).dist_eq] at h
    exact h
  · intro g u y
    rw [hφ, hconst]
    rfl

end ParallelProduct


/-! ## Rank rigidity and the de Rham decomposition -/

/-- Higher rank in the formulation of §2.3. -/
def HigherRank (X : Type*) [MetricSpace X] : Prop :=
  ∀ σ : ℝ → X, IsGeodesicLine σ →
    ∃ f : E 2 → X, IsFlat 2 f ∧ Set.range σ ⊆ Set.range f

/-- Existence of geodesic symmetries about every point. -/
def Symmetric (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : X, ∃ s : X ≃ᵢ X, ∀ σ : ℝ → X, IsGeodesicLine σ → σ 0 = x →
    ∀ t : ℝ, s (σ t) = σ (-t)

/-- Nontrivial metric reducibility (the two factors can be taken small). -/
def Splits (X : Type*) [MetricSpace X] : Prop :=
  ∃ (Y Z : Type) (_ : MetricSpace Y) (_ : MetricSpace Z) (_ : Nontrivial Y)
    (_ : Nontrivial Z) (e : Y → Z → X),
    (∀ x, ∃ y z, e y z = x) ∧
      ∀ y y' z z', dist (e y z) (e y' z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2

theorem euclidean_splits {X : Type*} [MetricSpace X] (e : E 4 ≃ᵢ X) : Splits X := by
  let j (a : ℝ) (u : E 3) : E 4 := WithLp.toLp 2 (Fin.cons a (fun i => u i))
  refine ⟨ℝ, E 3, inferInstance, inferInstance, inferInstance, inferInstance,
    fun a u => e (j a u), ?_, ?_⟩
  · intro x
    obtain ⟨v, rfl⟩ := e.surjective x
    refine ⟨v 0, WithLp.toLp 2 (fun i : Fin 3 => v i.succ), congrArg e ?_⟩
    ext i
    cases i using Fin.cases <;> simp [j]
  · intro a b u v
    rw [e.dist_eq, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ]
    simp [j]

/-- The rank-rigidity and symmetric-space inputs are kept separate. -/
def BallmannBurnsSpatzier (X : Type*) [MetricSpace X] : Prop :=
  HigherRank X → Splits X ∨ Symmetric X

/-- Cartan's classification, restricted to the irreducible symmetric
higher-rank case for this universal cover. -/
def CartanDimensionBound (X : Type*) [MetricSpace X] : Prop :=
  Symmetric X → HigherRank X → ¬ Splits X →
    ∀ n, X ≃ₜ E n → 5 ≤ n

/-- The equivariant de Rham decomposition of a reducible Hadamard
four-manifold. A finite-index normal subgroup preserves
the factors individually. The charts use Cartan--Hadamard.
There is no flat-rank datum or cocompactness hypothesis on factors. -/
structure DeRham (Γ X : Type*) [Group Γ] [MetricSpace X] [MulAction Γ X] where
  m : ℕ
  k : ℕ
  reducible : 2 ≤ m + k
  dim : Fin k → ℕ
  pos : ∀ i, 0 < dim i
  dimension : m + ∑ i, dim i = 4
  F : Fin k → Type
  metric : ∀ i, MetricSpace (F i)
  proper : ∀ i, ProperSpace (F i)
  cat : ∀ i, IsCAT0 (F i)
  chart : ∀ i, F i ≃ₜ E (dim i)
  nonEuclidean : ∀ i, ¬ Nonempty (E (dim i) ≃ᵢ F i)
  irreducible : ∀ i, ¬ Splits (F i)
  Γ₀ : Subgroup Γ
  normal : Γ₀.Normal
  finiteIndex : Γ₀.FiniteIndex
  actE : MulAction Γ₀ (E m)
  act : ∀ i, MulAction Γ₀ (F i)
  e : E m → (∀ i, F i) → X
  onto : ∀ p, ∃ u x, e u x = p
  sq : ∀ u v x y, dist (e u x) (e v y) ^ 2 =
    dist u v ^ 2 + ∑ i, dist (x i) (y i) ^ 2
  equiv : ∀ (g : Γ₀) u x, g.1 • e u x = e (actE.smul g u) (fun i => (act i).smul g (x i))

namespace DeRham

variable {Γ X : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]

/-- A positive-dimensional summand of a nontrivial decomposition of 4
has dimension at most three. -/
theorem dim_le (D : DeRham Γ X) (i : Fin D.k) : D.dim i ≤ 3 := by
  have hd := D.dimension
  have hk := D.reducible
  have hi := Finset.single_le_sum (f := D.dim) (fun j _ => (D.pos j).le)
    (Finset.mem_univ i)
  by_cases h : D.k ≤ 1
  · omega
  have : Nontrivial (Fin D.k) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨j, hj⟩ := exists_ne i
  have h₂ := Finset.sum_le_sum_of_subset (f := D.dim)
    (show ({j,i} : Finset (Fin D.k)) ⊆ Finset.univ from Finset.subset_univ _)
  rw [Finset.sum_pair hj] at h₂
  have := D.pos j
  omega

theorem flat_rank (D : DeRham Γ X) (hdom : InvarianceOfDomain) (i : Fin D.k) :
    @HasFlatRankLE (D.F i) (D.metric i) 2 :=
  @rank_lt_dimension (D.F i) (D.metric i) (D.dim i) hdom
    ((D.dim_le i).trans (by decide)) (D.chart i) (D.nonEuclidean i) 2 (D.dim_le i)

theorem unbounded (D : DeRham Γ X) (i : Fin D.k) :
    let _ := D.metric i
    ¬ Bornology.IsBounded (Set.univ : Set (D.F i)) := by
  let _ := D.metric i
  let _ := D.proper i
  let _ : NeZero (D.dim i) := ⟨(D.pos i).ne'⟩
  change ¬ Bornology.IsBounded (Set.univ : Set (D.F i))
  intro h
  have hc := (Metric.isCompact_of_isClosed_isBounded isClosed_univ h).image (D.chart i).continuous
  rw [Set.image_univ, (D.chart i).surjective.range_eq] at hc
  exact noncompact_univ _ hc

/-- The isometry property in each coordinate follows by restricting to
slices of the ambient product. -/
theorem coordinate_isometries (D : DeRham Γ X) (hact : IsGeometricAction Γ X) :
    let _ := D.metric
    (∀ g, Isometry (fun u => D.actE.smul g u)) ∧
      ∀ i g, Isometry (fun x => (D.act i).smul g x) := by
  let _ := D.metric
  let z : ∀ i, D.F i := fun i => (D.chart i).symm 0
  have h (g : D.Γ₀) (u v : E D.m) (x y : ∀ i, D.F i) :=
    (hact.2.1 g.1).dist_eq (D.e u x) (D.e v y)
  constructor
  · intro g
    refine Isometry.of_dist_eq fun u v => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    have ht := congrArg (fun r : ℝ => r ^ 2) (h g u v z z)
    simp only [D.equiv, D.sq, dist_self, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, add_zero] at ht
    exact ht
  · intro i g
    refine Isometry.of_dist_eq fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    have ht := congrArg (fun r : ℝ => r ^ 2) (h g 0 0 (Function.update z i x) (Function.update z i y))
    simp only [D.equiv, D.sq, dist_self, zero_pow (by decide : 2 ≠ 0), zero_add] at ht
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at ht
    · simpa using ht
    all_goals simp
    all_goals intro j hj; simp [Function.update_of_ne hj]

/-- Construct the product data. Here 1 is a common upper bound
for the Tits dimensions, so both rank fields are derived, not inputs. -/
noncomputable def splitting [ProperSpace X] [Nonempty X] (D : DeRham Γ X) (hact : IsGeometricAction Γ X)
    (hdom : InvarianceOfDomain) : ProductSplittingData Γ X where
  m := D.m
  k := D.k
  X_i := D.F
  instMetric := D.metric
  instProper := D.proper
  o_i := fun i =>
    let _ := D.metric i
    (D.chart i).symm 0
  cat0_i := D.cat
  unbounded_i := D.unbounded
  d_i := fun _ => 1
  d_i_spec := D.flat_rank hdom
  factor_type := fun i => Or.inl ⟨D.flat_rank hdom i, le_rfl⟩
  Γ₀ := D.Γ₀
  Γ₀_normal := D.normal
  Γ₀_finIdx := D.finiteIndex
  act_E := D.actE
  act_E_isom := (D.coordinate_isometries hact).1
  act_i := D.act
  act_i_isom := (D.coordinate_isometries hact).2
  embed := D.e
  embed_closedConvex := by
    have hs : Function.Surjective (fun p : E D.m × (∀ i, D.F i) => D.e p.1 p.2) := by
      intro p
      obtain ⟨v, x, he⟩ := D.onto p
      exact ⟨(v,x), he⟩
    rw [hs.range_eq]
    exact ⟨isClosed_univ, fun _ _ _ _ _ _ _ _ => Set.mem_univ _⟩
  embed_dist_sq := D.sq
  embed_equivar := D.equiv

end DeRham



/-! ## The inputs and the reduction -/

/-- Existence of the Tits component through a ray, with its intrinsic
metric (BH99, II.9). No walk or invariance requirement. -/
def TitsComponents {X : Type*} [MetricSpace X] (o : X) : Prop :=
  ∀ ξ : GeodesicRay o, ∃ (C : Type) (_ : MetricSpace C) (c : Component o C),
    ξ ∈ Set.range c.embed ∧ TitsMetric C

/-- HS98, Sch89, Xie04: the five alternatives for an arbitrary component,
using only the common feature of the two flat alternatives. The classification
is independent of the walk, subgroup, and absence of free subgroups. -/
def HummelSchroederXie (Γ : Type*) [Group Γ] {X : Type*} [MetricSpace X]
    [MulAction Γ X] (o : X) : Prop :=
  ¬ HigherRank X → ∃ A : Walls Γ X, ∀ (C : Type) [MetricSpace C] (c : Component o C),
    Subsingleton C ∨
    (∃ (L : ℝ) (ι : C → ℝ), L < Real.pi ∧ (∀ x, ι x ∈ Set.Icc (0 : ℝ) L) ∧ Isometry ι) ∨
    (∃ (d : ℕ) (f : E d → X), (d = 2 ∨ d = 3) ∧ IsFlat d f ∧
      Set.range c.embed = flatBoundary o f) ∨
    Nonempty (WallCharts A c)

/-- Standard parallel set theorem in just the two needed dimensions. -/
def ParallelSets {X : Type*} [MetricSpace X] (o : X) : Prop :=
  ∀ d : ℕ, d = 2 ∨ d = 3 → ∀ f : E d → X, IsFlat d f → Nonempty (ParallelProduct o f)

/-- Inputs for the universal cover. `product` is parametrized by the actual
de Rham data, so improvements to the product theorem do not require adding
product hypotheses to the rank-one argument. -/
structure ManifoldInputs.{u} (Γ : Type u) (X : Type*) [Group Γ] [MetricSpace X]
    [ProperSpace X] [Nonempty X] [MulAction Γ X] (hact : IsGeometricAction Γ X) where
  o : X
  /-- Cartan--Hadamard. -/
  chart : X ≃ₜ E 4
  brouwer : InvarianceOfDomain
  rigidity : BallmannBurnsSpatzier X
  cartan : CartanDimensionBound X
  deRham : Splits X → Nonempty (DeRham Γ X)
  product : ∀ D : DeRham Γ X, Nonempty (ProductTheoremInputs Γ X hact (D.splitting hact brouwer))
  components : TitsComponents o
  classification : HummelSchroederXie Γ o
  parallel : ParallelSets o
  /-- Kesten's spectral estimate, without geometric conclusions. -/
  kesten : KestenSpectralEstimate Γ
  /-- STA26 §3.1, before choosing a Tits component. -/
  support : ∀ H : Subgroup Γ, Countable H → ∀ μ : FinSuppProb H,
    μ.IsSymmetric → μ.IsGenerating → HasPositiveDrift H X μ o → Nonempty (RawLaws H o (RankTwo.HittingSupport o μ))
  hAB : AdamsBallmannCaprace Γ X hact
  hBH : BridsonHaefligerGeometricBounds Γ X
  hBieb : BieberbachEuclideanAmenable.{u}
  hFT_cyc : FlatTorusTheoremExists Γ X
  hSTA2 : STA26FlatRankTwo.{u}

/-- Derive the geometric alternatives for the subgroup proof. We test reducibility
first, so the classification is only invoked in the irreducible case. -/
noncomputable def ManifoldInputs.toData {Γ X : Type*} [Group Γ] [MetricSpace X]
    [ProperSpace X] [Nonempty X] [MulAction Γ X] {hact : IsGeometricAction Γ X}
    (M : ManifoldInputs Γ X hact) : RealAnalytic4ManifoldData Γ X hact where
  o := M.o
  hAB := M.hAB
  hBH := M.hBH
  hBieb := M.hBieb
  hFT_cyc := M.hFT_cyc
  hSTA2 := M.hSTA2
  rank_dichotomy := by
    by_cases split : Splits X
    · obtain ⟨D⟩ := M.deRham split
      exact Or.inl ⟨D.splitting hact M.brouwer, D.flat_rank M.brouwer, M.product D⟩
    have rankOne : ¬ HigherRank X := by
      intro high
      have symm := (M.rigidity high).resolve_left split
      exact (by decide : ¬ 5 ≤ 4) (M.cartan symm high split 4 M.chart)
    have nonEucl : ¬ Nonempty (E 4 ≃ᵢ X) := fun ⟨e⟩ => split (euclidean_splits e)
    have hfr : HasFlatRankLE X 3 := rank_lt_dimension M.brouwer le_rfl M.chart nonEucl le_rfl
    obtain ⟨A, classify⟩ := M.classification rankOne
    refine Or.inr ⟨hfr, ?_⟩
    intro H fg nonam noF
    obtain ⟨μ, symm, gen⟩ := exists_symm_gen_prob fg
    have drift := kesten_pos_drift_of_spectral_estimate hact M.kesten H M.o μ fg nonam symm gen
    obtain ⟨raw⟩ := M.support H (countable_of_group_fg fg) μ symm gen drift
    let W : WalkSupport M.o μ := ⟨raw.toBoundaryLaws, rfl⟩
    obtain ⟨ξ, hξ⟩ := W.M_nonempty
    obtain ⟨C, inst, c, ⟨p, rfl⟩, metric⟩ := M.components ξ
    have iso (h : H) : Isometry (fun x : X => h • x) := hact.2.1 h.1
    obtain ⟨act, B, hB, _⟩ :=
      component_action W.toBoundaryLaws hact.1 iso c (W.contained noF c ⟨p, W.M_sub_S hξ⟩)
    refine ⟨C, inst, act, B.embed, B.angle_le_tits, antipodal_of_boundary_input B noF, ?_⟩
    rcases classify C c with h | h | ⟨d, f, hd, hf, hc⟩ | charts
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨P⟩ := M.parallel d hd f hf
      have hm (g : H) (x : C) : Moves g (c.embed x) (c.embed (g • x)) := by
        rw [← hB]
        exact B.embed_equivar g x
      obtain ⟨F, T, hF, hT, he⟩ := P.product_action hact.1 iso c hm hc
      exact Or.inr (Or.inr (Or.inl
        ⟨d, P.Y, P.metric, P.proper, ⟨P.y₀⟩, hd, P.cat, P.bounded hact.1 c hc,
          P.e, F, T, P.sq, hF, hT, he⟩))
    · obtain ⟨P⟩ := charts
      exact Or.inr (Or.inr (Or.inr
        ⟨wall_graph hact metric P, μ, symm, gen, drift, ⟨B⟩⟩))

end StrongTitsCAT0.ManifoldReduction

namespace StrongTitsCAT0

/-- Section 2.3, Theorem 1.1, with the geometric and walk inputs separated. -/
theorem theorem_1_1_reduction {Γ X : Type*} [Group Γ] [MetricSpace X]
    [ProperSpace X] [Nonempty X] [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (M : ManifoldReduction.ManifoldInputs Γ X hact) : SatisfiesSTA Γ :=
  theorem_1_1_proof hact M.toData

end StrongTitsCAT0
