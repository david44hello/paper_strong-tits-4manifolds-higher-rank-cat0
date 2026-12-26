-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Proofs.Kesten
public import StrongTitsCAT0.Proofs.CAT0Basics

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Cocompactness and flat rank in the product factors

Restrict a compact cover to the invariant closed product, then project it to
each factor. To detect an extra flat direction in an unbounded convex slice,
recenter longer and longer segments and take one simultaneous ultralimit.

For the short-angle bound, first take a limit of a line and a transverse
point at any prescribed height. CAT(0) comparison fills the resulting
Euclidean slab. A second limit gives two extra flat directions. This uses
the rank bound in the ambient space and no dimension theorem at infinity.
-/

@[expose] public section

namespace StrongTitsCAT0

open Filter Topology

namespace ProductSplittingData

variable {Γ X : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]

/-- Enlarge the ambient compact set by finitely many right coset representatives. -/
private theorem compact_cover (hact : IsGeometricAction Γ X) (H : Subgroup Γ)
    [H.FiniteIndex] : ∃ K : Set X, IsCompact K ∧ ∀ x, ∃ g : H, ∃ y ∈ K, g.1 • y = x := by
  obtain ⟨K, hK, hc⟩ := hact.2.2.2
  let f (q : Γ ⧸ H) := (fun x : X => q.out⁻¹ • x) '' K
  refine ⟨⋃ q, f q, isCompact_iUnion (fun q => hK.image (hact.2.1 q.out⁻¹).continuous), ?_⟩
  intro x
  obtain ⟨g, y, hy, rfl⟩ := hc x
  let q : Γ ⧸ H := QuotientGroup.mk g⁻¹
  have hq : q.out⁻¹ * g⁻¹ ∈ H := QuotientGroup.eq.mp (Quotient.out_eq' q)
  have hm : g * q.out ∈ H := by simpa using H.inv_mem hq
  refine ⟨⟨g * q.out, hm⟩, q.out⁻¹ • y, Set.mem_iUnion.mpr ⟨q, y, hy, rfl⟩, ?_⟩
  change (g * q.out) • (q.out⁻¹ • y) = g • y
  rw [mul_smul, smul_inv_smul]

variable [ProperSpace X] [Nonempty X]

/-- Project the intersection of the compact cover with the closed product.
The inverse group element sends the embedded test point back into the product. -/
theorem factor_cocompact (S : ProductSplittingData Γ X) (hact : IsGeometricAction Γ X)
    (i : Fin S.k) : letI := S.instMetric i
      ∃ K : Set (S.X_i i), IsCompact K ∧
        ∀ x : S.X_i i, ∃ φ : S.X_i i ≃ᵢ S.X_i i, ∃ y ∈ K, φ y = x := by
  let _ := S.instMetric
  let _ := S.Γ₀_finIdx
  let _ := S.act_i i
  obtain ⟨K, hK, hc⟩ := compact_cover hact S.Γ₀
  let T := K ∩ Set.range (fun p : EuclideanSpace ℝ (Fin S.m) × (∀ j, S.X_i j) =>
    S.embed p.1 p.2)
  have hT : IsCompact T := hK.inter_right S.embed_closedConvex.1
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp hT
  have coords (p : T) : ∃ u w, S.embed u w = p.1 := by
    obtain ⟨⟨u, w⟩, he⟩ := p.2.2
    exact ⟨u, w, he⟩
  choose u w hw using coords
  let π (p : T) := w p i
  have hcoord (v v' : EuclideanSpace ℝ (Fin S.m)) (x y : ∀ j, S.X_i j) :
      dist (x i) (y i) ≤ dist (S.embed v x) (S.embed v' y) := by
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    rw [S.embed_dist_sq]
    exact (Finset.single_le_sum (f := fun j => dist (x j) (y j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  have hcont : Continuous π := by
    apply (LipschitzWith.of_dist_le_mul (K := 1) _).continuous
    intro p q
    have h := hcoord (u p) (u q) (w p) (w q)
    rw [hw, hw] at h
    rw [NNReal.coe_one, one_mul]
    exact h
  refine ⟨Set.range π, isCompact_range hcont, fun x => ?_⟩
  let z := Function.update S.o_i i x
  obtain ⟨g, y, hy, he⟩ := hc (S.embed 0 z)
  have hback : (g⁻¹).val • S.embed 0 z = y := by
    rw [← he]
    exact inv_smul_smul g.val y
  rw [S.embed_equivar] at hback
  let p : T := ⟨y, hy, ⟨(_, _), hback⟩⟩
  let φ : S.X_i i ≃ᵢ S.X_i i := ⟨MulAction.toPerm g, S.act_i_isom i g⟩
  refine ⟨φ, π p, ⟨p, rfl⟩, ?_⟩
  have he' : S.embed (S.act_E.smul g (u p)) (fun j => (S.act_i j).smul g (w p j)) =
      S.embed 0 z := by rw [← S.embed_equivar, hw]; exact he
  have h := hcoord (S.act_E.smul g (u p)) 0 (fun j => (S.act_i j).smul g (w p j)) z
  rw [he', dist_self] at h
  exact (dist_le_zero.mp h).trans (Function.update_self i x S.o_i)

end ProductSplittingData

namespace FactorBounds

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y]

/-- Simultaneous pointwise limit, after moving a single marked point into a
compact set. The varying maps need no uniform control away from fixed pairs. -/
private theorem realize {A : Type*} (a : A) (hc : RankTwo.CocompactIsometries Y)
    (f : ℕ → A → Y) (D : A → A → ℝ)
    (h : ∀ v w, Tendsto (fun n => dist (f n v) (f n w) ^ 2) atTop (𝓝 (D v w))) :
    ∃ F : A → Y, ∀ v w, dist (F v) (F w) ^ 2 = D v w := by
  obtain ⟨K, hK, hmove⟩ := hc
  let o := f 0 a
  obtain ⟨B, _, hb⟩ := hK.isBounded.subset_closedBall_lt 0 o
  choose φ x hx hφ using fun n => hmove (f n a)
  let g (n : ℕ) (v : A) := (φ n).symm (f n v)
  have hg (n : ℕ) (v w : A) : dist (g n v) (g n w) = dist (f n v) (f n w) :=
    (φ n).symm.dist_eq _ _
  let ω : Ultrafilter ℕ := Ultrafilter.of atTop
  have hω : (ω : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have limits (v : A) : ∃ z : Y, Tendsto (fun n => g n v) (ω : Filter ℕ) (𝓝 z) := by
    have hev : ∀ᶠ n in (ω : Filter ℕ), g n v ∈ Metric.closedBall o (D v a + 2 + B) := by
      apply Eventually.filter_mono hω
      filter_upwards [(h v a).eventually (gt_mem_nhds (lt_add_one _))] with n hn
      have h0 : g n a = x n := by simp only [g, ← hφ n, IsometryEquiv.symm_apply_apply]
      rw [Metric.mem_closedBall]
      apply (dist_triangle _ (g n a) _).trans
      rw [hg, h0]
      refine add_le_add ?_ (hb (hx n))
      change dist (f n v) (f n a) ^ 2 < D v a + 1 at hn
      nlinarith [sq_nonneg (dist (f n v) (f n a) - 1 / 2)]
    obtain ⟨z, _, hz⟩ := (isCompact_closedBall o (D v a + 2 + B)).ultrafilter_le_nhds
      (ω.map (fun n => g n v)) (le_principal_iff.mpr (mem_map.mpr hev))
    exact ⟨z, hz⟩
  choose F hF using limits
  refine ⟨F, fun v w => tendsto_nhds_unique (((hF v).dist (hF w)).pow 2) ?_⟩
  simp only [hg]
  exact (h v w).mono_left hω

private abbrev E (r : ℕ) := EuclideanSpace ℝ (Fin r)

private def tail {r : ℕ} (v : E (r + 1)) : E r :=
  WithLp.toLp 2 (fun i : Fin r => v i.succ)

private theorem dist_split {r : ℕ} (v w : E (r + 1)) :
    dist v w ^ 2 = dist (tail v) (tail w) ^ 2 + (v 0 - w 0) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ, add_comm]
  simp [tail, Real.dist_eq]

omit [ProperSpace Y] in
/-- A centered segment of any prescribed radius in the convex slice.
Values outside its parameter interval are irrelevant. -/
private theorem long_segment (hY : IsCAT0 Y) {W : Set Y} (hW : IsClosedConvex W)
    (hu : ¬ Bornology.IsBounded W) (n : ℕ) :
    ∃ c : ℝ → W, ∀ s t : ℝ, |s| ≤ n → |t| ≤ n → dist (c s).1 (c t).1 = |s - t| := by
  have far : ∃ x ∈ W, ∃ y ∈ W, 2 * (n : ℝ) < dist x y := by
    by_contra! h
    exact hu (Metric.isBounded_iff.mpr ⟨_, h⟩)
  obtain ⟨x, hx, y, hy, hxy⟩ := far
  obtain ⟨γ, hγ⟩ := hY.1 x y
  have hpos : 0 < dist x y := lt_of_le_of_lt (by positivity) hxy
  let p (s : ℝ) := (s + n) / dist x y
  have hp (s : ℝ) (hs : |s| ≤ n) : p s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [(abs_le.mp hs).1]) hpos.le,
      (div_le_one hpos).mpr (by linarith [(abs_le.mp hs).2])⟩
  let c (s : ℝ) : W := if h : |s| ≤ n then
      ⟨γ (p s), hW.2 x hx y hy γ hγ _ (hp s h)⟩ else ⟨x, hx⟩
  refine ⟨c, fun s t hs ht => ?_⟩
  simp only [c, dite_eq_left hs, dite_eq_left ht, hγ.2.2 _ (hp s hs) _ (hp t ht)]
  rw [show p s - p t = (s - t) / dist x y by simp [p, ← sub_div],
    abs_div, abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne']

/-- Long segments perpendicular to the Euclidean directions give a flat
of one dimension more in a proper cocompact ambient space. -/
theorem flat_of_unbounded (hY : IsCAT0 Y) (hc : RankTwo.CocompactIsometries Y)
    {r : ℕ} {W : Set Y} (hW : IsClosedConvex W) (hu : ¬ Bornology.IsBounded W)
    (P : EuclideanSpace ℝ (Fin r) → W → Y)
    (hP : ∀ u v x y, dist (P u x) (P v y) ^ 2 = dist u v ^ 2 + dist x.1 y.1 ^ 2) :
    ∃ F : EuclideanSpace ℝ (Fin (r + 1)) → Y, IsFlat (r + 1) F := by
  choose c hc' using long_segment hY hW hu
  let f (n : ℕ) (v : E (r + 1)) := P (tail v) (c n (v 0))
  have h (v w : E (r + 1)) :
      Tendsto (fun n => dist (f n v) (f n w) ^ 2) atTop (𝓝 (dist v w ^ 2)) := by
    apply tendsto_const_nhds.congr'
    have top := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [top.eventually (eventually_ge_atTop |v 0|),
      top.eventually (eventually_ge_atTop |w 0|)] with n hv hw
    simp only [f, hP, hc' n _ _ hv hw, sq_abs, dist_split v w]
  obtain ⟨F, hF⟩ := realize 0 hc f _ h
  exact ⟨F, Isometry.of_dist_eq fun v w => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (hF v w)⟩

/-! ## Filling a Euclidean slab

Suppose a point has exactly the Euclidean distances to a whole flat,
as if at height H above its origin. Segments to this point fill a slab
of height H (open at the top). The key is equality in CAT(0) comparison
on a whole horizontal slice once equality holds at one point of it.
-/

section Slab

variable {Z : Type*} [MetricSpace Z] {k : ℕ}

private theorem midpoint_bound (hZ : IsCAT0 Z) {a b m : Z} {r : ℝ}
    (ha : dist a m ^ 2 = r ^ 2) (hb : dist b m ^ 2 = r ^ 2)
    (hab : dist a b ^ 2 = 4 * r ^ 2) (p : Z) :
    2 * dist p m ^ 2 + 2 * r ^ 2 ≤ dist p a ^ 2 + dist p b ^ 2 := by
  obtain ⟨w, hw⟩ := exists_midpoint_cn hZ a b
  have h := hw m
  rw [ha, hb, hab] at h
  have he : w = m := dist_eq_zero.mp (by nlinarith [sq_nonneg (dist w m)])
  have hp := hw p
  rw [he, hab, dist_comm m p, dist_comm a p, dist_comm b p] at hp
  linarith

/-- Reflect in the point of equality and use the CN midpoint inequality
and the Euclidean parallelogram law. -/
private theorem profile_eq (hZ : IsCAT0 Z) {L : E k → Z} (hL : Isometry L)
    (p : Z) (x b : E k) (C : ℝ)
    (hu : ∀ y, dist p (L y) ^ 2 ≤ dist x y ^ 2 + C)
    (he : dist p (L b) ^ 2 = dist x b ^ 2 + C) (y : E k) :
    dist p (L y) ^ 2 = dist x y ^ 2 + C := by
  let z := b + (b - y)
  have hz : dist z b = dist y b := by
    rw [dist_comm y b, dist_eq_norm, dist_eq_norm, show z - b = b - y by unfold z; abel]
  have hyz : dist y z ^ 2 = 4 * dist y b ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, show y - z = (2 : ℝ) • (y - b) by unfold z; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two]
    ring
  have hm := midpoint_bound hZ (a := L y) (b := L z) (m := L b) (r := dist y b)
    (by rw [hL.dist_eq]) (by rw [hL.dist_eq, hz]) (by rw [hL.dist_eq, hyz]) p
  have hpar : dist x y ^ 2 + dist x z ^ 2 = 2 * (dist x b ^ 2 + dist y b ^ 2) := by
    simp only [dist_eq_norm]
    rw [show x - y = x - b + (b - y) by abel, show x - z = x - b - (b - y) by
      unfold z; abel, parallelogram_law_with_norm ℝ, norm_sub_rev b y]
  exact le_antisymm (hu y) (by linarith only [hm, he, hpar, hu z])

private theorem quadrilateral (hZ : IsCAT0 Z) (a b c d : Z) :
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  obtain ⟨m, hm⟩ := exists_midpoint_cn hZ a c
  have h1 := hm b
  have h2 := hm d
  rw [dist_comm c b] at h1
  rw [dist_comm a d] at h2
  have h3 := dist_triangle b m d
  rw [dist_comm b m] at h3
  have h4 := pow_le_pow_left₀ dist_nonneg h3 2
  nlinarith only [h1, h2, h4, sq_nonneg (dist m b - dist m d)]

private theorem slab_algebra (u v : E k) (t s H : ℝ) :
    (t ^ 2 - t * s) * (‖u‖ ^ 2 + H ^ 2) +
    (s ^ 2 - t * s) * (‖v‖ ^ 2 + H ^ 2) + t * s * dist u v ^ 2 =
      dist (t • u) (s • v) ^ 2 + (t - s) ^ 2 * H ^ 2 := by
  simp only [dist_eq_norm, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The parameter t is the fraction of the way from the apex to the base.
At fraction t, reparametrize the horizontal coordinates by dividing by t. -/
private theorem slab (hZ : IsCAT0 Z) {L : E k → Z} (hL : Isometry L)
    (p : Z) (H : ℝ) (h : ∀ v, dist p (L v) ^ 2 = ‖v‖ ^ 2 + H ^ 2) :
    ∃ F : ℝ → E k → Z, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ∀ x y, dist (F t x) (F s y) ^ 2 = dist x y ^ 2 + (t - s) ^ 2 * H ^ 2 := by
  choose γ hγ using fun u => hZ.1 p (L u)
  let F (t : ℝ) (x : E k) := γ (t⁻¹ • x) t
  have upper {t s : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
      (x y : E k) : dist (F t x) (F s y) ^ 2 ≤ dist x y ^ 2 + (t - s) ^ 2 * H ^ 2 := by
    have hu := hZ.2 _ _ _ _ _ (hγ (t⁻¹ • x)) (hγ (s⁻¹ • y))
      t ⟨ht.1.le, ht.2⟩ s ⟨hs.1.le, hs.2⟩
    rw [h, h, hL.dist_eq, slab_algebra, smul_inv_smul₀ ht.1.ne', smul_inv_smul₀ hs.1.ne'] at hu
    exact hu
  -- Equality along a common radial segment gives equality on the whole
  -- horizontal slice whenever that slice is isometric to the base.
  have exact_row {t s : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
      (hi : Isometry (F s)) (x y : E k) :
      dist (F t x) (F s y) ^ 2 = dist x y ^ 2 + (t - s) ^ 2 * H ^ 2 := by
    let u := t⁻¹ • x
    refine profile_eq hZ hi _ _ (s • u) _ (upper ht hs x) ?_ y
    have ht' : t • u = x := smul_inv_smul₀ ht.1.ne' x
    have he := slab_algebra u u t s H
    rw [ht', dist_self] at he
    have hrad := (hγ u).2.2 t ⟨ht.1.le, ht.2⟩ s ⟨hs.1.le, hs.2⟩
    change dist (γ u t) (γ (s⁻¹ • s • u) s) ^ 2 = _
    rw [inv_smul_smul₀ hs.1.ne', hrad, mul_pow, sq_abs, h, ← he]
    ring
  have h1 : Isometry (F 1) := by
    have he : F 1 = L := by funext x; simp [F, (hγ x).2.1]
    rw [he]
    exact hL
  -- Use the base and one other slice as opposite sides of a quadrilateral.
  -- The diagonal lengths force the second side to be as long as the base.
  have rows {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : Isometry (F t) := by
    refine Isometry.of_dist_eq fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    have hu := upper ht ht x y
    have hq := quadrilateral hZ (F t x) (F t y) (F 1 y) (F 1 x)
    have hb := exact_row ht (show (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 from ⟨zero_lt_one, le_rfl⟩) h1
    rw [dist_comm (F 1 x), hb, hb, hb, hb, h1.dist_eq, dist_self, dist_self,
      dist_comm y x] at hq
    linarith only [hu, hq]
  exact ⟨F, fun _ ht _ hs => exact_row ht hs (rows hs)⟩

end Slab

/-- Slabs of unbounded height give a flat by centering at half height. -/
private theorem flat_of_heights {k : ℕ} (hY : IsCAT0 Y) (hc : RankTwo.CocompactIsometries Y)
    (heights : ∀ H : ℝ, 0 < H → ∃ (L : E k → Y) (p : Y), Isometry L ∧
      ∀ v, dist p (L v) ^ 2 = ‖v‖ ^ 2 + H ^ 2) :
    ∃ F : E (k + 1) → Y, IsFlat (k + 1) F := by
  let H (n : ℕ) := 2 * ((n : ℝ) + 1)
  have hH (n : ℕ) : 0 < H n := by unfold H; positivity
  choose L p hL hp using fun n => heights (H n) (hH n)
  choose G hG using fun n => slab hY (hL n) (p n) (H n) (hp n)
  let t (n : ℕ) (a : ℝ) := (a + (n : ℝ) + 1) / H n
  have ht (a : ℝ) : ∀ᶠ n in atTop, t n a ∈ Set.Ioc (0 : ℝ) 1 := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop |a|)] with n hn
    have h := abs_le.mp hn
    exact ⟨div_pos (by linarith [h.1]) (hH n), (div_le_one (hH n)).mpr
      (by unfold H; linarith [h.2])⟩
  let f (n : ℕ) (v : E (k + 1)) := G n (t n (v 0)) (tail v)
  have h (v w : E (k + 1)) :
      Tendsto (fun n => dist (f n v) (f n w) ^ 2) atTop (𝓝 (dist v w ^ 2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [ht (v 0), ht (w 0)] with n hv hw
    dsimp only [f]
    rw [hG n _ hv _ hw, ← mul_pow, dist_split v w, show
      (t n (v 0) - t n (w 0)) * H n = v 0 - w 0 by
        unfold t
        rw [← sub_div, div_mul_cancel₀ _ (hH n).ne']
        ring]
  obtain ⟨F, hF⟩ := realize 0 hc f _ h
  exact ⟨F, Isometry.of_dist_eq fun v w => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (hF v w)⟩

/-! ## A transverse direction from a short Tits angle

Write c(R) for the chord length at radius R divided by 2R. Center at ξ(R)
and take the point at distance T towards η(R). For fixed s, its squared
distance to ξ(R+s) tends to s² + T² + 2sTc, where c is the limit of c(R).
The strict angle bounds give 0 < c < 1, so the perpendicular height
T √(1-c²) can be prescribed arbitrarily.
-/

section Chords

variable {Z : Type*} [MetricSpace Z] {o : Z}

private def ray (ξ : GeodesicRay o) (a : ℝ) : Z := ξ a.toNNReal

private theorem ray_dist (ξ : GeodesicRay o) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (ray ξ a) (ray ξ b) = |a - b| := by
  rw [ray, ray, ξ.dist_eq, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb]

private theorem ray_segment (ξ : GeodesicRay o) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsGeodesicSegment (ray ξ a) (ray ξ b) (fun t => ray ξ (a + t * (b - a))) := by
  have hn (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ a + t * (b - a) := by
    nlinarith only [mul_nonneg ht.1 hb, mul_nonneg (sub_nonneg.mpr ht.2) ha]
  refine ⟨by simp, by simp, fun s hs t ht => ?_⟩
  rw [ray_dist ξ (hn s hs) (hn t ht), ray_dist ξ ha hb,
    show a + s * (b - a) - (a + t * (b - a)) = (s - t) * (b - a) by ring,
    abs_mul, abs_sub_comm a b]

private theorem initial_segment (ξ : GeodesicRay o) {a : ℝ} (ha : 0 ≤ a) :
    IsGeodesicSegment o (ray ξ a) (fun t => ray ξ (t * a)) := by
  simpa only [sub_zero, zero_add, show ray ξ 0 = o by simp [ray, ξ.map_zero']] using
    ray_segment ξ le_rfl ha

private theorem ray_base (ξ : GeodesicRay o) {a : ℝ} (ha : 0 ≤ a) :
    dist (ray ξ a) o = a := by
  have h := ray_dist ξ ha (le_refl 0)
  rwa [show ray ξ 0 = o by simp [ray, ξ.map_zero'], sub_zero, abs_of_nonneg ha] at h

private noncomputable def chord (ξ η : GeodesicRay o) (a : ℝ) :=
  dist (ray ξ a) (ray η a) / (2 * a)

private theorem chord_dist (ξ η : GeodesicRay o) {a : ℝ} (ha : 0 < a) :
    dist (ray ξ a) (ray η a) = 2 * a * chord ξ η a :=
  (mul_div_cancel₀ _ (mul_pos zero_lt_two ha).ne').symm

private theorem chord_limit (hZ : IsCAT0 Z) (ξ η : GeodesicRay o)
    (hang : titsAngle ξ η ∈ Set.Ioo 0 Real.pi) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ R : ℕ → ℝ, (∀ n, 0 < R n) →
      Tendsto R atTop atTop → Tendsto (fun n => chord ξ η (R n)) atTop (𝓝 c) := by
  let f (t : Set.Ioi (0 : ℝ)) := chord ξ η t.val
  have he : titsAngle ξ η = 2 * Real.arcsin (⨆ t, f t) := by
    unfold titsAngle
    congr 2
    apply iSup_congr
    intro t
    have eq : t.val.toNNReal = ⟨t.val, t.property.le⟩ :=
      NNReal.eq (Real.coe_toNNReal _ t.property.le)
    simp only [f, chord, ray, eq]
  rw [he] at hang
  have hmono : Monotone f := by
    intro s t hst
    have hs : 0 < s.val := s.property
    have ht : 0 < t.val := t.property
    have hu : s.val / t.val ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.le ht.le, (div_le_one ht).mpr hst⟩
    have h := dist_geodesic_le_of_same_origin hZ (initial_segment ξ ht.le)
      (initial_segment η ht.le) hu
    rw [div_mul_cancel₀ _ ht.ne'] at h
    unfold f chord
    exact (div_le_div_of_nonneg_right h (by positivity : 0 ≤ 2 * s.val)).trans_eq
      (by field_simp)
  have hb : BddAbove (Set.range f) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    apply (div_le_one (mul_pos zero_lt_two t.property)).mpr
    apply (dist_triangle_right _ _ o).trans
    rw [ray_base ξ t.property.le, ray_base η t.property.le, two_mul]
  refine ⟨⨆ t, f t, Real.arcsin_pos.mp (by linarith [hang.1]),
    Real.arcsin_lt_pi_div_two.mp (by linarith [hang.2]), fun R hR htop => ?_⟩
  have ht : Tendsto (fun n => (⟨R n, hR n⟩ : Set.Ioi (0 : ℝ))) atTop atTop :=
    tendsto_atTop.2 fun b => htop.eventually (eventually_ge_atTop b.val)
  exact (tendsto_atTop_ciSup hmono hb).comp ht

/-- CAT(0) comparison in arclength parameters with an upper bound for
the opposite side of the comparison triangle. -/
private theorem compare_sides (hZ : IsCAT0 Z) {x b e : Z} {γ β : ℝ → Z}
    (hγ : IsGeodesicSegment x b γ) (hβ : IsGeodesicSegment x e β)
    {R D s T U : ℝ} (hR : 0 < R) (hD : 0 < D) (hs : s ∈ Set.Icc 0 R)
    (hT : T ∈ Set.Icc 0 D) (hb : dist x b = R) (he : dist x e = D)
    (hbe : dist b e ^ 2 ≤ R ^ 2 + D ^ 2 + 2 * R * D * U) :
    dist (γ (s / R)) (β (T / D)) ^ 2 ≤ s ^ 2 + T ^ 2 + 2 * s * T * U := by
  have hs' : s / R ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 hR.le, (div_le_one hR).mpr hs.2⟩
  have hT' : T / D ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hT.1 hD.le, (div_le_one hD).mpr hT.2⟩
  have h := hZ.2 _ _ _ _ _ hγ hβ _ hs' _ hT'
  rw [hb, he] at h
  refine (h.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hbe (mul_nonneg hs'.1 hT'.1)) _)).trans_eq ?_
  field_simp
  ring

/-- Compare ξ(2R) to η(R) using the triangle at radius 2R. -/
private theorem double_bound (hZ : IsCAT0 Z) (ξ η : GeodesicRay o) {R : ℝ} (hR : 0 < R) :
    dist (ray ξ (2 * R)) (ray η R) ^ 2 ≤ R ^ 2 + 8 * R ^ 2 * chord ξ η (2 * R) ^ 2 := by
  have h2 := mul_pos zero_lt_two hR
  have h := hZ.2 _ _ _ _ _ (initial_segment ξ h2.le) (initial_segment η h2.le)
    1 ⟨zero_le_one, le_rfl⟩ (1 / 2) ⟨by linarith, by linarith⟩
  rw [one_mul, show 1 / 2 * (2 * R) = R by ring,
    dist_comm o, ray_base ξ h2.le, dist_comm o, ray_base η h2.le, chord_dist ξ η h2] at h
  linarith only [h]

private noncomputable def slope (ξ η : GeodesicRay o) (R : ℝ) : ℝ :=
  (2 * chord ξ η (2 * R) ^ 2 - chord ξ η R ^ 2) / chord ξ η R

/-- Opposite directions of the first ray give two upper bounds with
asymptotically opposite mixed terms. -/
private theorem two_sides (hZ : IsCAT0 Z) (ξ η : GeodesicRay o)
    {R s T : ℝ} (hR : 0 < R) (hs : s ∈ Set.Icc 0 R)
    (hT : 0 < T) (hD : T ≤ dist (ray ξ R) (ray η R))
    {β : ℝ → Z} (hβ : IsGeodesicSegment (ray ξ R) (ray η R) β) :
    let p := β (T / dist (ray ξ R) (ray η R))
    dist p (ray ξ (R + s)) ^ 2 ≤ s ^ 2 + T ^ 2 + 2 * s * T * slope ξ η R ∧
    dist p (ray ξ (R - s)) ^ 2 ≤ s ^ 2 + T ^ 2 - 2 * s * T * chord ξ η R := by
  have hd := hT.trans_le hD
  have hc : 0 < chord ξ η R := div_pos hd (mul_pos zero_lt_two hR)
  have h2 := mul_pos zero_lt_two hR
  constructor
  · have h := compare_sides hZ (ray_segment ξ hR.le h2.le) hβ hR hd hs ⟨hT.le, hD⟩
      (by rw [ray_dist ξ hR.le h2.le, abs_of_nonpos (by linarith)]; ring)
      rfl (U := slope ξ η R) (by
        apply (double_bound hZ ξ η hR).trans_eq
        rw [chord_dist ξ η hR, slope]
        field_simp
        ring)
    rw [show R + s / R * (2 * R - R) = R + s by field_simp; ring, dist_comm] at h
    exact h
  · have h := compare_sides hZ (ray_segment ξ hR.le le_rfl) hβ hR hd hs ⟨hT.le, hD⟩
      (by rw [ray_dist ξ hR.le le_rfl, sub_zero, abs_of_pos hR])
      rfl (U := -chord ξ η R) (by
        rw [show ray ξ 0 = o by simp [ray, ξ.map_zero'], dist_comm o, ray_base η hR.le,
          chord_dist ξ η hR]
        exact le_of_eq (by ring))
    rw [show R + s / R * (0 - R) = R - s by field_simp; ring, dist_comm,
      mul_neg, ← sub_eq_add_neg] at h
    exact h

/-- The midpoint inequality supplies the other bound in each direction. -/
private theorem squeeze_sides (hZ : IsCAT0 Z) (ξ η : GeodesicRay o)
    {R s T : ℝ} (hR : 0 < R) (hs : s ∈ Set.Icc 0 R)
    (hT : 0 < T) (hD : T ≤ dist (ray ξ R) (ray η R))
    {β : ℝ → Z} (hβ : IsGeodesicSegment (ray ξ R) (ray η R) β) :
    let p := β (T / dist (ray ξ R) (ray η R))
    dist p (ray ξ (R + s)) ^ 2 ∈ Set.Icc
      (s ^ 2 + T ^ 2 + 2 * s * T * chord ξ η R)
      (s ^ 2 + T ^ 2 + 2 * s * T * slope ξ η R) ∧
    dist p (ray ξ (R - s)) ^ 2 ∈ Set.Icc
      (s ^ 2 + T ^ 2 - 2 * s * T * slope ξ η R)
      (s ^ 2 + T ^ 2 - 2 * s * T * chord ξ η R) := by
  let p := β (T / dist (ray ξ R) (ray η R))
  have hd := hT.trans_le hD
  have ht : T / dist (ray ξ R) (ray η R) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hT.le hd.le, (div_le_one hd).mpr hD⟩
  have hp : dist p (ray ξ R) = T := by
    have h := hβ.2.2 _ ht 0 ⟨le_rfl, zero_le_one⟩
    rw [hβ.1, sub_zero, abs_of_nonneg ht.1, div_mul_cancel₀ _ hd.ne'] at h
    exact h
  have hplus := add_nonneg hR.le hs.1
  have hminus := sub_nonneg.mpr hs.2
  have hm := midpoint_bound hZ (m := ray ξ R) (a := ray ξ (R + s)) (b := ray ξ (R - s))
    (r := s) (by rw [ray_dist ξ hplus hR.le, sq_abs]; ring)
    (by rw [ray_dist ξ hminus hR.le, sq_abs]; ring)
    (by rw [ray_dist ξ hplus hminus, sq_abs]; ring) p
  rw [hp] at hm
  obtain ⟨h₁, h₂⟩ := two_sides hZ ξ η hR hs hT hD hβ
  change dist p _ ^ 2 ≤ _ at h₁ h₂
  exact ⟨⟨by linarith only [hm, h₂], h₁⟩, ⟨by linarith only [hm, h₁], h₂⟩⟩

/-- Recenter on the first ray. The limiting squared distances to this
line are Euclidean, with horizontal offset -Tc and height T √(1-c²). -/
private theorem transverse_profile (hZ : IsCAT0 Z) (ξ η : GeodesicRay o)
    (hang : titsAngle ξ η ∈ Set.Ioo 0 Real.pi) (H : ℝ) (hH : 0 < H) :
    ∃ (L : ℕ → ℝ → Z) (p : ℕ → Z),
      (∀ s t, ∀ᶠ n in atTop, dist (L n s) (L n t) ^ 2 = (s - t) ^ 2) ∧
      ∀ s, Tendsto (fun n => dist (p n) (L n s) ^ 2) atTop (𝓝 (s ^ 2 + H ^ 2)) := by
  obtain ⟨c, hc, hc1, hlim⟩ := chord_limit hZ ξ η hang
  let R (n : ℕ) := (n : ℝ) + 1
  have hR (n : ℕ) : 0 < R n := by unfold R; positivity
  have top : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n => (lt_add_one (n : ℝ)).le) tendsto_natCast_atTop_atTop
  have h1 := hlim R hR top
  have h2 := hlim _ (fun n => mul_pos zero_lt_two (hR n)) (top.const_mul_atTop zero_lt_two)
  have hslope : Tendsto (fun n => slope ξ η (R n)) atTop (𝓝 c) := by
    have h := (((h2.pow 2).const_mul 2).sub (h1.pow 2)).div h1 hc.ne'
    rw [show (2 * c ^ 2 - c ^ 2) / c = c by field_simp; ring] at h
    exact h
  have hd : Tendsto (fun n => dist (ray ξ (R n)) (ray η (R n))) atTop atTop := by
    simp only [chord_dist ξ η (hR _)]
    exact (top.const_mul_atTop zero_lt_two).atTop_mul_pos hc h1
  have hpos : 0 < 1 - c ^ 2 := by nlinarith
  let T := H / Real.sqrt (1 - c ^ 2)
  have hT : 0 < T := div_pos hH (Real.sqrt_pos.2 hpos)
  have hsq : T ^ 2 * (1 - c ^ 2) = H ^ 2 := by
    unfold T
    rw [div_pow, Real.sq_sqrt hpos.le, div_mul_cancel₀ _ hpos.ne']
  choose β hβ using fun n => hZ.1 (ray ξ (R n)) (ray η (R n))
  let p (n : ℕ) := β n (T / dist (ray ξ (R n)) (ray η (R n)))
  have pair (s : ℝ) (hs : 0 ≤ s) :
      Tendsto (fun n => dist (p n) (ray ξ (R n + s)) ^ 2) atTop
        (𝓝 (s ^ 2 + T ^ 2 + 2 * s * T * c)) ∧
      Tendsto (fun n => dist (p n) (ray ξ (R n - s)) ^ 2) atTop
        (𝓝 (s ^ 2 + T ^ 2 - 2 * s * T * c)) := by
    have hev := (top.eventually (eventually_ge_atTop s)).and (hd.eventually (eventually_ge_atTop T))
    have bounds := hev.mono fun n hn =>
      squeeze_sides hZ ξ η (hR n) ⟨hs, hn.1⟩ hT hn.2 (hβ n)
    have base : Tendsto (fun _ : ℕ => s ^ 2 + T ^ 2) atTop (𝓝 (s ^ 2 + T ^ 2)) :=
      tendsto_const_nhds
    have lo := h1.const_mul (2 * s * T)
    have hi := hslope.const_mul (2 * s * T)
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' (base.add lo) (base.add hi)
        (bounds.mono fun _ h => h.1.1) (bounds.mono fun _ h => h.1.2),
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (base.sub hi) (base.sub lo)
        (bounds.mono fun _ h => h.2.1) (bounds.mono fun _ h => h.2.2)⟩
  have both (s : ℝ) : Tendsto (fun n => dist (p n) (ray ξ (R n + s)) ^ 2) atTop
      (𝓝 (s ^ 2 + T ^ 2 + 2 * s * T * c)) := by
    rcases le_total 0 s with hs | hs
    · exact (pair s hs).1
    · have h := (pair (-s) (neg_nonneg.mpr hs)).2
      simp only [sub_neg_eq_add, neg_sq, mul_neg, neg_mul] at h
      exact h
  refine ⟨fun n s => ray ξ (R n + (s - T * c)), p, ?_, ?_⟩
  · intro s t
    filter_upwards [top.eventually (eventually_ge_atTop (T * c - s)),
      top.eventually (eventually_ge_atTop (T * c - t))] with n hs ht
    rw [ray_dist ξ (by linarith : 0 ≤ R n + (s - T * c)) (by linarith : 0 ≤ R n + (t - T * c)),
      sq_abs]
    ring
  · intro s
    have he : (s - T * c) ^ 2 + T ^ 2 + 2 * (s - T * c) * T * c = s ^ 2 + H ^ 2 := by
      linarith only [hsq]
    rw [← he]
    exact both _

end Chords

/-- Take the limit of the recentered line together with its transverse
point and all Euclidean directions. Only Y needs to be cocompact. -/
private theorem product_height {Z : Type*} [MetricSpace Z] {o : Z} {r : ℕ}
    (hc : RankTwo.CocompactIsometries Y) (hZ : IsCAT0 Z) (P : E r → Z → Y)
    (hP : ∀ u v x y, dist (P u x) (P v y) ^ 2 = dist u v ^ 2 + dist x y ^ 2)
    (ξ η : GeodesicRay o) (hang : titsAngle ξ η ∈ Set.Ioo 0 Real.pi)
    (H : ℝ) (hH : 0 < H) :
    ∃ (L : E (r + 1) → Y) (p : Y), Isometry L ∧
      ∀ v, dist p (L v) ^ 2 = ‖v‖ ^ 2 + H ^ 2 := by
  obtain ⟨L, p, hL, hp⟩ := transverse_profile hZ ξ η hang H hH
  let f (n : ℕ) : Option (E (r + 1)) → Y
    | none => P 0 (p n)
    | some v => P (tail v) (L n (v 0))
  let D : Option (E (r + 1)) → Option (E (r + 1)) → ℝ
    | none, none => 0
    | none, some v => ‖v‖ ^ 2 + H ^ 2
    | some v, none => ‖v‖ ^ 2 + H ^ 2
    | some v, some w => dist v w ^ 2
  have hpoint (v : E (r + 1)) :
      Tendsto (fun n => dist (f n none) (f n (some v)) ^ 2) atTop (𝓝 (‖v‖ ^ 2 + H ^ 2)) := by
    have hv := dist_split v 0
    have hz : tail (0 : E (r + 1)) = 0 := by ext; simp [tail]
    rw [hz, dist_zero_right, dist_zero_right] at hv
    simp only [PiLp.zero_apply, sub_zero] at hv
    simp only [f, hP, dist_zero_left, hv, add_assoc]
    exact (hp (v 0)).const_add _
  have ht (v w : Option (E (r + 1))) :
      Tendsto (fun n => dist (f n v) (f n w) ^ 2) atTop (𝓝 (D v w)) := by
    match v, w with
    | none, none => simp [D]
    | none, some v => exact hpoint v
    | some v, none => simpa only [dist_comm] using hpoint v
    | some v, some w =>
      apply tendsto_const_nhds.congr'
      filter_upwards [hL (v 0) (w 0)] with n hn
      simp only [D, f, hP, hn, dist_split v w]
  obtain ⟨F, hF⟩ := realize none hc f D ht
  refine ⟨fun v => F (some v), F none, Isometry.of_dist_eq fun v w => ?_, fun v => hF _ _⟩
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (hF (some v) (some w))

/-- A short nonzero Tits angle in the transverse factor of an embedded
product produces two additional flat directions. -/
theorem flat_of_short_angle {Z : Type*} [MetricSpace Z] {r : ℕ}
    (hY : IsCAT0 Y) (hc : RankTwo.CocompactIsometries Y) (hZ : IsCAT0 Z)
    (P : EuclideanSpace ℝ (Fin r) → Z → Y)
    (hP : ∀ u v x y, dist (P u x) (P v y) ^ 2 = dist u v ^ 2 + dist x y ^ 2)
    {o : Z} (ξ η : GeodesicRay o) (hang : titsAngle ξ η ∈ Set.Ioo 0 Real.pi) :
    ∃ F : EuclideanSpace ℝ (Fin (r + 2)) → Y, IsFlat (r + 2) F :=
  flat_of_heights hY hc (product_height hc hZ P hP ξ η hang)

/-- The short-arc join bound for Case 1, directly from ambient flat rank. -/
theorem kleiner_join_arc {Y Z : Type} [MetricSpace Y] [ProperSpace Y]
    [MetricSpace Z] [ProperSpace Z] {d r : ℕ}
    (hY : IsCAT0 Y)
    (hc : ∃ K : Set Y, IsCompact K ∧ ∀ y : Y, ∃ φ : Y ≃ᵢ Y, ∃ x ∈ K, φ x = y)
    (hrank : HasFlatRankLE Y (d + 1)) (hZ : IsCAT0 Z)
    (_hunb : ¬ Bornology.IsBounded (Set.univ : Set Z))
    (P : EuclideanSpace ℝ (Fin r) → Z → Y)
    (hP : ∀ u v x y, dist (P u x) (P v y) ^ 2 = dist u v ^ 2 + dist x y ^ 2)
    {o : Z} (ξ η : GeodesicRay o) (hang : titsAngle ξ η ∈ Set.Ioo 0 Real.pi) :
    r + 1 ≤ d := by
  obtain ⟨F, hF⟩ := flat_of_short_angle hY hc hZ P hP ξ η hang
  exact Nat.le_of_succ_le_succ (hrank _ F hF)

end FactorBounds

/-- The join bound in the product induction, obtained directly from the
flat-rank hypothesis on the ambient factor. -/
theorem ProductSplittingData.kleiner_join_bound {Γ X : Type*} [Group Γ] [MetricSpace X]
    [ProperSpace X] [Nonempty X] [MulAction Γ X] (S : ProductSplittingData Γ X)
    (hact : IsGeometricAction Γ X) (i : Fin S.k) (r : ℕ) (W : Set (S.X_i i)) :
    letI := S.instMetric i
    IsClosedConvex W → ¬ Bornology.IsBounded W →
    (∃ P : EuclideanSpace ℝ (Fin r) → W → S.X_i i,
      ∀ u v x y, dist (P u x) (P v y) ^ 2 = dist u v ^ 2 + dist x.1 y.1 ^ 2) →
    r ≤ S.d_i i := by
  let _ := S.instMetric i
  let _ := S.instProper i
  rintro hW hu ⟨P, hP⟩
  obtain ⟨F, hF⟩ := FactorBounds.flat_of_unbounded (S.cat0_i i) (S.factor_cocompact hact i)
    hW hu P hP
  exact Nat.le_of_succ_le_succ (S.d_i_spec i _ F hF)

end StrongTitsCAT0
