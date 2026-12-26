-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Proofs.MetricGraph
public import StrongTitsCAT0.Proofs.Regular
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Accumulating off-circle arcs

[STA26, Lemma 2.18] from the support arcs and a common antipode to the circle.
The construction only uses angular geometry. A small tripod locates the end
of the overlap of two segments. A second tripod argument shows directly that
every subarc of the resulting embedded path of length below π minimizes.
No discreteness of the action or of the branching is involved.

* `approaches_of_arcs` works with any angularly closed π-convex set.
* `closed_convex_of_semicircles` proves these conditions from two semicircles.
-/

namespace StrongTitsCAT0.RankTwo

variable {Y : Type*} [MetricSpace Y] {o : Y}

namespace OffCircle

private lemma comm (x y : GeodesicRay o) : titsAngle x y = titsAngle y x := by
  unfold titsAngle
  congr 2
  exact congrArg iSup (funext fun t => by rw [dist_comm])

private lemma zero (x : GeodesicRay o) : titsAngle x x = 0 := by
  simp [titsAngle, ciSup_const]

private lemma eq_of_zero (geo : BoundaryGeometry Y) {x y : GeodesicRay o}
    (h : titsAngle x y = 0) : x = y := by
  by_contra ne
  exact ((geo.angular o x y).1 ne).ne' h

/-- Unit speed in the angular metric on a closed interval. -/
private def Segment (f : ℝ → GeodesicRay o) (a b : ℝ) : Prop :=
  ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, titsAngle (f s) (f t) = |s - t|

private lemma Segment.inj {f : ℝ → GeodesicRay o} {a b : ℝ} (h : Segment f a b) :
    Set.InjOn f (Set.Icc a b) := by
  intro u hu v hv e
  have d := h u hu v hv
  rw [e, zero] at d
  exact sub_eq_zero.mp (abs_eq_zero.mp d.symm)

/-- On a short segment an intermediate point is determined by the distance
from either end. The two formulas allow either orientation of the segment. -/
private lemma Segment.locate (geo : BoundaryGeometry Y) {f : ℝ → GeodesicRay o}
    {a b : ℝ} (h : Segment f a b) {u v : ℝ} (hu : u ∈ Set.Icc a b)
    (hv : v ∈ Set.Icc a b) (huv : u ≤ v) (hlt : v - u < Real.pi)
    {m : GeodesicRay o}
    (hm : titsAngle (f u) (f v) = titsAngle (f u) m + titsAngle (f v) m) :
    ∃ r ∈ Set.Icc u v, f r = m ∧ r - u = titsAngle (f u) m ∧ v - r = titsAngle (f v) m := by
  have d := h u hu v hv
  rw [abs_of_nonpos (sub_nonpos.mpr huv)] at d
  let r := u + titsAngle (f u) m
  have hr : r ∈ Set.Icc u v := by
    unfold r
    constructor <;> linarith [titsAngle_nonneg (f u) m, titsAngle_nonneg (f v) m]
  have hr' : r ∈ Set.Icc a b := ⟨hu.1.trans hr.1, hr.2.trans hv.2⟩
  have dr := h u hu r hr'
  have er := h v hv r hr'
  rw [abs_of_nonpos (sub_nonpos.mpr hr.1)] at dr
  rw [abs_of_nonneg (sub_nonneg.mpr hr.2)] at er
  have hru : r - u = titsAngle (f u) m := by unfold r; ring
  refine ⟨r, hr, ?_, hru, by linarith⟩
  apply eq_of_zero geo
  rw [geo.aligned o (f u) (f v) (f r) m (by linarith) (by linarith) hm,
    show titsAngle (f u) (f r) = titsAngle (f u) m by linarith, sub_self, abs_zero]

/-- If the two segments meet only at their joint, a shortcut between the
two arms with span below π would give a second intersection at the tripod
center. -/
private lemma across (geo : BoundaryGeometry Y) (dim : DimOneLE o)
    {α : ℝ → GeodesicRay o} {s L : ℝ} (left : Segment α 0 s) (right : Segment α s L)
    (inj : Set.InjOn α (Set.Icc 0 L)) {u v : ℝ} (hu : u ∈ Set.Icc 0 s)
    (hv : v ∈ Set.Icc s L) (hlt : v - u < Real.pi) :
    titsAngle (α u) (α v) = v - u := by
  have hs := hu.1.trans hu.2
  have hsL := hv.1.trans hv.2
  have us := left u hu s (Set.right_mem_Icc.mpr hs)
  have sv := right s (Set.left_mem_Icc.mpr hsL) v hv
  rw [abs_of_nonpos (sub_nonpos.mpr hu.2)] at us
  rw [abs_of_nonpos (sub_nonpos.mpr hv.1)] at sv
  have uv := (geo.angular o (α u) (α v)).2.2 (α s)
  rw [comm (α v) (α s)] at uv
  obtain ⟨m, hm, hdist, hn⟩ := geo.tripod o dim (α u) (α s) (α v) (by linarith)
  obtain ⟨p, hp, hpm, _, hp'⟩ := left.locate geo hu (Set.right_mem_Icc.mpr hs)
    hu.2 (by linarith [hv.1]) hm
  obtain ⟨q, hq, hqm, hq', _⟩ := right.locate geo (Set.left_mem_Icc.mpr hsL) hv
    hv.1 (by linarith [hu.2]) hn
  have he : α p = α q := hpm.trans hqm.symm
  have epq := inj (show p ∈ Set.Icc 0 L from ⟨hu.1.trans hp.1, hp.2.trans hsL⟩)
    (show q ∈ Set.Icc 0 L from ⟨hs.trans hq.1, hq.2.trans hv.2⟩) he
  linarith

/-- Short subarcs of an embedded two-segment path minimize. -/
private lemma short_dist (geo : BoundaryGeometry Y) (dim : DimOneLE o)
    {α : ℝ → GeodesicRay o} {s L : ℝ} (left : Segment α 0 s) (right : Segment α s L)
    (inj : Set.InjOn α (Set.Icc 0 L)) {u v : ℝ} (hu : u ∈ Set.Icc 0 L)
    (hv : v ∈ Set.Icc 0 L) (hlt : |u - v| < Real.pi) :
    titsAngle (α u) (α v) = |u - v| := by
  rcases le_total u s with hus | hsu <;> rcases le_total v s with hvs | hsv
  · exact left u ⟨hu.1, hus⟩ v ⟨hv.1, hvs⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr (hus.trans hsv))] at hlt ⊢
    rw [across geo dim left right inj (u := u) (v := v) ⟨hu.1, hus⟩ ⟨hsv, hv.2⟩
      (by linarith)]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (hvs.trans hsu))] at hlt ⊢
    rw [comm]
    exact across geo dim left right inj ⟨hv.1, hvs⟩ ⟨hsu, hu.2⟩ hlt
  · exact right u ⟨hsu, hu.2⟩ v ⟨hsv, hv.2⟩

/-- Find the joint of the outgoing and returning paths by looking only
at their initial pieces of length δ measured from the common point.
The tripod center lies at time s on f and t = δ - s on g. Any other
common point on f at time u gives a path of length 2u from f 0 to g δ,
and hence u ≥ s. -/
private lemma splice_point (geo : BoundaryGeometry Y) (dim : DimOneLE o)
    {δ D : ℝ} (hδ : 0 < δ) (hsmall : 2 * δ < Real.pi)
    (hD : δ ≤ D) (hπ : D ≤ Real.pi)
    {f g : ℝ → GeodesicRay o} (hf : Segment f 0 δ) (hg : Segment g 0 D)
    (join : g 0 = f δ) (anti : titsAngle (f 0) (g D) = Real.pi) :
    ∃ s ∈ Set.Ioc 0 δ, ∃ t ∈ Set.Icc 0 δ, f s = g t ∧
      ∀ u ∈ Set.Icc 0 s, ∀ v ∈ Set.Icc t D, f u = g v → u = s := by
  have f0 := Set.left_mem_Icc.mpr hδ.le
  have fδ := Set.right_mem_Icc.mpr hδ.le
  have g0 := Set.left_mem_Icc.mpr (hδ.le.trans hD)
  have gδ : δ ∈ Set.Icc 0 D := ⟨hδ.le, hD⟩
  have d₁ := hf 0 f0 δ fδ
  have d₂ := hg 0 g0 δ gδ
  rw [zero_sub, abs_neg, abs_of_pos hδ] at d₁
  rw [join, zero_sub, abs_neg, abs_of_pos hδ] at d₂
  have tri := (geo.angular o (f 0) (g δ)).2.2 (f δ)
  rw [comm (g δ) (f δ)] at tri
  obtain ⟨m, hm, hd, hn⟩ := geo.tripod o dim (f 0) (f δ) (g δ) (by linarith)
  obtain ⟨s, hs, hsm, hs₀, hsδ⟩ := hf.locate geo f0 fδ hδ.le (by linarith) hm
  rw [← join] at hn
  obtain ⟨t, ht, htm, ht₀, htδ⟩ := hg.locate geo g0 gδ hδ.le (by linarith) hn
  rw [join] at ht₀
  have span : titsAngle (f 0) (g δ) = 2 * s := by linarith
  have spos : 0 < s := by
    have lower := (geo.angular o (f 0) (g D)).2.2 (g δ)
    rw [anti, hg D (Set.right_mem_Icc.mpr (hδ.le.trans hD)) δ gδ,
      abs_of_nonneg (sub_nonneg.mpr hD)] at lower
    linarith
  refine ⟨s, ⟨spos, hs.2⟩, t, ht, hsm.trans htm.symm, ?_⟩
  intro u hu v hv e
  have hu' : u ∈ Set.Icc 0 δ := ⟨hu.1, hu.2.trans hs.2⟩
  have hv' : v ∈ Set.Icc 0 D := ⟨ht.1.trans hv.1, hv.2⟩
  have dv := hg 0 g0 v hv'
  rw [join, ← e, hf δ fδ u hu', abs_of_nonneg (sub_nonneg.mpr hu'.2),
    zero_sub, abs_neg, abs_of_nonneg hv'.1] at dv
  have du := (geo.angular o (f 0) (g δ)).2.2 (f u)
  rw [hf 0 f0 u hu', zero_sub, abs_neg, abs_of_nonneg hu.1, e, hg δ gδ v hv',
    abs_of_nonneg (by linarith [hu.1])] at du
  linarith [hu.2]

/-- Concatenate the two arms after deleting the overlap, keeping unit speed. -/
private lemma splice {δ D s t : ℝ}
    {f g : ℝ → GeodesicRay o} (hf : Segment f 0 δ) (hg : Segment g 0 D)
    (hs : s ∈ Set.Ioc 0 δ) (ht : t ∈ Set.Icc 0 D) (hst : f s = g t)
    (onlyJoint : ∀ u ∈ Set.Icc 0 s, ∀ v ∈ Set.Icc t D, f u = g v → u = s) :
    ∃ (L : ℝ) (α : ℝ → GeodesicRay o), s ≤ L ∧ L ≤ δ + D ∧
      (∀ u ∈ Set.Icc 0 s, α u = f u) ∧ α L = g D ∧
      Segment α 0 s ∧ Segment α s L ∧ Set.InjOn α (Set.Icc 0 L) := by
  let L := s + (D - t)
  let α (u : ℝ) := if u ≤ s then f u else g (u - s + t)
  have hsL : s ≤ L := le_add_of_nonneg_right (sub_nonneg.mpr ht.2)
  have ha (u) (hu : u ∈ Set.Icc 0 s) : α u = f u := ite_eq_left hu.2
  have hb (u) (hu : u ∈ Set.Icc s L) : α u = g (u - s + t) := by
    rcases hu.1.eq_or_lt with rfl | h
    · simp [α, hst]
    · exact ite_eq_right h.not_ge
  have sub (u) (hu : u ∈ Set.Icc 0 s) : u ∈ Set.Icc 0 δ := ⟨hu.1, hu.2.trans hs.2⟩
  have shift (u) (hu : u ∈ Set.Icc s L) : u - s + t ∈ Set.Icc t D := by
    have huL : u ≤ s + (D - t) := hu.2
    constructor <;> linarith [hu.1]
  have sub' (u) (hu : u ∈ Set.Icc s L) : u - s + t ∈ Set.Icc 0 D :=
    ⟨ht.1.trans (shift u hu).1, (shift u hu).2⟩
  have left : Segment α 0 s := by
    intro u hu v hv
    rw [ha u hu, ha v hv, hf u (sub u hu) v (sub v hv)]
  have right : Segment α s L := by
    intro u hu v hv
    rw [hb u hu, hb v hv, hg _ (sub' u hu) _ (sub' v hv)]
    congr 1
    ring
  have cross (u) (hu : u ∈ Set.Icc 0 s) (v) (hv : v ∈ Set.Icc s L)
      (e : α u = α v) : u = v := by
    have us : u = s := onlyJoint u hu _ (shift v hv) (by rw [← ha u hu, ← hb v hv, e])
    exact right.inj ⟨us.ge, us.le.trans hsL⟩ hv e
  refine ⟨L, α, hsL, by unfold L; linarith [hs.2, ht.1], ha, ?_, left, right, ?_⟩
  · rw [hb L (Set.right_mem_Icc.mpr hsL), show L - s + t = D by unfold L; ring]
  intro u hu v hv e
  rcases le_total u s with hus | hsu <;> rcases le_total v s with hvs | hsv
  · exact left.inj ⟨hu.1, hus⟩ ⟨hv.1, hvs⟩ e
  · exact cross u ⟨hu.1, hus⟩ v ⟨hsv, hv.2⟩ e
  · exact (cross v ⟨hv.1, hvs⟩ u ⟨hsu, hu.2⟩ e.symm).symm
  · exact right.inj ⟨hsu, hu.2⟩ ⟨hsv, hv.2⟩ e

/-- First contact with a set closed for the angular metric. Taking the
infimum in parameter space avoids any use of the cone topology. -/
private lemma first_contact {σ : Set (GeodesicRay o)}
    (closed : ∀ x : GeodesicRay o, (∀ ε : ℝ, 0 < ε → ∃ y ∈ σ, titsAngle x y < ε) → x ∈ σ)
    {α : ℝ → GeodesicRay o} {s L : ℝ} (h : Segment α s L) (hs : s ≤ L)
    (hL : α L ∈ σ) :
    ∃ r ∈ Set.Icc s L, α r ∈ σ ∧ ∀ u ∈ Set.Ico s r, α u ∉ σ := by
  let T := {u | u ∈ Set.Icc s L ∧ α u ∈ σ}
  have last : L ∈ T := ⟨Set.right_mem_Icc.mpr hs, hL⟩
  have ne : T.Nonempty := ⟨L, last⟩
  have bd : BddBelow T := ⟨s, fun _ hu => hu.1.1⟩
  have hr : sInf T ∈ Set.Icc s L :=
    ⟨le_csInf ne (fun _ hu => hu.1.1), csInf_le bd last⟩
  refine ⟨sInf T, hr, closed _ ?_, fun u hu he => hu.2.not_ge (csInf_le bd
    (show u ∈ T from ⟨⟨hu.1, hu.2.le.trans hr.2⟩, he⟩))⟩
  intro ε hε
  obtain ⟨v, hv, hvε⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right (sInf T) hε)
  refine ⟨α v, hv.2, ?_⟩
  rw [h _ hr _ hv.1, abs_of_nonpos (sub_nonpos.mpr (csInf_le bd hv))]
  linarith

/-- Stop the embedded path at the first return. A shorter return would be
a minimizing arc between points of σ and put the joint in σ by π-convexity. -/
private lemma first_return (geo : BoundaryGeometry Y) (dim : DimOneLE o)
    {σ : Set (GeodesicRay o)}
    (closed : ∀ x : GeodesicRay o, (∀ ε : ℝ, 0 < ε → ∃ y ∈ σ, titsAngle x y < ε) → x ∈ σ)
    (convex : ∀ x ∈ σ, ∀ y ∈ σ, titsAngle x y < Real.pi →
      ∀ z : GeodesicRay o, titsAngle x y = titsAngle x z + titsAngle y z → z ∈ σ)
    {α : ℝ → GeodesicRay o} {s L : ℝ} (hs : 0 < s) (hsL : s ≤ L)
    (left : Segment α 0 s) (right : Segment α s L) (inj : Set.InjOn α (Set.Icc 0 L))
    (h₀ : α 0 ∈ σ) (hL : α L ∈ σ) (off : ∀ t ∈ Set.Ioc 0 s, α t ∉ σ) :
    ∃ r : ℝ, LocalArc α r ∧ α r ∈ σ ∧ (∀ t ∈ Set.Ioo 0 r, α t ∉ σ) ∧
      Real.pi ≤ r ∧ r + titsAngle (α r) (α L) = L := by
  obtain ⟨r, hr, hσ, hbefore⟩ := first_contact closed right hsL hL
  have hlo : Real.pi ≤ r := by
    by_contra! hlt
    have d := across geo dim left right inj (Set.left_mem_Icc.mpr hs.le) hr (by linarith)
    rw [sub_zero] at d
    apply off s ⟨hs, le_rfl⟩
    apply convex _ h₀ _ hσ (d.trans_lt hlt)
    rw [left _ (Set.left_mem_Icc.mpr hs.le) _ (Set.right_mem_Icc.mpr hs.le),
      right _ hr _ (Set.left_mem_Icc.mpr hsL), zero_sub, abs_neg, abs_of_pos hs,
      abs_of_nonneg (sub_nonneg.mpr hr.1)]
    linarith
  have sub {u} (hu : u ∈ Set.Icc 0 r) : u ∈ Set.Icc 0 L := ⟨hu.1, hu.2.trans hr.2⟩
  refine ⟨r, ⟨hs.trans_le hr.1, fun _ hu _ hv => inj (sub hu) (sub hv), ?_⟩, hσ, ?_, hlo, ?_⟩
  · intro t _
    refine ⟨Real.pi / 2, half_pos Real.pi_pos, ?_⟩
    intro u hu v hv hut hvt
    apply short_dist geo dim left right inj (sub hu) (sub hv)
    rw [abs_lt] at hut hvt ⊢
    constructor <;> linarith
  · intro t ht
    rcases le_total t s with hts | hst
    · exact off t ⟨ht.1, hts⟩
    · exact hbefore t ⟨hst, ht.2⟩
  · rw [right _ hr _ (Set.right_mem_Icc.mpr hsL), abs_of_nonpos (sub_nonpos.mpr hr.2)]
    ring

/-! ### The two semicircles of [STA26, Proposition 2.17] -/

/-- The parameter given by angular distance to the start is 1-Lipschitz,
so a point outside a semicircle has positive distance from it. -/
private lemma separated (geo : BoundaryGeometry Y) {f : ℝ → GeodesicRay o}
    (h : Segment f 0 Real.pi) {x : GeodesicRay o} (hx : x ∉ f '' Set.Icc 0 Real.pi) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ f '' Set.Icc 0 Real.pi, ε ≤ titsAngle x y := by
  let r := titsAngle (f 0) x
  have hr : r ∈ Set.Icc 0 Real.pi := ⟨titsAngle_nonneg _ _, (geo.angular o _ _).2.1⟩
  have ne : x ≠ f r := fun e => hx ⟨r, hr, e.symm⟩
  refine ⟨titsAngle x (f r) / 2, half_pos ((geo.angular o _ _).1 ne), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have d := h 0 (Set.left_mem_Icc.mpr Real.pi_pos.le) u hu
  rw [zero_sub, abs_neg, abs_of_nonneg hu.1] at d
  have d₁ := (geo.angular o (f 0) x).2.2 (f u)
  have d₂ := (geo.angular o (f 0) (f u)).2.2 x
  rw [comm (f u) x] at d₂
  have bound : |r - u| ≤ titsAngle x (f u) := by
    unfold r
    rw [abs_le]
    constructor <;> linarith
  have tri := (geo.angular o x (f r)).2.2 (f u)
  rw [h r hr u hu] at tri
  linarith

/-- A point of a semicircle has complementary pole distances and all its
short segments to either pole lie on that semicircle. -/
private lemma to_poles (geo : BoundaryGeometry Y)
    {σ : Set (GeodesicRay o)} {f : ℝ → GeodesicRay o} (h : Segment f 0 Real.pi)
    (sub : f '' Set.Icc 0 Real.pi ⊆ σ) {x} (hx : x ∈ f '' Set.Icc 0 Real.pi) :
    titsAngle x (f 0) + titsAngle x (f Real.pi) = Real.pi ∧
    ∀ p, p = f 0 ∨ p = f Real.pi → titsAngle x p < Real.pi →
      ∀ z, titsAngle x p = titsAngle x z + titsAngle p z → z ∈ σ := by
  obtain ⟨u, hu, rfl⟩ := hx
  have h₀ := Set.left_mem_Icc.mpr Real.pi_pos.le
  have hπ := Set.right_mem_Icc.mpr Real.pi_pos.le
  constructor
  · rw [h _ hu _ h₀, h _ hu _ hπ, sub_zero, abs_of_nonneg hu.1,
      abs_of_nonpos (sub_nonpos.mpr hu.2)]
    ring
  intro p hp lt z hz
  apply sub
  rcases hp with rfl | rfl
  · rw [comm (f u) (f 0)] at lt hz
    rw [add_comm] at hz
    obtain ⟨r, hr, e, _⟩ := h.locate geo h₀ hu hu.1
      (by rw [h _ h₀ _ hu, abs_of_nonpos (sub_nonpos.mpr hu.1)] at lt; linarith) hz
    exact ⟨r, ⟨hr.1, hr.2.trans hu.2⟩, e⟩
  · obtain ⟨r, hr, e, _⟩ := h.locate geo hu hπ hu.2
      (by rw [h _ hu _ hπ, abs_of_nonpos (sub_nonpos.mpr hu.2)] at lt; linarith) hz
    exact ⟨r, ⟨hu.1.trans hr.1, hr.2⟩, e⟩

/-- The pole with smaller sum of distances completes a short side to a
triangle of perimeter below 2π. Its tripod covers the side by the two
segments to this pole. -/
private lemma via_pole (geo : BoundaryGeometry Y) (dim : DimOneLE o)
    {σ : Set (GeodesicRay o)} {x y p z : GeodesicRay o}
    (hlt : titsAngle x y < Real.pi) (hz : titsAngle x y = titsAngle x z + titsAngle y z)
    (h : titsAngle x p + titsAngle y p ≤ Real.pi)
    (hx : titsAngle x p < Real.pi →
      ∀ w, titsAngle x p = titsAngle x w + titsAngle p w → w ∈ σ)
    (hy : titsAngle y p < Real.pi →
      ∀ w, titsAngle y p = titsAngle y w + titsAngle p w → w ∈ σ) : z ∈ σ := by
  obtain ⟨m, hm, h₁, h₂⟩ := geo.tripod o dim x y p (by linarith)
  have d := geo.aligned o x y z m hlt hz hm
  have t := (geo.angular o p z).2.2 m
  rcases le_total (titsAngle x z) (titsAngle x m) with le | le
  · rw [abs_of_nonpos (sub_nonpos.mpr le)] at d
    exact hx (by linarith [titsAngle_nonneg y m]) z
      (by linarith [(geo.angular o x p).2.2 z])
  · rw [abs_of_nonneg (sub_nonneg.mpr le)] at d
    exact hy (by linarith [titsAngle_nonneg x m]) z
      (by linarith [(geo.angular o y p).2.2 z])

end OffCircle

open OffCircle

/-- [STA26, Lemma 2.18], with a common antipode ζ supplied explicitly.
The only input on the circle beyond the endpoints is that σ is angularly
closed and π-convex. The short-segment hypothesis is [BH99, II.9.21] at o.
The return segment for a pair at distance π comes from the support arcs. -/
public theorem approaches_of_arcs (geo : BoundaryGeometry Y) (dim : DimOneLE o)
    {σ S : Set (GeodesicRay o)} (hsub : σ ⊆ S)
    {ξ η : GeodesicRay o} (hξ : ξ ∈ σ) (hη : η ∈ σ) (hξη : titsAngle ξ η = Real.pi)
    (arcs : ∀ x ∈ S, ∀ y ∈ S, titsAngle x y = Real.pi →
      ∃ α : ℝ → GeodesicRay o, α 0 = x ∧ α Real.pi = y ∧
        (∀ t ∈ Set.Icc (0 : ℝ) Real.pi, α t ∈ S) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, titsAngle (α s) (α t) = |s-t|)
    {ζ : GeodesicRay o} (hζ : ζ ∈ S) (hant : ∀ x ∈ σ, titsAngle x ζ = Real.pi)
    (closed : ∀ x : GeodesicRay o, (∀ ε : ℝ, 0 < ε → ∃ y ∈ σ, titsAngle x y < ε) → x ∈ σ)
    (convex : ∀ x ∈ σ, ∀ y ∈ σ, titsAngle x y < Real.pi →
      ∀ z : GeodesicRay o, titsAngle x y = titsAngle x z + titsAngle y z → z ∈ σ)
    (short : ∀ x y : GeodesicRay o, 0 < titsAngle x y → titsAngle x y < Real.pi →
      ∃ α : ℝ → GeodesicRay o, α 0 = x ∧ α (titsAngle x y) = y ∧
        ∀ s ∈ Set.Icc (0 : ℝ) (titsAngle x y), ∀ t ∈ Set.Icc (0 : ℝ) (titsAngle x y),
          titsAngle (α s) (α t) = |s-t|) :
    Approaches σ ξ η := by
  obtain ⟨f, hf₀, hfπ, hfS, hf⟩ := arcs ξ (hsub hξ) ζ hζ (hant ξ hξ)
  have off (u : ℝ) (hu : u ∈ Set.Ioc 0 Real.pi) : f u ∉ σ := by
    intro he
    have d := hant (f u) he
    rw [← hfπ, hf u ⟨hu.1.le, hu.2⟩ _ (Set.right_mem_Icc.mpr Real.pi_pos.le),
      abs_of_nonpos (sub_nonpos.mpr hu.2)] at d
    linarith [hu.1]
  -- A single estimate controls both the excess length and the endpoint error.
  have step (δ : ℝ) (hδ : 0 < δ) (hsmall : 2 * δ < Real.pi) :
      ∃ (r : ℝ) (α : ℝ → GeodesicRay o),
        (LocalArc α r ∧ α 0 = ξ ∧ α r ∈ σ ∧ ∀ t ∈ Set.Ioo 0 r, α t ∉ σ) ∧
        Real.pi ≤ r ∧ r + titsAngle (α r) η ≤ Real.pi + δ := by
    have hI : δ ∈ Set.Icc 0 Real.pi := ⟨hδ.le, by linarith⟩
    have d := hf 0 (Set.left_mem_Icc.mpr Real.pi_pos.le) δ hI
    rw [hf₀, zero_sub, abs_neg, abs_of_pos hδ] at d
    let D := titsAngle (f δ) η
    have hD : δ ≤ D := by
      have tri := (geo.angular o ξ η).2.2 (f δ)
      rw [OffCircle.comm η (f δ)] at tri
      unfold D
      linarith
    have hπ : D ≤ Real.pi := (geo.angular o (f δ) η).2.1
    have back : ∃ g : ℝ → GeodesicRay o, g 0 = f δ ∧ g D = η ∧ Segment g 0 D := by
      rcases hπ.eq_or_lt with e | lt
      · obtain ⟨g, g₀, gπ, _, hg⟩ := arcs _ (hfS δ hI) _ (hsub hη) e
        rw [e]
        exact ⟨g, g₀, gπ, hg⟩
      · exact short (f δ) η (hδ.trans_le hD) lt
    obtain ⟨g, g₀, gD, hg⟩ := back
    have initial : Segment f 0 δ := fun u hu v hv =>
      hf u ⟨hu.1, hu.2.trans hI.2⟩ v ⟨hv.1, hv.2.trans hI.2⟩
    obtain ⟨s, hs, t, ht, hst, onlyJoint⟩ :=
      splice_point geo dim hδ hsmall hD hπ initial hg g₀ (by rwa [hf₀, gD])
    obtain ⟨L, α, hsL, hL, start, finish, left, right, inj⟩ :=
      splice initial hg hs ⟨ht.1, ht.2.trans hD⟩ hst onlyJoint
    have a₀ := (start 0 (Set.left_mem_Icc.mpr hs.1.le)).trans hf₀
    have aL := finish.trans gD
    have outside (u) (hu : u ∈ Set.Ioc 0 s) : α u ∉ σ := by
      rw [start u ⟨hu.1.le, hu.2⟩]
      exact off u ⟨hu.1, hu.2.trans (hs.2.trans hI.2)⟩
    obtain ⟨r, hr, hrσ, hrout, hlo, heq⟩ :=
      first_return geo dim closed convex hs.1 hsL left right inj
        (by rwa [a₀]) (by rwa [aL]) outside
    rw [aL] at heq
    exact ⟨r, α, ⟨hr, a₀, hrσ, hrout⟩, hlo, by linarith⟩
  let δ (n : ℕ) := (Real.pi / 4) * (1 / ((n : ℝ) + 1))
  have hδ (n) : 0 < δ n := by unfold δ; positivity
  have small (n) : 2 * δ n < Real.pi := by
    have h : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    have le := mul_le_mul_of_nonneg_left h (show 0 ≤ Real.pi / 4 by positivity)
    unfold δ
    linarith [Real.pi_pos]
  have lim : Filter.Tendsto δ Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (Real.pi / 4))
  choose L α good lo hi using fun n => step (δ n) (hδ n) (small n)
  refine ⟨hξ, hη, hξη, L, α, good, ?_, ?_⟩
  · have upper := (tendsto_const_nhds (x := Real.pi)).add lim
    rw [add_zero] at upper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper lo ?_
    intro n
    exact (le_add_of_nonneg_right (titsAngle_nonneg _ _)).trans (hi n)
  · exact squeeze_zero (fun _ => titsAngle_nonneg _ _) (fun n => by linarith [lo n, hi n]) lim

/-- Supply both circle hypotheses of `approaches_of_arcs` from the two
semicircles in [STA26, Proposition 2.17]. They need only agree at their
poles, and no distances between different semicircles are required. -/
public theorem closed_convex_of_semicircles (geo : BoundaryGeometry Y) (dim : DimOneLE o)
    {σ : Set (GeodesicRay o)} {f g : ℝ → GeodesicRay o}
    (hσ : σ = f '' Set.Icc 0 Real.pi ∪ g '' Set.Icc 0 Real.pi)
    (h₀ : f 0 = g 0) (hπ : f Real.pi = g Real.pi)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
      titsAngle (f s) (f t) = |s - t|)
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
      titsAngle (g s) (g t) = |s - t|) :
    (∀ x : GeodesicRay o, (∀ ε : ℝ, 0 < ε → ∃ y ∈ σ, titsAngle x y < ε) → x ∈ σ) ∧
    (∀ x ∈ σ, ∀ y ∈ σ, titsAngle x y < Real.pi →
      ∀ z : GeodesicRay o, titsAngle x y = titsAngle x z + titsAngle y z → z ∈ σ) := by
  constructor
  · intro x hx
    by_contra he
    rw [hσ, Set.mem_union, not_or] at he
    obtain ⟨a, ha, da⟩ := separated geo hf he.1
    obtain ⟨b, hb, db⟩ := separated geo hg he.2
    obtain ⟨y, hy, lt⟩ := hx _ (lt_min ha hb)
    rw [hσ] at hy
    rcases hy with hy | hy
    · exact lt.not_ge ((min_le_left _ _).trans (da y hy))
    · exact lt.not_ge ((min_le_right _ _).trans (db y hy))
  have poles (x) (hx : x ∈ σ) :
      titsAngle x (f 0) + titsAngle x (f Real.pi) = Real.pi ∧
      ∀ p, p = f 0 ∨ p = f Real.pi → titsAngle x p < Real.pi →
        ∀ z, titsAngle x p = titsAngle x z + titsAngle p z → z ∈ σ := by
    rw [hσ] at hx ⊢
    rcases hx with hx | hx
    · exact to_poles geo hf Set.subset_union_left hx
    · have ep := to_poles geo hg (Set.subset_union_right (s := f '' Set.Icc 0 Real.pi)) hx
      rwa [← h₀, ← hπ] at ep
  intro x hx y hy hlt z hz
  obtain ⟨dx, ax⟩ := poles x hx
  obtain ⟨dy, ay⟩ := poles y hy
  by_cases h : titsAngle x (f 0) + titsAngle y (f 0) ≤ Real.pi
  · exact via_pole geo dim hlt hz h (ax _ (.inl rfl)) (ay _ (.inl rfl))
  · exact via_pole geo dim hlt hz (p := f Real.pi) (by linarith)
      (ax _ (.inr rfl)) (ay _ (.inr rfl))


end StrongTitsCAT0.RankTwo
