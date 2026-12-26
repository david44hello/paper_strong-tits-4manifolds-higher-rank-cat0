-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Proofs.MetricGraph
public import StrongTitsCAT0.Proofs.Regular
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith

/-!
# Rigidity of the hitting support in Tits dimension at most one

We prove the arc and common antipode conclusions of [STA26, §§2.1, 2.3]
for boundary laws of a single action. The ambient space is proper CAT(0).
The action need not be proper or cocompact.

The only fields used from `BoundaryGeometry` are `angular`, `aligned` and `tripod`.
The midpoint extraction from `Busemann` supplies enough points to construct
the arc directly. In particular we do not need a geodesic existence or
completeness hypothesis on the angular metric.
-/

@[expose] public section
namespace StrongTitsCAT0.RankTwo

variable {Y H : Type*} [MetricSpace Y] {o : Y} [Group H] [MulAction H Y]

namespace Rigid

private lemma symm (x y : GeodesicRay o) : titsAngle x y = titsAngle y x := by
  unfold titsAngle
  congr 2
  exact congrArg iSup (funext fun t => by rw [dist_comm])

private lemma eq_of_le_zero (geo : BoundaryGeometry Y) {x y : GeodesicRay o}
    (h : titsAngle x y ≤ 0) : x = y :=
  Classical.byContradiction fun hne => ((geo.angular o x y).1 hne).not_ge h

/-! ### From dense realizations to a common hemisphere -/

/-- As in `lemma_2_1_realized`, the two closed angular bounds cut out a compact
set of triples. Projecting away the witness preserves closedness. -/
private lemma realize (B : BoundaryLaws (H := H) o)
    (K : Set (GeodesicRay o)) (hK : IsCompact K) (r : ℝ)
    (hdense : B.S ×ˢ B.S ⊆ closure
      {p : GeodesicRay o × GeodesicRay o | p.1 ∈ B.S ∧ p.2 ∈ B.S ∧
        ∃ q ∈ K, titsAngle p.1 q ≤ r ∧ titsAngle q p.2 ≤ Real.pi - r}) :
    ∀ u ∈ B.S, ∀ v ∈ B.S,
      ∃ q ∈ K, titsAngle u q ≤ r ∧ titsAngle q v ≤ Real.pi - r := by
  intro u hu v hv
  let F : Set ((GeodesicRay o × GeodesicRay o) × GeodesicRay o) :=
    ((B.S ×ˢ B.S) ×ˢ K) ∩ {t | titsAngle t.1.1 t.2 ≤ r} ∩
      {t | titsAngle t.2 t.1.2 ≤ Real.pi - r}
  have hc : IsCompact F := by
    refine (((B.S_compact.prod B.S_compact).prod hK).inter_right ?_).inter_right ?_
    · exact (isClosed_titsAngle_le r).preimage
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    · exact (isClosed_titsAngle_le (Real.pi - r)).preimage
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have huv : (u, v) ∈ Prod.fst '' F := by
    apply (hc.image continuous_fst).isClosed.closure_subset_iff.mpr _ (hdense ⟨hu, hv⟩)
    rintro ⟨x, y⟩ ⟨hx, hy, q, hq, h₁, h₂⟩
    exact ⟨((x, y), q), ⟨⟨⟨⟨hx, hy⟩, hq⟩, h₁⟩, h₂⟩, rfl⟩
  rcases huv with ⟨⟨⟨_, _⟩, q⟩, ⟨⟨⟨_, hq⟩, h₁⟩, h₂⟩, he⟩
  cases he
  exact ⟨q, hq, h₁, h₂⟩

/-- On a compact part of the boundary a cone neighborhood contains a small
angular ball. Minimize the angle on the compact complement. -/
private lemma small_ball (geo : BoundaryGeometry Y) {S V : Set (GeodesicRay o)}
    (hc : IsCompact S) (ho : IsOpen V) {u : GeodesicRay o} (hu : u ∈ V) :
    ∃ r ∈ Set.Ioc (0 : ℝ) Real.pi, ∀ q ∈ S, titsAngle u q ≤ r → q ∈ V := by
  by_cases hn : (S ∩ Vᶜ).Nonempty
  · have hsc : LowerSemicontinuous (fun x => titsAngle u x) :=
      lowerSemicontinuous_iff_isClosed_preimage.mpr fun r =>
        (isClosed_titsAngle_le r).preimage (continuous_const.prodMk continuous_id)
    obtain ⟨x, hx, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hn
      (hc.inter_right ho.isClosed_compl) (hsc.lowerSemicontinuousOn _)
    have hpos := (geo.angular o u x).1 (fun e => hx.2 (e ▸ hu))
    refine ⟨titsAngle u x / 2, ⟨half_pos hpos,
      (half_le_self hpos.le).trans (geo.angular o u x).2.1⟩, ?_⟩
    intro q hq hle
    by_contra hnot
    have h : titsAngle u x ≤ titsAngle u q := hmin (show q ∈ S ∩ Vᶜ from ⟨hq, hnot⟩)
    linarith
  · exact ⟨Real.pi, ⟨Real.pi_pos, le_rfl⟩,
      fun q hq _ => Classical.byContradiction fun hnot => hn ⟨q, hq, hnot⟩⟩

/-- The perturbation in step 1 of [STA26, Prop. 2.9] works on the support
itself, with no graph or component assumptions. -/
private lemma line_loci (geo : BoundaryGeometry Y) (B : BoundaryLaws (H := H) o)
    (realizeS : ∀ u ∈ B.S, ∀ v ∈ B.S, ∀ r ∈ Set.Icc (0 : ℝ) Real.pi,
      ∃ q ∈ B.S, titsAngle u q ≤ r ∧ titsAngle q v ≤ Real.pi - r) (k : ℕ) :
    interior ({pair : B.S ×ˢ B.S |
      ∃ σ : ℝ → Y, IsGeodesicLine σ ∧ dist o (σ 0) ≤ k ∧
        (∃ C : ℝ, ∀ t : NNReal, dist (pair.1.1 t) (σ t) ≤ C) ∧
        (∃ C : ℝ, ∀ t : NNReal, dist (pair.1.2 t) (σ (-t)) ≤ C)}) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro pair hmem
  rw [mem_interior_iff_mem_nhds, nhds_induced] at hmem
  obtain ⟨U, hU, hsub⟩ := Filter.mem_comap.mp hmem
  obtain ⟨W, hW, W', hW', hprod⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨V, hVW, hopen, hu⟩ := mem_nhds_iff.mp hW
  obtain ⟨r, hr, hV⟩ := small_ball geo B.S_compact hopen hu
  obtain ⟨q, hq, huq, hqv⟩ :=
    realizeS _ pair.2.1 _ pair.2.2 r ⟨hr.1.le, hr.2⟩
  let qv : B.S ×ˢ B.S := ⟨(q, pair.1.2), hq, pair.2.2⟩
  have hqvU : qv.1 ∈ U := hprod ⟨hVW (hV q hq huq), mem_of_mem_nhds hW'⟩
  obtain ⟨σ, hσ, _, h₁, h₂⟩ := hsub hqvU
  have hπ : titsAngle q pair.1.2 = Real.pi := titsAngle_eq_pi_of_geodesicLine hσ h₁ h₂
  linarith [hr.1]

/-! ### Step 5 of [STA26, Prop. 2.9] in angular coordinates -/

/-- A witness in the closed hemisphere of a midpoint lies at its expected
distance from that midpoint. For an interior parameter the short triangle
`x,w,q` has a branch point `m` strictly beyond `x`. Both `w` and `q` then lie
between `y` and `m`, whose distance is strictly less than π. -/
private lemma midpoint_distance (geo : BoundaryGeometry Y) (dim : DimOneLE o)
    {x y w q : GeodesicRay o} {r : ℝ} (hxy : titsAngle x y = Real.pi)
    (hxw : titsAngle x w = Real.pi / 2) (hyw : titsAngle y w = Real.pi / 2)
    (hxq : titsAngle x q = r) (hyq : titsAngle y q = Real.pi - r)
    (hwq : titsAngle w q ≤ Real.pi / 2) :
    titsAngle w q = |r - Real.pi / 2| := by
  rcases le_or_gt r 0 with hr | hr
  · rw [abs_of_nonpos (by linarith [Real.pi_pos])]
    linarith [(geo.angular o x w).2.2 q, titsAngle_nonneg x q]
  rcases le_or_gt Real.pi r with hr' | hr'
  · rw [abs_of_nonneg (by linarith [Real.pi_pos])]
    linarith [(geo.angular o y w).2.2 q, titsAngle_nonneg y q]
  obtain ⟨m, hxwm, hxqm, hwqm⟩ := geo.tripod o dim x w q (by linarith)
  have hxm : 0 < titsAngle x m := by linarith
  have hym : titsAngle y m = Real.pi - titsAngle x m := by
    have h := (geo.angular o y m).2.2 w
    rw [symm m w] at h
    linarith [(geo.angular o x y).2.2 m]
  have h := geo.aligned o y m w q (by linarith)
    (by rw [symm m w]; linarith) (by rw [symm m q]; linarith)
  rwa [show titsAngle y w - titsAngle y q = r - Real.pi / 2 by linarith] at h

/-- Two witnesses in the same hemisphere have the correct separation.
On either half this is short segment alignment. Across the midpoint the
upper bound through `w` agrees with the lower bound from `x`. -/
private lemma separation (geo : BoundaryGeometry Y)
    {x y w a b : GeodesicRay o} {s t : ℝ}
    (hxw : titsAngle x w = Real.pi / 2) (hyw : titsAngle y w = Real.pi / 2)
    (hxa : titsAngle x a = s) (hya : titsAngle y a = Real.pi - s)
    (hwa : titsAngle w a = |s - Real.pi / 2|)
    (hxb : titsAngle x b = t) (hyb : titsAngle y b = Real.pi - t)
    (hwb : titsAngle w b = |t - Real.pi / 2|) :
    titsAngle a b = |s - t| := by
  have hu := (geo.angular o a b).2.2 w
  rw [symm a w, symm b w] at hu
  rcases le_total s (Real.pi / 2) with hs | hs <;>
    rcases le_total t (Real.pi / 2) with ht | ht
  · rw [abs_of_nonpos (sub_nonpos.mpr hs)] at hwa
    rw [abs_of_nonpos (sub_nonpos.mpr ht)] at hwb
    rw [geo.aligned o x w a b (by linarith [Real.pi_pos]) (by linarith) (by linarith), hxa, hxb]
  · rw [abs_of_nonpos (sub_nonpos.mpr hs)] at hwa
    rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hwb
    rw [abs_of_nonpos (sub_nonpos.mpr (hs.trans ht))]
    have hl := (geo.angular o x b).2.2 a
    rw [symm b a] at hl
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hs)] at hwa
    rw [abs_of_nonpos (sub_nonpos.mpr ht)] at hwb
    rw [abs_of_nonneg (sub_nonneg.mpr (ht.trans hs))]
    linarith [(geo.angular o x a).2.2 b]
  · rw [abs_of_nonneg (sub_nonneg.mpr hs)] at hwa
    rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hwb
    rw [geo.aligned o y w a b (by linarith [Real.pi_pos]) (by linarith) (by linarith),
      show titsAngle y a - titsAngle y b = t - s by linarith, abs_sub_comm]

end Rigid

open Rigid

section Arcs

variable [ProperSpace Y]

/-- [STA26, Prop. 2.9] with the central interval retained. Each antipodal
pair in the support admits a single isometric parametrization realizing all
the required support and invariant-set memberships simultaneously. -/
theorem rigid_marked_arcs (hY : IsCAT0 Y) (geo : BoundaryGeometry Y) (dim : DimOneLE o)
    (B : BoundaryLaws (H := H) o) (hnoF : ¬ ContainsFreeSubgroup2 H) :
    ∀ x ∈ B.S, ∀ y ∈ B.S, titsAngle x y = Real.pi →
      ∃ α : ℝ → GeodesicRay o, α 0 = x ∧ α Real.pi = y ∧
        (∀ t ∈ Set.Icc (0 : ℝ) Real.pi, α t ∈ B.S) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
          titsAngle (α s) (α t) = |s - t|) ∧
        ∀ t ∈ Set.Icc (Real.pi - B.thetaM) B.thetaM, α t ∈ B.M := by
  intro x hx y hy hxy
  obtain ⟨hdM, hdS⟩ := B.dense_realized_angles hnoF
  have realS (u) (hu : u ∈ B.S) (v) (hv : v ∈ B.S) (r) (hr : r ∈ Set.Icc (0 : ℝ) Real.pi) :=
    realize B B.S B.S_compact r (hdS r hr) u hu v hv
  obtain ⟨w, hwx, hwy, hS, hM⟩ :=
    midpoint_from_empty_interior hY B.S B.M B.thetaM B.S_compact B.M_compact B.M_sub_S
      (fun u _ v _ q _ => by rw [Rigid.symm q v]; exact (geo.angular o u v).2.2 q)
      B.dense_antipodal_in_S
      (fun u hu v hv r hr => realize B B.M B.M_compact r (hdM r hr) u hu v hv)
      realS (line_loci geo B realS) x y hx hy hxy
  rw [Rigid.symm w x] at hwx
  rw [Rigid.symm w y] at hwy
  have hxw : titsAngle x w = Real.pi / 2 := by linarith [(geo.angular o x y).2.2 w]
  have hyw : titsAngle y w = Real.pi / 2 := by linarith [(geo.angular o x y).2.2 w]
  -- Prefer a witness in M whenever the parameter belongs to the central interval.
  have witness (t : ℝ) : ∃ q : GeodesicRay o, t ∈ Set.Icc (0 : ℝ) Real.pi →
      q ∈ B.S ∧ (t ∈ Set.Icc (Real.pi - B.thetaM) B.thetaM → q ∈ B.M) ∧
      titsAngle x q = t ∧ titsAngle y q = Real.pi - t ∧
      titsAngle w q = |t - Real.pi / 2| := by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) Real.pi
    · have pick : ∃ q ∈ B.S, (t ∈ Set.Icc (Real.pi - B.thetaM) B.thetaM → q ∈ B.M) ∧
          titsAngle x q = t ∧ titsAngle q y = Real.pi - t ∧ titsAngle w q ≤ Real.pi / 2 := by
        by_cases hm : t ∈ Set.Icc (Real.pi - B.thetaM) B.thetaM
        · obtain ⟨q, hq, h⟩ := hM t hm
          exact ⟨q, B.M_sub_S hq, fun _ => hq, h⟩
        · obtain ⟨q, hq, h⟩ := hS t ht
          exact ⟨q, hq, fun h' => (hm h').elim, h⟩
      obtain ⟨q, hq, hqm, hxq, hqy, hwq⟩ := pick
      rw [Rigid.symm q y] at hqy
      exact ⟨q, fun _ => ⟨hq, hqm, hxq, hqy,
        midpoint_distance geo dim hxy hxw hyw hxq hqy hwq⟩⟩
    · exact ⟨x, fun h => (ht h).elim⟩
  obtain ⟨α, hα⟩ := Classical.axiomOfChoice witness
  refine ⟨α, ?_, ?_, fun t ht => (hα t ht).1, ?_, ?_⟩
  · exact (eq_of_le_zero geo (hα 0 ⟨le_rfl, Real.pi_pos.le⟩).2.2.1.le).symm
  · have h := (hα Real.pi ⟨Real.pi_pos.le, le_rfl⟩).2.2.2.1
    exact (eq_of_le_zero geo (show titsAngle y (α Real.pi) ≤ 0 by linarith)).symm
  · intro s hs t ht
    obtain ⟨_, _, hxs, hys, hws⟩ := hα s hs
    obtain ⟨_, _, hxt, hyt, hwt⟩ := hα t ht
    exact separation geo hxw hyw hxs hys hws hxt hyt hwt
  · intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith [ht.1, B.thetaM_le], ht.2.trans B.thetaM_le⟩
    exact (hα t ht').2.1 ht

/-- The arc conclusion on the support alone requires no fixed point exclusion. -/
theorem rigid_arcs (hY : IsCAT0 Y) (geo : BoundaryGeometry Y) (dim : DimOneLE o)
    (B : BoundaryLaws (H := H) o) (hnoF : ¬ ContainsFreeSubgroup2 H) :
    ∀ x ∈ B.S, ∀ y ∈ B.S, titsAngle x y = Real.pi →
      ∃ α : ℝ → GeodesicRay o, α 0 = x ∧ α Real.pi = y ∧
        (∀ t ∈ Set.Icc (0 : ℝ) Real.pi, α t ∈ B.S) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
          titsAngle (α s) (α t) = |s - t| := by
  intro x hx y hy hxy
  obtain ⟨α, h₀, hπ, hS, hd, _⟩ := rigid_marked_arcs hY geo dim B hnoF x hx y hy hxy
  exact ⟨α, h₀, hπ, hS, hd⟩

end Arcs

/-! ### Rigidity of the common angle -/

namespace Rigid

/-- In the half-angle case, every point of M is a midpoint of the *same*
antipodal pair. Each lies in the closed hemisphere of every other. Thus
the circumcenter in [STA26, Lemma 2.5] has radius zero here, and invariance
fixes it directly. -/
private lemma half_angle_fixed (geo : BoundaryGeometry Y) (dim : DimOneLE o)
    (B : BoundaryLaws (H := H) o) {x y : GeodesicRay o}
    (hx : x ∈ B.S) (hy : y ∈ B.S) (hxy : titsAngle x y = Real.pi)
    (hhalf : B.thetaM = Real.pi / 2) : FixesBoundaryPoint H o := by
  have bound (p) (hp : p ∈ B.M) (u) (hu : u ∈ B.S) : titsAngle u p ≤ Real.pi / 2 := by
    have hc : IsClosed {v : GeodesicRay o | titsAngle v p ≤ Real.pi / 2} :=
      (isClosed_titsAngle_le (Real.pi / 2)).preimage (continuous_id.prodMk continuous_const)
    exact hc.closure_subset_iff.mpr (fun _ h => (h.2.trans hhalf).le)
      (B.dense_thetaM_in_S p hp hu)
  have mid (p) (hp : p ∈ B.M) :
      titsAngle x p = Real.pi / 2 ∧ titsAngle y p = Real.pi / 2 := by
    have := (geo.angular o x y).2.2 p
    constructor <;> linarith [bound p hp x hx, bound p hp y hy]
  obtain ⟨w, hw⟩ := B.M_nonempty
  obtain ⟨hxw, hyw⟩ := mid w hw
  have center (q) (hq : q ∈ B.M) : w = q := by
    obtain ⟨hxq, hyq⟩ := mid q hq
    have h := midpoint_distance geo dim hxy hxw hyw hxq (by linarith)
      (bound q hq w (B.M_sub_S hw))
    rw [sub_self, abs_zero] at h
    exact eq_of_le_zero geo h.le
  refine ⟨w, fun g => ?_⟩
  obtain ⟨q, hq, hact⟩ := B.M_inv g w hw
  rw [← center q hq] at hact
  exact hact

/-- A sphere cannot contain the endpoints and midpoint of a short segment
when the triangle formed with its center has perimeter less than 2π.
The branch point would be the midpoint, strictly closer to the center. -/
private lemma no_three (geo : BoundaryGeometry Y) (dim : DimOneLE o)
    {a b c z : GeodesicRay o} {δ θ : ℝ} (hδ : 0 < δ) (hshort : 2 * δ < Real.pi)
    (hper : δ + θ < Real.pi) (hab : titsAngle a b = 2 * δ)
    (hac : titsAngle a c = δ) (hbc : titsAngle b c = δ)
    (hza : titsAngle z a = θ) (hzb : titsAngle z b = θ) (hzc : titsAngle z c = θ) :
    False := by
  rw [symm z a] at hza
  rw [symm z b] at hzb
  obtain ⟨m, hm, hm₁, hm₂⟩ := geo.tripod o dim a b z (by linarith)
  have hcm := geo.aligned o a b c m (by linarith) (by linarith) hm
  rw [show titsAngle a c - titsAngle a m = 0 by linarith, abs_zero] at hcm
  linarith [(geo.angular o z c).2.2 m]

/-- Use three symmetric parameters inside the marked interval. The extra
bound on δ puts the triangle with the common-angle witness below 2π. -/
private lemma no_intermediate (geo : BoundaryGeometry Y) (dim : DimOneLE o)
    (B : BoundaryLaws (H := H) o) (hlo : Real.pi / 2 < B.thetaM) (hhi : B.thetaM < Real.pi)
    (α : ℝ → GeodesicRay o)
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
      titsAngle (α s) (α t) = |s - t|)
    (hm : ∀ t ∈ Set.Icc (Real.pi - B.thetaM) B.thetaM, α t ∈ B.M) : False := by
  let δ := min (B.thetaM - Real.pi / 2) ((Real.pi - B.thetaM) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have h₁ : δ ≤ B.thetaM - Real.pi / 2 := min_le_left _ _
  have h₂ : δ ≤ (Real.pi - B.thetaM) / 2 := min_le_right _ _
  let a := Real.pi / 2 - δ
  let c := Real.pi / 2
  let b := Real.pi / 2 + δ
  have ha : a ∈ Set.Icc (Real.pi - B.thetaM) B.thetaM :=
    ⟨by unfold a; linarith, by unfold a; linarith⟩
  have hb : b ∈ Set.Icc (Real.pi - B.thetaM) B.thetaM :=
    ⟨by unfold b; linarith, by unfold b; linarith⟩
  have hc : c ∈ Set.Icc (Real.pi - B.thetaM) B.thetaM :=
    ⟨by unfold c; linarith, hlo.le⟩
  have sub : Set.Icc (Real.pi - B.thetaM) B.thetaM ⊆ Set.Icc (0 : ℝ) Real.pi :=
    Set.Icc_subset_Icc (sub_nonneg.mpr hhi.le) hhi.le
  obtain ⟨z, _, hza, hzb, hzc⟩ :=
    B.exists_common_thetaM _ _ _ (hm a ha) (hm b hb) (hm c hc)
  refine no_three geo dim hδ (by linarith) (by linarith) ?_ ?_ ?_ hza hzb hzc
  · rw [hd a (sub ha) b (sub hb), abs_of_nonpos (by unfold a b; linarith)]
    unfold a b
    linarith
  · rw [hd a (sub ha) c (sub hc), abs_of_nonpos (by unfold a c; linarith)]
    unfold a c
    linarith
  · rw [hd b (sub hb) c (sub hc), abs_of_nonneg (by unfold b c; linarith)]
    unfold b c
    linarith

end Rigid

variable [ProperSpace Y]

/-- The invariant set coincides with the support and the common angle is π
([STA26, Prop. 2.13]). Three-point constancy suffices for this step. -/
theorem rigid_thetaM (hY : IsCAT0 Y) (geo : BoundaryGeometry Y) (dim : DimOneLE o)
    (B : BoundaryLaws (H := H) o) (hnoF : ¬ ContainsFreeSubgroup2 H)
    (hfix : ¬ FixesBoundaryPoint H o) :
    B.thetaM = Real.pi ∧ B.M = B.S := by
  obtain ⟨u, hu⟩ := B.S_nonempty
  have hd := B.dense_antipodal_in_S (show (u, u) ∈ B.S ×ˢ B.S from ⟨hu, hu⟩)
  obtain ⟨⟨x, y⟩, _, hx, hy, hxy⟩ :=
    mem_closure_iff.mp hd Set.univ isOpen_univ (Set.mem_univ _)
  have hlo : Real.pi / 2 < B.thetaM :=
    lt_of_le_of_ne B.thetaM_ge fun e => hfix (half_angle_fixed geo dim B hx hy hxy e.symm)
  have hθ : B.thetaM = Real.pi := by
    by_contra hne
    obtain ⟨α, _, _, _, hα, hm⟩ := rigid_marked_arcs hY geo dim B hnoF x hx y hy hxy
    exact no_intermediate geo dim B hlo (lt_of_le_of_ne B.thetaM_le hne) α hα hm
  -- At angle π the closed realization condition through M includes r = 0.
  refine ⟨hθ, Set.Subset.antisymm B.M_sub_S ?_⟩
  intro p hp
  have h₀ : (0 : ℝ) ∈ Set.Icc (Real.pi - B.thetaM) B.thetaM := by
    rw [hθ, sub_self]
    exact ⟨le_rfl, Real.pi_pos.le⟩
  obtain ⟨q, hq, hpq, _⟩ :=
    realize B B.M B.M_compact 0 ((B.dense_realized_angles hnoF).1 0 h₀) p hp p hp
  rwa [eq_of_le_zero geo hpq]

/-- For two points, the three-point law already present in `BoundaryLaws`
suffices. No countable intersection input is needed. -/
theorem rigid_antipode (hY : IsCAT0 Y) (geo : BoundaryGeometry Y) (dim : DimOneLE o)
    (B : BoundaryLaws (H := H) o) (hnoF : ¬ ContainsFreeSubgroup2 H)
    (hfix : ¬ FixesBoundaryPoint H o) :
    ∀ x ∈ B.S, ∀ y ∈ B.S,
      ∃ z ∈ B.S, titsAngle x z = Real.pi ∧ titsAngle y z = Real.pi := by
  obtain ⟨hθ, hM⟩ := rigid_thetaM hY geo dim B hnoF hfix
  intro x hx y hy
  rw [← hM] at hx hy
  obtain ⟨z, hz, hxz, hyz, _⟩ := B.exists_common_thetaM x y x hx hy hx
  exact ⟨z, hz, (Rigid.symm x z).trans (hxz.trans hθ), (Rigid.symm y z).trans (hyz.trans hθ)⟩

/-- Common antipodes for arbitrary countable subsets. The only countable
input is [STA26, Lemma 3.4(1)] intersected over points of the invariant set. -/
theorem rigid_countable_antipode (hY : IsCAT0 Y) (geo : BoundaryGeometry Y) (dim : DimOneLE o)
    (B : BoundaryLaws (H := H) o) (hnoF : ¬ ContainsFreeSubgroup2 H)
    (hfix : ¬ FixesBoundaryPoint H o)
    (common : ∀ D : Set (GeodesicRay o), D ⊆ B.M → D.Countable →
      ∃ z ∈ B.S, ∀ x ∈ D, titsAngle x z = B.thetaM) :
    ∀ D : Set (GeodesicRay o), D ⊆ B.S → D.Countable →
      ∃ z ∈ B.S, ∀ x ∈ D, titsAngle x z = Real.pi := by
  obtain ⟨hθ, hM⟩ := rigid_thetaM hY geo dim B hnoF hfix
  rwa [hθ, hM] at common

end StrongTitsCAT0.RankTwo
