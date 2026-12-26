-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Defs
public import StrongTitsCAT0.Proofs.MetricGraph
public import StrongTitsCAT0.Proofs.Rigid
public import StrongTitsCAT0.Proofs.BoundaryConsequences
public import StrongTitsCAT0.Proofs.PiConvergence
public import StrongTitsCAT0.Proofs.Meridians
public import StrongTitsCAT0.Proofs.NoPeriodicSupport
public import StrongTitsCAT0.Proofs.OffCircle
public import StrongTitsCAT0.Proofs.AxisFlats
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# From periodic flats to the free subgroup alternative

The factor and the convex carrier use the same proof after obtaining their
periodicity and dimension estimates. The final geometric inputs are the
metric-current-free half-plane and non-accumulation lemmas of [MCF26, §2.2].
-/

@[expose] public section
namespace StrongTitsCAT0

open CarrierPeriod
namespace RankTwo

variable {Y : Type*} [MetricSpace Y] {o : Y}

private lemma angle_symm (x y : GeodesicRay o) : titsAngle x y = titsAngle y x := by
  unfold titsAngle
  congr 2
  exact congrArg iSup (funext fun t => by rw [dist_comm])

/-- At the furthest point x of an angular ball of radius R < π, any arc
of length π in that ball has the same initial direction. Indeed a short
base of length t from x shares at least its first half with [x,q]. -/
private lemma initial_segment (geo : BoundaryGeometry Y) (dim : DimOneLE o)
    {x q a b : GeodesicRay o} {t R : ℝ}
    (hr : titsAngle x q = R) (hb : titsAngle a q ≤ R)
    (hR : R < Real.pi) (ht : t + R < Real.pi)
    (ha : titsAngle x a = t) (hx : titsAngle x b = t / 2) (hab : titsAngle a b = t / 2) :
    titsAngle x q = titsAngle x b + titsAngle q b := by
  obtain ⟨m, h₁, h₂, h₃⟩ := geo.tripod o dim x a q (by linarith)
  have hxm : t / 2 ≤ titsAngle x m := by linarith
  have hbm := geo.aligned o x a b m (by linarith [titsAngle_nonneg x q])
    (by linarith) h₁
  rw [abs_of_nonpos (by linarith)] at hbm
  have he := (geo.angular o q b).2.2 m
  linarith [(geo.angular o x q).2.2 b]

/-- Both poles lie in the support. We avoid a countable union of null
sets in the argument of [STA26, Lemma 2.16]. A uniform half-length of
overlap allows one common antipode to suffice. -/
theorem pole_mem (geo : BoundaryGeometry Y) (dim : DimOneLE o)
    {S : Set (GeodesicRay o)} (hne : S.Nonempty) (hc : IsCompact S)
    (ant : ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, titsAngle x z = Real.pi ∧ titsAngle y z = Real.pi)
    (arcs : ∀ x ∈ S, ∀ y ∈ S, titsAngle x y = Real.pi →
      ∃ α : ℝ → GeodesicRay o, α 0 = x ∧ α Real.pi = y ∧
        (∀ t ∈ Set.Icc (0 : ℝ) Real.pi, α t ∈ S) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, titsAngle (α s) (α t) = |s-t|)
    {p q : GeodesicRay o} (hpq : titsAngle p q = Real.pi)
    (collapse : ∀ x ∈ S, ∃ y ∈ S, titsAngle p y + titsAngle q x ≤ Real.pi) : p ∈ S := by
  have hsc : LowerSemicontinuous (fun x => titsAngle p x) :=
    lowerSemicontinuous_iff_isClosed_preimage.mpr fun r =>
      (isClosed_titsAngle_le r).preimage (continuous_const.prodMk continuous_id)
  obtain ⟨x, hx, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne hc (hsc.lowerSemicontinuousOn S)
  by_contra hp
  have hp0 := (geo.angular o p x).1 (fun e => hp (e.symm ▸ hx))
  let R := Real.pi - titsAngle p x
  have hR : R < Real.pi := sub_lt_self _ hp0
  have hr0 : 0 ≤ R := sub_nonneg.mpr (geo.angular o p x).2.1
  have hb (a) (ha : a ∈ S) : titsAngle a q ≤ R := by
    obtain ⟨y, hy, h⟩ := collapse a ha
    have hle : titsAngle p x ≤ titsAngle p y := hmin hy
    rw [angle_symm]
    unfold R
    linarith
  have hr : titsAngle x q = R := by
    refine le_antisymm (hb x hx) ?_
    rw [angle_symm]
    unfold R
    linarith [(geo.angular o p q).2.2 x]
  let t := (Real.pi - R) / 2
  have ht0 : 0 < t := half_pos (sub_pos.mpr hR)
  have ht : t + R < Real.pi := by unfold t; linarith
  have htI : t ∈ Set.Icc (0 : ℝ) Real.pi := ⟨ht0.le, by linarith⟩
  have huI : t / 2 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨(half_pos ht0).le, by linarith⟩
  have common (z) (hz : z ∈ S) (hxz : titsAngle x z = Real.pi) :
      ∃ b ∈ S, titsAngle x b = t / 2 ∧ titsAngle x q = titsAngle x b + titsAngle q b ∧
        titsAngle b z = Real.pi - t / 2 := by
    obtain ⟨α, h0, hπ, hS, hd⟩ := arcs x hx z hz hxz
    have ini (s) (hs : s ∈ Set.Icc (0 : ℝ) Real.pi) : titsAngle x (α s) = s := by
      rw [← h0, hd _ (Set.left_mem_Icc.mpr Real.pi_pos.le) _ hs, zero_sub, abs_neg,
        abs_of_nonneg hs.1]
    refine ⟨α (t / 2), hS _ huI, ini _ huI, ?_, ?_⟩
    · apply initial_segment geo dim hr (hb _ (hS _ htI)) hR ht (ini _ htI) (ini _ huI)
      rw [hd _ htI _ huI, abs_of_nonneg (by linarith)]
      ring
    · rw [← hπ, hd _ huI _ (Set.right_mem_Icc.mpr Real.pi_pos.le), abs_of_nonpos (by linarith)]
      ring
  obtain ⟨z, hz, hxz, _⟩ := ant x hx x hx
  obtain ⟨b, hbS, hxb, hbet, _⟩ := common z hz hxz
  obtain ⟨w, hw, hxw, hbw⟩ := ant x hx b hbS
  obtain ⟨d, _, hxd, hdet, hdw⟩ := common w hw hxw
  have hbd := geo.aligned o x q b d (hr.trans_lt hR) hbet hdet
  rw [hxb, hxd, sub_self, abs_zero] at hbd
  have he : b = d := by
    by_contra hne'
    exact ((geo.angular o b d).1 hne').ne' hbd
  rw [he] at hbw
  linarith

/-- In a one-dimensional Tits boundary, distinct equatorial directions to
the same pair of poles are antipodal. The midpoint of a short base would
give a path between the two poles of length strictly less than π. -/
theorem equator_discrete (geo : BoundaryGeometry Y) (dim : DimOneLE o)
    {p q : GeodesicRay o} (hpq : titsAngle p q = Real.pi) :
    ∀ x ∈ Equator p q, ∀ y ∈ Equator p q, x ≠ y → titsAngle x y = Real.pi := by
  rintro x ⟨hpx, hqx⟩ y ⟨hpy, hqy⟩ hxy
  obtain ⟨hpos, hle, _⟩ := geo.angular o x y
  by_contra hne
  have hlt := lt_of_le_of_ne hle hne
  rw [angle_symm p x] at hpx
  rw [angle_symm q x] at hqx
  rw [angle_symm p y] at hpy
  rw [angle_symm q y] at hqy
  obtain ⟨m, hm, hmp, hmp'⟩ := geo.tripod o dim x y p (by linarith)
  obtain ⟨n, hn, hnq, hnq'⟩ := geo.tripod o dim x y q (by linarith)
  have he := geo.aligned o x y m n hlt hm hn
  rw [show titsAngle x m = titsAngle x n by linarith, sub_self, abs_zero] at he
  have eq : m = n := by
    by_contra h
    exact ((geo.angular o m n).1 h).ne' he
  subst n
  linarith [(geo.angular o p q).2.2 m, hpos hxy]

/-- Common final argument of Lemma 3.3 and Theorem 1.4.
The factor receives its translating element from a different argument
than the carrier. No discreteness is needed on the space Y. -/
theorem free_of_axis {H : Type*} [Group H] [MulAction H Y]
    (geo : BoundaryGeometry Y) (dyn : SupportInput H Y)
    (dim : DimOneLE o) (bound : ∃ Λ : ℝ, 0 ≤ Λ ∧ ParallelBound Y Λ)
    (period : ∀ D : HalfPlane → Y, Isometry D → Periodic D → (branchDirections D).Finite)
    (hfg : Group.FG H)
    (iso : ∀ h : H, Isometry (fun x : Y => h • x))
    (μ : FinSuppProb H) (hs : μ.IsSymmetric) (hg : μ.IsGenerating)
    (hp : HasPositiveDrift H Y μ o) (hn : ¬ FixesBoundaryPoint H o)
    (hyp : ∃ g : H, IsHyperbolicIsometry (fun y : Y => g • y)) :
    ContainsFreeSubgroup2 H := by
  by_contra hno
  obtain ⟨g, _, c, τ, hline, hτ, htr⟩ := hyp
  let u : Y ≃ᵢ Y :=
    { toFun := fun x => g • x
      invFun := fun x => g⁻¹ • x
      left_inv := fun x => inv_smul_smul g x
      right_inv := fun x => smul_inv_smul g x
      isometry_toFun := iso g }
  have hu : Translates u c := ⟨hline, τ, hτ, htr⟩
  obtain ⟨p, q, ends, hpq⟩ := geo.ends o c hline
  let _ := geo.proper
  have hY := geo.cat
  obtain ⟨law⟩ := dyn.walk hY iso o μ hfg hs hg hp hno
  let B := law.toBoundaryLaws
  have common := law.exists_common_thetaM_countable
  have arcs := rigid_arcs hY geo dim B hno
  have ant := rigid_antipode hY geo dim B hno hn
  have many := rigid_countable_antipode hY geo dim B hno hn common
  have hpS := pole_mem geo dim B.S_nonempty B.S_compact ant arcs hpq
    (forward_limit dyn.pi_convergence hY iso B g c hu ends)
  obtain ⟨hr, hr'⟩ := reverse_axis g c hu ends
  have hqS := pole_mem geo dim B.S_nonempty B.S_compact ant arcs ((angle_symm q p).trans hpq)
    (forward_limit dyn.pi_convergence hY iso B g⁻¹ _ hr hr')
  -- The translate of this meridian cannot have the same midpoint.
  obtain ⟨α, ha₀, haπ, haS, haα⟩ := arcs p hpS q hqS hpq
  let γ : Meridian B.S p q := ⟨α, ha₀, haπ, haS, haα⟩
  obtain ⟨δ, hδ⟩ := Meridian.translate hY iso g
    (Meridian.fixed_ends g (iso g) hu ends) γ (B.S_inv g)
  have hne : γ.middle ≠ δ.middle := by
    intro he
    rw [← he] at hδ
    obtain ⟨D, hD, hper, hsub⟩ :=
      periodic_halfPlane_of_fixed_equator (AxisFlatInputs.proved Y) hY hu ends hpq γ.equatorial hδ
    exact no_periodic_support hY o geo B.S arcs many D hD (period D hD hper)
      (hsub.trans (γ.subset geo))
  -- The distinct equatorial directions span a flat with boundary in the support.
  have disc := equator_discrete geo dim hpq
  obtain ⟨a, F, ha, hF, hσ⟩ := along_plane_of_discrete_equator (AxisFlatInputs.proved Y) hY hu ends hpq
    γ.equatorial δ.equatorial hne disc
  let σ := ideal o (Set.range F)
  have hsub : σ ⊆ B.S := by
    unfold σ
    rw [hσ]
    exact Set.union_subset (γ.subset geo) (δ.subset geo)
  have mer (A : Meridian B.S p q) : Lune p q A.middle = A.α '' Set.Icc (0 : ℝ) Real.pi := by
    apply Set.Subset.antisymm
    · exact fun _ hx => A.parameter geo hx
    · rintro _ ⟨t, ht, rfl⟩
      exact A.in_lune t ht
  have hsigma : σ = γ.α '' Set.Icc (0 : ℝ) Real.pi ∪ δ.α '' Set.Icc (0 : ℝ) Real.pi := by
    rw [← mer γ, ← mer δ]
    exact hσ
  obtain ⟨hcl, hcv⟩ := closed_convex_of_semicircles geo dim hsigma
    (γ.left.trans δ.left.symm) (γ.right.trans δ.right.symm) γ.metric δ.metric
  obtain ⟨ζ, hζ, hζall⟩ := Meridian.antipode_union geo γ δ many
  have hanti : ∀ x ∈ σ, titsAngle x ζ = Real.pi := by
    unfold σ
    rwa [hσ]
  -- Construct all the off-circle arcs before invoking the two geometric lemmas.
  obtain ⟨ξ, η, hpair, ht⟩ := Meridian.approaching_poles geo dim γ δ
    (disc _ γ.equatorial _ δ.equatorial hne)
  apply geo.nonaccumulation o u c hu p q ends a ha bound (fun n => titsAngle p (ξ n)) _ ht
  intro n
  obtain ⟨hx, hy, hxy, hβ, hβ'⟩ := hpair n
  have hxσ : ξ n ∈ σ := by unfold σ; rw [hσ]; exact Or.inl hx
  have hyσ : η n ∈ σ := by unfold σ; rw [hσ]; exact Or.inr hy
  have happ := approaches_of_arcs geo dim hsub hxσ hyσ hxy arcs hζ hanti hcl hcv
    (fun x y _ h => shortTitsGeodesics hY o x y h)
  exact ⟨hβ, hβ', geo.extract o dim u c hu p q ends a F ha hF _ _ happ hβ hβ'⟩

end RankTwo
end StrongTitsCAT0
