-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.OfFn
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Index
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Core Definitions (Strong Tits Alternative for 4-Manifolds and Higher-Rank CAT(0) Groups)

All definitions and external cited hypotheses appearing in the compared theorem statements
live in this single file so that `RegistryChallenge.lean` and the proof library share
identical elaborations. Every definition uses real Mathlib objects with zero custom axioms.
-/

@[expose] public section

namespace StrongTitsCAT0

open scoped BoundedContinuousFunction

/-! ### Section 1: Core CAT(0), Geometric Actions, Amenability, and the Strong Tits Alternative -/

/-- A geodesic segment from `x` to `y` in a metric space `X`, parametrized proportionally
to arclength on `[0, 1]`. -/
def IsGeodesicSegment {X : Type*} [MetricSpace X] (x y : X) (γ : ℝ → X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = |s - t| * dist x y

/-- A unit-speed geodesic segment from `x` to `y` on `[0, d(x, y)]`. -/
def IsUnitGeodesic {X : Type*} [MetricSpace X] (x y : X) (γ : ℝ → X) : Prop :=
  γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Set.Icc (0 : ℝ) (dist x y), ∀ t ∈ Set.Icc (0 : ℝ) (dist x y),
      dist (γ s) (γ t) = |s - t|

/-- A unit-speed bi-infinite geodesic line `σ : ℝ → X`. -/
def IsGeodesicLine {X : Type*} [MetricSpace X] (σ : ℝ → X) : Prop :=
  ∀ s t : ℝ, dist (σ s) (σ t) = |s - t|

/-- A metric space `X` is CAT(0) if every pair of points is joined by a geodesic segment
and every geodesic triangle satisfies the Euclidean comparison inequality. -/
def IsCAT0 (X : Type*) [MetricSpace X] : Prop :=
  (∀ x y : X, ∃ γ : ℝ → X, IsGeodesicSegment x y γ) ∧
  ∀ (x y z : X) (γ η : ℝ → X), IsGeodesicSegment x y γ → IsGeodesicSegment x z η →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      dist (γ t) (η u) ^ 2 ≤
        (t ^ 2 - t * u) * dist x y ^ 2 +
        (u ^ 2 - t * u) * dist x z ^ 2 + t * u * dist y z ^ 2

/-- A subset `W ⊆ X` is closed and geodesically convex in `X`. -/
def IsClosedConvex {X : Type*} [MetricSpace X] (W : Set X) : Prop :=
  IsClosed W ∧
  ∀ x ∈ W, ∀ y ∈ W, ∀ γ : ℝ → X, IsGeodesicSegment x y γ →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ W

/-- A `d`-flat in `X` is an isometric embedding `f : ℝ^d → X`. -/
def IsFlat {X : Type*} [MetricSpace X] (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → X) : Prop :=
  Isometry f

/-- `X` has flat rank at most `n` if every isometrically embedded Euclidean flat in `X`
has dimension at most `n`. -/
def HasFlatRankLE (X : Type*) [MetricSpace X] (n : ℕ) : Prop :=
  ∀ d : ℕ, ∀ f : EuclideanSpace ℝ (Fin d) → X, IsFlat d f → d ≤ n

/-- A group `Γ` acts geometrically on `X` if `X` is CAT(0) and the action is by isometries,
properly discontinuous, and cocompact. -/
def IsGeometricAction (Γ X : Type*) [Group Γ] [MetricSpace X] [MulAction Γ X] : Prop :=
  IsCAT0 X ∧
  (∀ g : Γ, Isometry (fun x : X => g • x)) ∧
  (∀ K : Set X, IsCompact K → {g : Γ | ((fun x : X => g • x) '' K ∩ K).Nonempty}.Finite) ∧
  ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : Γ, ∃ k ∈ K, g • k = x

/-- An isometry `g : X → X` is elliptic if it fixes a point of `X`. -/
def IsEllipticIsometry {X : Type*} [MetricSpace X] (g : X → X) : Prop :=
  Isometry g ∧ ∃ x : X, g x = x

/-- An isometry `g : X → X` is hyperbolic if it translates a geodesic line by some `τ > 0`. -/
def IsHyperbolicIsometry {X : Type*} [MetricSpace X] (g : X → X) : Prop :=
  Isometry g ∧ ∃ (σ : ℝ → X) (τ : ℝ), IsGeodesicLine σ ∧ 0 < τ ∧ ∀ t : ℝ, g (σ t) = σ (t + τ)

/-- An isometry `g : X → X` is semisimple if it is elliptic or hyperbolic. -/
def IsSemisimpleIsometry {X : Type*} [MetricSpace X] (g : X → X) : Prop :=
  IsEllipticIsometry g ∨ IsHyperbolicIsometry g

/-- The translation length `τ(g) = inf_{x ∈ X} d(x, g x)` of an isometry on a nonempty space. -/
noncomputable def translationLength {X : Type*} [MetricSpace X] [Nonempty X] (g : X → X) : ℝ :=
  ⨅ x : X, dist x (g x)

/-- The minimal displacement set `Min(A) = {x ∈ X | ∀ a ∈ A, d(x, a • x) = τ(a)}`. -/
def MinSet {Γ X : Type*} [Group Γ] [MetricSpace X] [Nonempty X] [MulAction Γ X]
    (A : Subgroup Γ) : Set X :=
  {x : X | ∀ a : A, dist x (a.1 • x) = translationLength (fun y : X => a.1 • y)}

/-- A group `G` is virtually abelian if it contains a commutative subgroup of finite index. -/
def IsVirtuallyAbelian (G : Type*) [Group G] : Prop :=
  ∃ A : Subgroup G, (∀ x y : A, x * y = y * x) ∧ A.FiniteIndex

/-- A group `G` contains a nonabelian free subgroup `F₂`. -/
def ContainsFreeSubgroup2 (G : Type*) [Group G] : Prop :=
  ∃ f : FreeGroup (Fin 2) →* G, Function.Injective f

/-- A group `G` satisfies the strong Tits alternative if every subgroup `H ≤ G` is
virtually abelian or contains `F₂`. -/
def SatisfiesSTA (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H

/-- Left translation of a bounded complex-valued function on a discrete group `G`. -/
noncomputable def leftTranslateDisc {G : Type*} [Group G] (g : G)
    (f : @BoundedContinuousFunction G ℂ ⊥ _) :
    @BoundedContinuousFunction G ℂ ⊥ _ :=
  letI : TopologicalSpace G := ⊥
  f.compContinuous ⟨fun x => g⁻¹ * x, continuous_bot⟩

/-- A discrete group `G` is amenable if there exists a positive normalized left-invariant
complex linear mean on bounded functions `G →ᵇ ℂ`. -/
def IsAmenableGroup (G : Type*) [Group G] : Prop :=
  letI : TopologicalSpace G := ⊥
  ∃ m : (G →ᵇ ℂ) →ₗ[ℂ] ℂ,
    m (BoundedContinuousFunction.const G 1) = 1 ∧
    (∀ f : G →ᵇ ℂ, (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
      0 ≤ (m f).re ∧ (m f).im = 0) ∧
    ∀ (g : G) (f : G →ᵇ ℂ), m (leftTranslateDisc g f) = m f

/-- Published input (Adams–Ballmann 1998, Cor. B; Caprace 2009, Cor. 1.4 / arXiv Cor. 1.3):
every amenable subgroup of a group acting geometrically on a nonempty proper CAT(0) space
is virtually abelian. -/
def AdamsBallmannCaprace (Γ X : Type*) [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (_hact : IsGeometricAction Γ X) : Prop :=
  ∀ H : Subgroup Γ, IsAmenableGroup H → IsVirtuallyAbelian H

/-! ### Section 2: Random Walks, Visual Boundary, and Tits Geometry -/

/-- A finitely supported probability distribution on a group `G`. -/
structure FinSuppProb (G : Type*) where
  supp : Finset G
  weight : G → ℝ
  nonneg : ∀ g, 0 ≤ weight g
  support_subset : ∀ g, g ∉ supp → weight g = 0
  sum_eq_one : ∑ g ∈ supp, weight g = 1

/-- Symmetry `μ(g⁻¹) = μ(g)` of a finitely supported probability measure on `G`. -/
def FinSuppProb.IsSymmetric {G : Type*} [Group G] (μ : FinSuppProb G) : Prop :=
  ∀ g : G, μ.weight g⁻¹ = μ.weight g

/-- `μ` is generating if `Subgroup.closure {g | 0 < μ.weight g} = ⊤`. -/
def FinSuppProb.IsGenerating {G : Type*} [Group G] (μ : FinSuppProb G) : Prop :=
  Subgroup.closure {g : G | 0 < μ.weight g} = ⊤

/-- The product `v 0 * ... * v (n - 1)` of an `n`-step walk in `G`. -/
def walkProd {G : Type*} [Group G] {n : ℕ} (v : Fin n → G) : G :=
  (List.ofFn v).prod

/-- Product weight of an `n`-step path in `μ.supp`. -/
def pathWeight {G : Type*} (μ : FinSuppProb G) {n : ℕ} (v : Fin n → μ.supp) : ℝ :=
  ∏ i : Fin n, μ.weight (v i).1

/-- Expected displacement `𝔼[d(o, w_n • o)]` of the `n`-step random walk driven by `μ`. -/
noncomputable def walkExpectedDist {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (μ : FinSuppProb G) (o : X) (n : ℕ) : ℝ :=
  ∑ v : Fin n → μ.supp, pathWeight μ v * dist o ((walkProd (fun i => (v i).1)) • o)

/-- The random walk `(G, μ)` has strictly positive linear drift on `(X, o)`. -/
def HasPositiveDrift (G X : Type*) [Group G] [MetricSpace X] [MulAction G X]
    (μ : FinSuppProb G) (o : X) : Prop :=
  ∃ ℓ : ℝ, 0 < ℓ ∧
    Filter.Tendsto (fun n : ℕ => walkExpectedDist μ o n / (n : ℝ)) Filter.atTop (nhds ℓ)

/-- A unit-speed geodesic ray in `X` starting at basepoint `o`. -/
@[ext]
structure GeodesicRay {X : Type*} [MetricSpace X] (o : X) where
  toFun : NNReal → X
  map_zero' : toFun 0 = o
  dist_eq : ∀ s t : NNReal, dist (toFun s) (toFun t) = |(s : ℝ) - (t : ℝ)|

instance {X : Type*} [MetricSpace X] {o : X} : CoeFun (GeodesicRay o) (fun _ => NNReal → X) where
  coe := GeodesicRay.toFun

/-- Every unit-speed geodesic ray is continuous (1-Lipschitz). -/
def GeodesicRay.toContinuousMap {X : Type*} [MetricSpace X] {o : X} (ξ : GeodesicRay o) :
    C(NNReal, X) :=
  ⟨ξ.toFun, (LipschitzWith.of_dist_le_mul (K := 1) fun s t => by
    rw [ξ.dist_eq, NNReal.coe_one, one_mul, NNReal.dist_eq]).continuous⟩

/-- The cone topology on `∂X` (rays from `o`), induced from the compact-open topology. -/
instance {X : Type*} [MetricSpace X] {o : X} : TopologicalSpace (GeodesicRay o) :=
  TopologicalSpace.induced GeodesicRay.toContinuousMap inferInstance

/-- The Tits angle `∠_T(ξ, η) ∈ [0, π]` between two geodesic rays starting at `o`. -/
noncomputable def titsAngle {X : Type*} [MetricSpace X] {o : X}
    (ξ η : GeodesicRay o) : ℝ :=
  2 * Real.arcsin (⨆ t : Set.Ioi (0 : ℝ),
    dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1))

/-- `g` fixes the boundary point represented by ray `ξ` (i.e., `g • ξ` is asymptotic to `ξ`). -/
def BoundaryFixes {G X : Type*} [Group G] [MetricSpace X] [MulAction G X] {o : X}
    (g : G) (ξ : GeodesicRay o) : Prop :=
  ∃ C : ℝ, ∀ t : NNReal, dist (ξ t) (g • ξ t) ≤ C

/-- `G` fixes a point of `∂X`. -/
def FixesBoundaryPoint (G : Type*) {X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (o : X) : Prop :=
  ∃ ξ : GeodesicRay o, ∀ g : G, BoundaryFixes g ξ

/-- `H` admits a nonempty finite orbit in `∂X` (up to asymptoticity of rays). -/
def HasFiniteBoundaryOrbit (H : Type*) {X : Type*} [Group H] [MetricSpace X] [MulAction H X]
    (o : X) : Prop :=
  ∃ F : Finset (GeodesicRay o), F.Nonempty ∧
    ∀ (h : H) (ξ : GeodesicRay o), ξ ∈ F →
      ∃ η ∈ F, ∃ C : ℝ, ∀ t : NNReal, dist (η t) (h • ξ t) ≤ C

/-! ### Section 3: Simplicial Tree Actions (Proposition 4.4) -/

/-- `Γ` acts by simplicial automorphisms on a simplicial tree `(V, T)` (not assumed locally finite). -/
def IsSimplicialTreeAction (Γ V : Type*) [Group Γ] (T : SimpleGraph V) [MulAction Γ V] : Prop :=
  T.IsTree ∧ ∀ (g : Γ) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v

/-! ### Section 4: Complete CAT(1) Metric Graphs (Section 2 & Theorem 2.4) -/

/-- A complete CAT(1) metric-graph structure `(C, d)` with a marked vertex set `vertices`
and open vertex-free geodesic subarcs:
- `C` is complete and a length space (every pair of points is joined by continuous
  `ε`-almost-shortest paths), with unique unit-speed geodesics between points at distance `< π`,
- no geodesic triangle of perimeter `< 2π` encloses a nondegenerate simple cycle
  ([BH99, Prop. II.1.4]),
- distinct points of the supplied marked vertex set `vertices : Set C` are separated by at
  least `alphaMin > 0` (`vertices_sep`),
- open-arc condition (`open_edge`): every geodesic subarc `p((0, len))` of length
  `0 < len < π/2` disjoint from `vertices` is open in `C`.
Note: `vertices_sep` constrains only the supplied marked set `vertices`, and `open_edge`
does not by itself force degree-one endpoints (which never lie in the interior of a geodesic
arc) to belong to `vertices`. The boundary-entry distance formula
`dist ζ (p t) = min (dist ζ (p 0) + t) (dist ζ (p len) + len - t)` is proved from
`is_length_space` and `open_edge` in `StrongTitsCAT0.Proofs.MetricGraph`. -/
structure CompleteCAT1MetricGraph (C : Type*) [MetricSpace C] where
  complete : CompleteSpace C
  is_length_space : ∀ (x y : C) (ε : ℝ), 0 < ε →
    ∃ α : ℝ → C, ContinuousOn α (Set.Icc (0 : ℝ) 1) ∧ α 0 = x ∧ α 1 = y ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, dist x (α s) + dist (α s) y ≤ dist x y + ε
  unique_geod : ∀ x y : C, dist x y < Real.pi →
    (∃ γ : ℝ → C, IsUnitGeodesic x y γ) ∧
    ∀ γ₁ γ₂ : ℝ → C, IsUnitGeodesic x y γ₁ → IsUnitGeodesic x y γ₂ →
      ∀ t ∈ Set.Icc (0 : ℝ) (dist x y), γ₁ t = γ₂ t
  no_short_cycle : ∀ (a b c : C) (γ_ab γ_bc γ_ca : ℝ → C),
    IsUnitGeodesic a b γ_ab → IsUnitGeodesic b c γ_bc → IsUnitGeodesic c a γ_ca →
    dist a b + dist b c + dist c a < 2 * Real.pi →
    ∀ s₁ ∈ Set.Icc (0 : ℝ) (dist a b), ∀ s₂ ∈ Set.Icc (0 : ℝ) (dist b c),
    ∀ s₃ ∈ Set.Icc (0 : ℝ) (dist c a),
      s₁ ≤ dist c a → s₂ ≤ dist a b → s₃ ≤ dist b c →
      γ_ab s₁ = γ_ca (dist c a - s₁) →
      γ_bc s₂ = γ_ab (dist a b - s₂) →
      γ_ca s₃ = γ_bc (dist b c - s₃) →
      (∀ t ∈ Set.Ioc s₁ (dist a b), γ_ab t ∉ γ_ca '' Set.Icc (0 : ℝ) (dist c a)) →
      (∀ t ∈ Set.Ioc s₂ (dist b c), γ_bc t ∉ γ_ab '' Set.Icc (0 : ℝ) (dist a b)) →
      (∀ t ∈ Set.Ioc s₃ (dist c a), γ_ca t ∉ γ_bc '' Set.Icc (0 : ℝ) (dist b c)) →
      γ_ab s₁ = γ_bc s₂
  alphaMin : ℝ
  alphaMin_pos : 0 < alphaMin
  vertices : Set C
  vertices_sep : ∀ u ∈ vertices, ∀ v ∈ vertices, u ≠ v → alphaMin ≤ dist u v
  open_edge : ∀ (p : ℝ → C) (len : ℝ),
    0 < len → len < Real.pi / 2 →
    (∀ s ∈ Set.Icc (0 : ℝ) len, ∀ t ∈ Set.Icc (0 : ℝ) len, dist (p s) (p t) = |s - t|) →
    (∀ t ∈ Set.Ioo (0 : ℝ) len, p t ∉ vertices) →
    IsOpen (p '' Set.Ioo (0 : ℝ) len)

/-- Supplied boundary-data package for `theorem_2_4` on `(Y, o, H, μ)` (motivated by the
companion-paper `[STA26]` Zenodo `25542041` random-walk hitting-measure properties in
Section 3.1, Lemma 3.4, Proposition 3.5, and Lemma 2.2):
- a connected Tits component `C ↪ ∂Y`,
- nonempty cone-compact `H`-invariant subsets `M ⊆ S ⊆ ∂Y` with `S` meeting `C` (note: `M`
  is only assumed to be a nonempty cone-compact `H`-invariant subset of `S` satisfying the
  listed angle properties; dynamical minimality of `M` is not assumed in the record),
- generic antipodality (`dense_antipodal_in_S`), constancy angle `θ_M ∈ [π/2, π]` on `M`
  (`exists_common_thetaM`, `dense_thetaM_in_S`), and cone-dense realized angles on `S × S`
  (`dense_realized_angles`).
Note: the `_μ` parameter is unused and no field identifies `S` as the support of a hitting
measure of `μ`; applying `theorem_2_4` to an actual random walk's hitting measure requires
showing externally that its support satisfies these boundary-data conditions.
Single-component containment `S ⊆ C`, `diam_T(S) = π` (Lemma 2.1), Lemma 2.2, all 5 steps of
Proposition 2.3 (including Busemann sublevel midpoint extraction in arbitrary flat rank), the
metric-graph boundary-entry formula, and Theorem 2.4 are proved directly in Lean in
`StrongTitsCAT0.Proofs.MetricGraph`. -/
structure MetricGraphBoundaryInput {Y C H : Type*} [MetricSpace Y] [ProperSpace Y]
    [MetricSpace C] [Group H] [MulAction H Y] [MulAction H C]
    (o : Y) (_μ : FinSuppProb H) where
  embed : C → GeodesicRay o
  embed_inj : Function.Injective embed
  embed_cont : Continuous embed
  /-- Equivariance of the boundary inclusion `C ↪ ∂Y` up to asymptoticity of rays. -/
  embed_equivar : ∀ (h : H) (x : C), ∃ B : ℝ, ∀ t : NNReal, dist (embed (h • x) t) (h • embed x t) ≤ B
  /-- `C` is a connected component of `∂_T Y`: any ray at Tits angle `< π` from `C` lies in `C`. -/
  component_closed : ∀ (x : C) (ξ : GeodesicRay o),
    titsAngle (embed x) ξ < Real.pi → ξ ∈ Set.range embed
  tits_eq_angle_of_lt_pi : ∀ x y : C, titsAngle (embed x) (embed y) < Real.pi →
    dist x y = titsAngle (embed x) (embed y)
  angle_le_tits : ∀ x y : C, titsAngle (embed x) (embed y) ≤ dist x y
  S : Set (GeodesicRay o)
  M : Set (GeodesicRay o)
  S_nonempty : S.Nonempty
  M_nonempty : M.Nonempty
  M_sub_S : M ⊆ S
  S_compact : IsCompact S
  M_compact : IsCompact M
  S_inv : ∀ (h : H) (ξ : GeodesicRay o), ξ ∈ S →
    ∃ η ∈ S, ∃ B : ℝ, ∀ t : NNReal, dist (η t) (h • ξ t) ≤ B
  M_inv : ∀ (h : H) (ξ : GeodesicRay o), ξ ∈ M →
    ∃ η ∈ M, ∃ B : ℝ, ∀ t : NNReal, dist (η t) (h • ξ t) ≤ B
  /-- The supplied boundary set `S` meets the Tits component `C` (Lemma 2.1(2) then proves `S ⊆ C`). -/
  meets_C : ∃ p₀ ∈ S, p₀ ∈ Set.range embed
  thetaM : ℝ
  thetaM_ge : Real.pi / 2 ≤ thetaM
  thetaM_le : thetaM ≤ Real.pi
  /-- Generic antipodality (R1, `[STA26, Sec. 3.1]`): antipodal pairs are cone-dense in `S × S`. -/
  dense_antipodal_in_S :
    S ×ˢ S ⊆ closure {p : GeodesicRay o × GeodesicRay o |
      p.1 ∈ S ∧ p.2 ∈ S ∧ titsAngle p.1 p.2 = Real.pi}
  /-- `[STA26, Lem. 3.4(1)]`: for any three points `p₁, p₂, p₃ ∈ M`, intersecting three
  full-`ν`-measure sets produces `ζ ∈ S` at angle `θ_M` from all three; and for any `p ∈ M`,
  `{ζ ∈ S | ∠_T(ζ, p) = θ_M}` is cone-dense in `S` (`[STA26, Lem. 3.4(2)]`). -/
  exists_common_thetaM : ∀ (p₁ p₂ p₃ : GeodesicRay o), p₁ ∈ M → p₂ ∈ M → p₃ ∈ M →
    ∃ ζ ∈ S, titsAngle ζ p₁ = thetaM ∧ titsAngle ζ p₂ = thetaM ∧ titsAngle ζ p₃ = thetaM
  dense_thetaM_in_S : ∀ p ∈ M,
    S ⊆ closure {ζ : GeodesicRay o | ζ ∈ S ∧ titsAngle ζ p = thetaM}
  /-- `[STA26, Prop. 3.5, Lem. 3.4(2), Lem. 2.2]`: when `F₂ ≰ H`, the full-`ν × ν`-measure sets
  of pairs in `S × S` realizing `r ∈ [π - θ_M, θ_M]` via `M` (resp. `r ∈ [0, π]` via `S`) are
  cone-dense in `S × S`. -/
  dense_realized_angles : ¬ ContainsFreeSubgroup2 H →
    (∀ r ∈ Set.Icc (Real.pi - thetaM) thetaM,
      S ×ˢ S ⊆ closure
        {p : GeodesicRay o × GeodesicRay o | p.1 ∈ S ∧ p.2 ∈ S ∧
          ∃ q ∈ M, titsAngle p.1 q ≤ r ∧ titsAngle q p.2 ≤ Real.pi - r}) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) Real.pi,
      S ×ˢ S ⊆ closure
        {p : GeodesicRay o × GeodesicRay o | p.1 ∈ S ∧ p.2 ∈ S ∧
          ∃ q ∈ S, titsAngle p.1 q ≤ r ∧ titsAngle q p.2 ≤ Real.pi - r})

/-! ### Section 5: Thick Spherical Buildings and Minimal Product Splittings (Theorem 1.2 / 3.1) -/

/-- Unit sphere `S^{d-1} ⊂ ℝ^d`. -/
abbrev SphereVec (d : ℕ) := {v : EuclideanSpace ℝ (Fin d) // ‖v‖ = 1}

/-- Spherical angle distance `arccos ⟪u, v⟫` on `S^{d-1}`. -/
noncomputable def sphereDist {d : ℕ} (u v : SphereVec d) : ℝ :=
  Real.arccos (inner ℝ u.1 v.1)

/-- Action of `w ∈ O(ℝ^d)` on `S^{d-1}`. -/
def applyOrth {d : ℕ} (w : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (u : SphereVec d) : SphereVec d :=
  ⟨w u.1, by simpa using u.2⟩

/-- Orthogonal reflection across the hyperplane orthogonal to `α ≠ 0`. -/
def IsOrthoReflection {d : ℕ}
    (r : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ α : EuclideanSpace ℝ (Fin d), α ≠ 0 ∧
    ∀ v, r v = v - (2 * inner ℝ v α / ‖α‖ ^ 2) • α

/-- Nonzero wall normal of a reflection group `W ≤ O(ℝ^d)`. -/
def IsWallNormal {d : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (α : EuclideanSpace ℝ (Fin d)) : Prop :=
  α ≠ 0 ∧ ∃ r ∈ W, ∀ v, r v = v - (2 * inner ℝ v α / ‖α‖ ^ 2) • α

/-- A finite reflection group `W ≤ O(ℝ^d)` with no nonzero fixed vectors (no round-sphere join factor). -/
def IsFiniteReflectionGroup {d : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))) : Prop :=
  Finite W ∧
  W = Subgroup.closure {r | r ∈ W ∧ IsOrthoReflection r} ∧
  ∀ v : EuclideanSpace ℝ (Fin d), (∀ w ∈ W, w v = v) → v = 0

/-- Regular unit vector lying on no reflecting hyperplane of `W`. -/
def IsRegularVec {d : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (v₀ : SphereVec d) : Prop :=
  ∀ α, IsWallNormal W α → inner ℝ v₀.1 α ≠ 0

/-- Closed Weyl chamber containing `v₀`. -/
def modelChamber {d : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (v₀ : SphereVec d) : Set (SphereVec d) :=
  {u | ∀ α, IsWallNormal W α → 0 ≤ inner ℝ v₀.1 α → 0 ≤ inner ℝ u.1 α}

/-- Spherical convexity in `S^{d-1}`. -/
def IsSphericallyConvex {d : ℕ} (K : Set (SphereVec d)) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, u.1 + v.1 ≠ 0 →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w : SphereVec d,
      (∃ c : ℝ, 0 < c ∧ w.1 = c • ((1 - t) • u.1 + t • v.1)) → w ∈ K

/-- Kleiner–Leeb §3.2 thick spherical building atlas without round-sphere join factors. -/
def IsThickSphericalBuilding (Z : Type*) (dZ : Z → Z → ℝ) : Prop :=
  ∃ (d : ℕ)
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (A : Set (SphereVec d → Z)),
    1 ≤ d ∧
    IsFiniteReflectionGroup W ∧
    A.Nonempty ∧
    (∀ ι ∈ A, ∀ u v : SphereVec d, dZ (ι u) (ι v) = sphereDist u v) ∧
    (∀ ι ∈ A, ∀ w ∈ W, (fun u => ι (applyOrth w u)) ∈ A) ∧
    (∀ ι₁ ∈ A, ∀ ι₂ ∈ A,
      IsSphericallyConvex (ι₁ ⁻¹' Set.range ι₂) ∧
      ∃ w ∈ W, ∀ u : SphereVec d, ι₁ u ∈ Set.range ι₂ → ι₂ (applyOrth w u) = ι₁ u) ∧
    (∀ x y : Z, ∃ ι ∈ A, x ∈ Set.range ι ∧ y ∈ Set.range ι) ∧
    (∀ ι ∈ A, ∀ v₀ : SphereVec d, IsRegularVec W v₀ →
      ∀ α, IsWallNormal W α →
        let Δ := modelChamber W v₀
        let P := Δ ∩ {u : SphereVec d | inner ℝ u.1 α = 0}
        ((∀ β, IsWallNormal W β → (∀ u ∈ P, inner ℝ u.1 β = 0) → ∃ c : ℝ, β = c • α) ∨ d = 1) →
        ∃ ι₁ ∈ A, ∃ ι₂ ∈ A, ∃ ι₃ ∈ A,
          ι '' P ⊆ ι₁ '' Δ ∧ ι '' P ⊆ ι₂ '' Δ ∧ ι '' P ⊆ ι₃ '' Δ ∧
          ι₁ '' Δ ≠ ι₂ '' Δ ∧ ι₁ '' Δ ≠ ι₃ '' Δ ∧ ι₂ '' Δ ≠ ι₃ '' Δ) ∧
    (∀ x y z : Z, dZ x z ≤ dZ x y + dZ y z)

/-- The normal subgroup of elements of `H` acting trivially on `α`. -/
def actionKernel (H : Type*) [Group H] {α : Type*} (act : MulAction H α) : Subgroup H where
  carrier := {h : H | ∀ x : α, act.smul h x = x}
  mul_mem' {a b} ha hb x := (act.mul_smul a b x).trans ((congrArg (act.smul a) (hb x)).trans (ha x))
  one_mem' x := act.one_smul x
  inv_mem' {h} ha x := by
    have h1 : act.smul (h⁻¹ * h) x = x := by rw [inv_mul_cancel]; exact act.one_smul x
    have h2 : act.smul (h⁻¹ * h) x = act.smul h⁻¹ (act.smul h x) := act.mul_smul h⁻¹ h x
    rw [ha x] at h2
    exact h2.symm.trans h1

instance actionKernel_normal (H : Type*) [Group H] {α : Type*} (act : MulAction H α) :
    (actionKernel H act).Normal where
  conj_mem k hk g x := by
    have h1 : act.smul (g * k * g⁻¹) x = act.smul (g * k) (act.smul g⁻¹ x) :=
      act.mul_smul (g * k) g⁻¹ x
    have h2 : act.smul (g * k) (act.smul g⁻¹ x) = act.smul g (act.smul k (act.smul g⁻¹ x)) :=
      act.mul_smul g k (act.smul g⁻¹ x)
    have h3 : act.smul k (act.smul g⁻¹ x) = act.smul g⁻¹ x := hk (act.smul g⁻¹ x)
    have h4 : act.smul g (act.smul g⁻¹ x) = act.smul (g * g⁻¹) x := (act.mul_smul g g⁻¹ x).symm
    rw [h1, h2, h3, h4, mul_inv_cancel]
    exact act.one_smul x

/-- A minimal canonical splitting `X' = ℝ^m × X₁ × ... × X_k` of a geometric CAT(0) action
([CM09, Prop. 1.5(i) & Thm. 1.9]), where each irreducible non-Euclidean factor `X_i` is
unbounded proper CAT(0) with cocompact isometry group, geometric Tits dimension `d_i`
satisfying `HasFlatRankLE (X_i i) (d_i i + 1)`, and either `HasFlatRankLE (X_i i) 2`
(`d_i ≤ 1`) or thick spherical building Tits boundary without round-sphere factor. -/
structure ProductSplittingData (Γ X : Type*) [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] where
  m : ℕ
  k : ℕ
  X_i : Fin k → Type
  instMetric : ∀ i : Fin k, MetricSpace (X_i i)
  instProper : ∀ i : Fin k, ProperSpace (X_i i)
  o_i : ∀ i : Fin k, X_i i
  cat0_i : ∀ i : Fin k, @IsCAT0 (X_i i) (instMetric i)
  unbounded_i : ∀ i : Fin k,
    ¬ @Bornology.IsBounded (X_i i) (instMetric i).toPseudoMetricSpace.toBornology Set.univ
  cocompact_i : ∀ i : Fin k,
    letI := instMetric i
    ∃ K : Set (X_i i), IsCompact K ∧ ∀ x : X_i i, ∃ φ : X_i i ≃ᵢ X_i i, ∃ y ∈ K, φ y = x
  /-- Finite geometric Tits dimension `d_i = flat_rank(X_i) - 1` (`[Kle99, Thm. C]`). -/
  d_i : Fin k → ℕ
  d_i_spec : ∀ i : Fin k, @HasFlatRankLE (X_i i) (instMetric i) (d_i i + 1)
  /-- Each factor either has flat rank `≤ 2` (`d_i ≤ 1`) or has thick spherical building boundary. -/
  factor_type : ∀ i : Fin k,
    (@HasFlatRankLE (X_i i) (instMetric i) 2 ∧ d_i i ≤ 1) ∨
    @IsThickSphericalBuilding (@GeodesicRay (X_i i) (instMetric i) (o_i i))
      (@titsAngle (X_i i) (instMetric i) (o_i i))
  Γ₀ : Subgroup Γ
  Γ₀_normal : Γ₀.Normal
  Γ₀_finIdx : Γ₀.FiniteIndex
  act_E : MulAction Γ₀ (EuclideanSpace ℝ (Fin m))
  act_E_isom : ∀ g : Γ₀, Isometry (fun v : EuclideanSpace ℝ (Fin m) => act_E.smul g v)
  act_i : ∀ i : Fin k, MulAction Γ₀ (X_i i)
  act_i_isom : ∀ (i : Fin k) (g : Γ₀),
    @Isometry (X_i i) (X_i i) (instMetric i).toPseudoMetricSpace.toPseudoEMetricSpace
      (instMetric i).toPseudoMetricSpace.toPseudoEMetricSpace
      (fun x => (act_i i).smul g x)
  embed : EuclideanSpace ℝ (Fin m) → (∀ i : Fin k, X_i i) → X
  embed_closedConvex :
    IsClosedConvex (Set.range (fun p : EuclideanSpace ℝ (Fin m) × (∀ i : Fin k, X_i i) =>
      embed p.1 p.2))
  embed_dist_sq : ∀ u v x y,
    dist (embed u x) (embed v y) ^ 2 =
      dist u v ^ 2 + ∑ i : Fin k, (@dist (X_i i) (instMetric i).toDist (x i) (y i)) ^ 2
  embed_equivar : ∀ (g : Γ₀) u x,
    g.1 • embed u x = embed (act_E.smul g u) (fun i => (act_i i).smul g (x i))

/-- Published `[BH99, Cor. II.2.8 & Prop. II.6.10(2)]`: uniform finite-order bound and
semisimplicity for every element of a geometric CAT(0) group action. -/
def BridsonHaefligerGeometricBounds (Γ X : Type*) [Group Γ] [MetricSpace X] [MulAction Γ X] :
    Prop :=
  (∃ k₀ : ℕ, 0 < k₀ ∧ ∀ g : Γ, (∃ m : ℕ, 0 < m ∧ g ^ m = 1) → ∃ m : ℕ, 0 < m ∧ m ≤ k₀ ∧ g ^ m = 1) ∧
  (∀ g : Γ, IsSemisimpleIsometry (fun x : X => g • x))

/-- Concrete factor-subspace induction state `(H, o₀, W_i, r_i)` satisfying `(I1)`–`(I2)`
of Section 3 of the preprint:
- `(I1)`: for each `i`, an isometric `H`-equivariant embedding `ℝ^{r_i} × W_i ↪ X_i` with
  trivial `H`-action on `ℝ^{r_i}`;
- `(I2)`: each `W_i` is either unbounded (`unb i = true`) or a single fixed point `{w₀ i}`
  (`unb i = false`), and `unb i = true ∧ r i = 0 → W i = Set.univ`. -/
structure FactorSubspaceState {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] (S : ProductSplittingData Γ X) where
  H : Subgroup S.Γ₀
  hfg : Group.FG H
  hnonam : ¬ IsAmenableGroup H
  o₀ : EuclideanSpace ℝ (Fin S.m)
  ho₀ : ∀ h : H, S.act_E.smul h.1 o₀ = o₀
  r : Fin S.k → ℕ
  W : ∀ i : Fin S.k, Set (S.X_i i)
  w₀ : ∀ i : Fin S.k, S.X_i i
  w₀_mem : ∀ i : Fin S.k, w₀ i ∈ W i
  W_closedConvex : ∀ i : Fin S.k, @IsClosedConvex (S.X_i i) (S.instMetric i) (W i)
  W_inv : ∀ (i : Fin S.k) (h : H) (x : S.X_i i), x ∈ W i → (S.act_i i).smul h.1 x ∈ W i
  P_embed : ∀ i : Fin S.k, EuclideanSpace ℝ (Fin (r i)) → W i → S.X_i i
  P_zero : ∀ (i : Fin S.k) (x : W i), P_embed i 0 x = x.1
  P_dist_sq : ∀ (i : Fin S.k) (u v : EuclideanSpace ℝ (Fin (r i))) (x y : W i),
    (@dist (S.X_i i) (S.instMetric i).toDist (P_embed i u x) (P_embed i v y)) ^ 2 =
      dist u v ^ 2 + (@dist (S.X_i i) (S.instMetric i).toDist x.1 y.1) ^ 2
  P_equivar : ∀ (i : Fin S.k) (h : H) (u : EuclideanSpace ℝ (Fin (r i))) (x : W i),
    (S.act_i i).smul h.1 (P_embed i u x) =
      P_embed i u ⟨(S.act_i i).smul h.1 x.1, W_inv i h x.1 x.2⟩
  unb : Fin S.k → Bool
  unb_spec : ∀ i : Fin S.k,
    if unb i = true then
      ¬ @Bornology.IsBounded (S.X_i i) (S.instMetric i).toPseudoMetricSpace.toBornology (W i)
    else W i = {w₀ i}
  unb_zero_eq_univ : ∀ i : Fin S.k, unb i = true → r i = 0 → W i = Set.univ

/-- Typed external and bridge inputs for Theorem 1.2 / 3.1 (cited published results and
Lemma 3.3's non-discrete flat-rank-2 engine). The induction state constructions
(initial state, unbounded factor existence, Fekete subadditivity + Kesten positive-drift factor
extraction, Case 2 stabilization + half-flat limit + parallel-set descent + circumcenter,
Case 3 Izeki + Tits descent, Case 4 coordinate-hyperbolic extraction, and complexity minimization)
are proved in Lean in `StrongTitsCAT0.Proofs.ProductsIzeki`. -/
structure ProductTheoremInputs.{u} (Γ : Type u) (X : Type*) [Group Γ] [MetricSpace X]
    [ProperSpace X] [Nonempty X] [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (S : ProductSplittingData Γ X) where
  hAB : AdamsBallmannCaprace Γ X hact
  hBH : BridsonHaefligerGeometricBounds Γ X
  /-- `[Tit72, Thm. 1]`: every subgroup of `Isom(ℝ^r)` containing no `F₂` is amenable. -/
  tits_linear_eucl : ∀ (r : ℕ) (H : Type u) [Group H] (act : MulAction H (EuclideanSpace ℝ (Fin r))),
    (∀ h : H, Isometry (fun v : EuclideanSpace ℝ (Fin r) => act.smul h v)) →
    ¬ ContainsFreeSubgroup2 H →
    IsAmenableGroup (H ⧸ actionKernel H act)
  /-- `[Kes59]`: a symmetric finite-support generating random walk of a finitely generated
  nonamenable subgroup of a geometric CAT(0) group has positive linear drift on `X`. -/
  kesten_pos_drift : ∀ (H : Subgroup Γ) (o : X) (μ : FinSuppProb H),
    Group.FG H → ¬ IsAmenableGroup H → μ.IsSymmetric → μ.IsGenerating →
    HasPositiveDrift H X μ o
  /-- `[Kle99, Thm. C]`: if `ℝ^r × W` embeds isometrically into `X_i` with `W` unbounded closed
  convex, then `r ≤ d_i = dim ∂_T X_i`. -/
  kleiner_join_bound : ∀ (i : Fin S.k) (r : ℕ) (W : Set (S.X_i i)),
    @IsClosedConvex (S.X_i i) (S.instMetric i) W →
    ¬ @Bornology.IsBounded (S.X_i i) (S.instMetric i).toPseudoMetricSpace.toBornology W →
    (∃ P : EuclideanSpace ℝ (Fin r) → W → S.X_i i,
      ∀ u v x y, (@dist (S.X_i i) (S.instMetric i).toDist (P u x) (P v y)) ^ 2 =
        dist u v ^ 2 + (@dist (S.X_i i) (S.instMetric i).toDist x.1 y.1) ^ 2) →
    r ≤ S.d_i i
  /-- `[BH99, Prop. II.6.9]`: an element acting semisimply on `X` acts semisimply on each factor `X_i`. -/
  bh99_prod_semisimple : ∀ (g : S.Γ₀) (i : Fin S.k),
    IsSemisimpleIsometry (fun x : X => g.1 • x) →
    @IsSemisimpleIsometry (S.X_i i) (S.instMetric i) (fun x => (S.act_i i).smul g x)
  /-- `[BH99, Thm. II.2.14]` (iterated parallel-set splitting): for an isometrically embedded
  `m`-flat `F : ℝ^m → X_j` whose coordinate rays are fixed by `H' ≤ Γ₀`, the parallel set `P(F)`
  splits isometrically as `ℝ^m × W'` with `W'` nonempty closed convex and `H'` acting by
  `(u + β h', actW' h' y)`. (The stabilization and half-flat limit producing `F` of dimension
  `r_j + 1` in Theorem 3.1 Case 2 are proved in Lean in `ProductsIzeki.lean`.) -/
  bh99_flat_parallel_split : ∀ (j : Fin S.k) (m : ℕ) (H' : Subgroup S.Γ₀)
    (F : EuclideanSpace ℝ (Fin m) → S.X_i j),
    letI := S.instMetric j
    IsFlat m F →
    (∀ (h' : H') (u : EuclideanSpace ℝ (Fin m)), ∃ C : ℝ, ∀ t : ℝ,
      dist (F (t • u)) ((S.act_i j).smul h'.1 (F (t • u))) ≤ C) →
    ∃ (W' : Set (S.X_i j)) (w' : S.X_i j)
      (P' : EuclideanSpace ℝ (Fin m) → W' → S.X_i j)
      (β : H' →* Multiplicative (EuclideanSpace ℝ (Fin m)))
      (actW' : MulAction H' W'),
      w' ∈ W' ∧
      @IsClosedConvex (S.X_i j) (S.instMetric j) W' ∧
      (∀ y : W', P' 0 y = y.1) ∧
      (∀ u v x y, (@dist (S.X_i j) (S.instMetric j).toDist (P' u x) (P' v y)) ^ 2 =
        dist u v ^ 2 + (@dist (S.X_i j) (S.instMetric j).toDist x.1 y.1) ^ 2) ∧
      (∀ (h' : H') u (y : W'),
        (S.act_i j).smul h'.1 (P' u y) =
          P' (u + Multiplicative.toAdd (β h')) (actW'.smul h' y))
  /-- `[Ize23, Thm. A]` (Izeki zero-drift theorem): a symmetric finite-support generating random
  walk with zero drift and no boundary fixed point on a nonempty closed convex subset `W ⊆ X_j`
  stabilizes an isometrically embedded Euclidean flat `f : ℝ^r → W`. -/
  izeki_zero_drift : ∀ (j : Fin S.k) (H : Subgroup S.Γ₀) (μ : FinSuppProb H)
    (W : Set (S.X_i j)) (w₀ : S.X_i j),
    letI := S.instMetric j
    letI : MulAction H (S.X_i j) :=
      { smul := fun h x => (S.act_i j).smul h.1 x
        one_smul := fun x => (S.act_i j).one_smul x
        mul_smul := fun a b x => (S.act_i j).mul_smul a.1 b.1 x }
    Group.FG H → μ.IsSymmetric → μ.IsGenerating →
    IsClosedConvex W → w₀ ∈ W → (∀ h : H, ∀ x ∈ W, h • x ∈ W) →
    ¬ HasPositiveDrift H (S.X_i j) μ w₀ →
    ¬ (∃ ξ : GeodesicRay w₀, (∀ t : NNReal, ξ t ∈ W) ∧ ∀ h : H, BoundaryFixes h ξ) →
    ∃ (r : ℕ) (f : EuclideanSpace ℝ (Fin r) → S.X_i j)
      (actF : MulAction H (EuclideanSpace ℝ (Fin r))),
      IsFlat r f ∧ Set.range f ⊆ W ∧
      (∀ h : H, Isometry (fun u => actF.smul h u)) ∧
      (∀ (h : H) (u : EuclideanSpace ℝ (Fin r)), h • f u = f (actF.smul h u))
  /-- `[STA26, Thm. 3.1(1) & Lem. 3.4 + Prop. 3.5]`: positive drift of `(st.H, μ)` on an
  unbounded factor `W_i` where `X_i` has flat rank `≤ 1`, or `∂_T X_i` is a thick spherical
  building, or `r_i = d_i` (`dim ∂_T W_i = 0`), produces `F₂ ≤ st.H`. -/
  sta26_case1 : ∀ (st : FactorSubspaceState S) (μ : FinSuppProb st.H) (i : Fin S.k),
    letI := S.instMetric i
    letI : MulAction st.H (S.X_i i) :=
      { smul := fun h x => (S.act_i i).smul h.1 x
        one_smul := fun x => (S.act_i i).one_smul x
        mul_smul := fun a b x => (S.act_i i).mul_smul a.1 b.1 x }
    μ.IsSymmetric → μ.IsGenerating →
    st.unb i = true → HasPositiveDrift st.H (S.X_i i) μ (st.w₀ i) →
    (@HasFlatRankLE (S.X_i i) (S.instMetric i) 1 ∨
     @IsThickSphericalBuilding (@GeodesicRay (S.X_i i) (S.instMetric i) (S.o_i i))
       (@titsAngle (S.X_i i) (S.instMetric i) (S.o_i i)) ∨
     st.r i = S.d_i i) →
    ContainsFreeSubgroup2 st.H
  /-- `[STA26, Lem. 2.14]`: on the active product `Y_+ = ∏_{unb i} X_i` with positive drift,
  semisimple coordinate actions, and a uniform finite-order bound `k₀` on elements fixing a
  point in every active factor, there exists `g ∈ st.H` with no common fixed point across the
  active factors. -/
  sta26_lem_2_14_prod : ∀ (st : FactorSubspaceState S) (μ : FinSuppProb st.H) (k₀ : ℕ),
    μ.IsSymmetric → μ.IsGenerating → 0 < k₀ →
    (∀ i : Fin S.k, st.unb i = true →
      letI := S.instMetric i
      letI : MulAction st.H (S.X_i i) :=
        { smul := fun h x => (S.act_i i).smul h.1 x
          one_smul := fun x => (S.act_i i).one_smul x
          mul_smul := fun a b x => (S.act_i i).mul_smul a.1 b.1 x }
      st.W i = Set.univ ∧ HasPositiveDrift st.H (S.X_i i) μ (st.w₀ i)) →
    (∀ h : st.H, (∀ i : Fin S.k, st.unb i = true → ∃ x : S.X_i i, (S.act_i i).smul h.1 x = x) →
      ∃ m : ℕ, 0 < m ∧ m ≤ k₀ ∧ h ^ m = 1) →
    ∃ g : st.H, ¬ (∀ i : Fin S.k, st.unb i = true → ∃ x : S.X_i i, (S.act_i i).smul g.1 x = x)
  /-- `[STA26, Sec. 2]` single-factor flat-rank-2 engine (non-discrete applicability verified in
  Lemma 3.3 of the preprint): on a proper cocompact CAT(0) factor `X_{i₀}` of flat rank `≤ 2`,
  positive drift + no boundary fixed point + semisimple action + a hyperbolic element `g ∈ H`
  yields `F₂ ≤ H`. -/
  sta26_lem_3_3_rank2_factor : ∀ (i₀ : Fin S.k) (H : Subgroup S.Γ₀) (μ : FinSuppProb H)
    (w₀ : S.X_i i₀),
    letI := S.instMetric i₀
    letI : MulAction H (S.X_i i₀) :=
      { smul := fun h x => (S.act_i i₀).smul h.1 x
        one_smul := fun x => (S.act_i i₀).one_smul x
        mul_smul := fun a b x => (S.act_i i₀).mul_smul a.1 b.1 x }
    Group.FG H → μ.IsSymmetric → μ.IsGenerating →
    HasFlatRankLE (S.X_i i₀) 2 →
    HasPositiveDrift H (S.X_i i₀) μ w₀ →
    ¬ FixesBoundaryPoint H w₀ →
    (∀ h : H, IsSemisimpleIsometry (fun x : S.X_i i₀ => h • x)) →
    (∃ g : H, IsHyperbolicIsometry (fun x : S.X_i i₀ => g • x)) →
    ContainsFreeSubgroup2 H

/-! ### Section 6: Flat Torus Splitting & Centralizers (Section 4 & Theorem 1.3 / 4.3) -/

/-- Published Flat Torus Theorem input ([BH99, Thm. II.7.1]) for a free abelian subgroup
`A ≅ ℤ^d ≤ Γ` of a geometric CAT(0) action `Γ ↷ X`. -/
structure FlatTorusSplitting {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] (A : Subgroup Γ) (d : ℕ) where
  isoZ : A ≃* Multiplicative (Fin d → ℤ)
  Y : Type
  instMetricY : MetricSpace Y
  instProperY : ProperSpace Y
  instNonemptyY : Nonempty Y
  cat0Y : @IsCAT0 Y instMetricY
  embed : EuclideanSpace ℝ (Fin d) → Y → X
  embed_range : Set.range (fun p : EuclideanSpace ℝ (Fin d) × Y => embed p.1 p.2) = MinSet A
  embed_dist_sq : ∀ u v y₁ y₂,
    dist (embed u y₁) (embed v y₂) ^ 2 =
      dist u v ^ 2 + (@dist Y instMetricY.toDist y₁ y₂) ^ 2
  vec : A → EuclideanSpace ℝ (Fin d)
  vec_add : ∀ a b : A, vec (a * b) = vec a + vec b
  vec_norm_eq_tau : ∀ a : A, ‖vec a‖ = translationLength (fun x : X => a.1 • x)
  vec_basis_linIndep : LinearIndependent ℝ (fun i : Fin d =>
    vec (isoZ.symm (Multiplicative.ofAdd (Pi.single i 1))))
  lattice_fund_domain : ∃ B : Set (EuclideanSpace ℝ (Fin d)), IsCompact B ∧
    ∀ u : EuclideanSpace ℝ (Fin d), ∃ a : A, ∃ b ∈ B, vec a + b = u
  A_action : ∀ (a : A) (u : EuclideanSpace ℝ (Fin d)) (y : Y),
    a.1 • embed u y = embed (u + vec a) y
  C_act_E : MulAction (Subgroup.centralizer (A : Set Γ)) (EuclideanSpace ℝ (Fin d))
  C_act_Y : MulAction (Subgroup.centralizer (A : Set Γ)) Y
  C_act_E_isom : ∀ g : Subgroup.centralizer (A : Set Γ),
    Isometry (fun u : EuclideanSpace ℝ (Fin d) => C_act_E.smul g u)
  C_act_Y_isom : ∀ g : Subgroup.centralizer (A : Set Γ),
    @Isometry Y Y instMetricY.toPseudoMetricSpace.toPseudoEMetricSpace
      instMetricY.toPseudoMetricSpace.toPseudoEMetricSpace
      (fun y => C_act_Y.smul g y)
  C_action : ∀ (g : Subgroup.centralizer (A : Set Γ)) (u : EuclideanSpace ℝ (Fin d)) (y : Y),
    g.1 • embed u y = embed (C_act_E.smul g u) (C_act_Y.smul g y)
  C_act_A_eq_E : ∀ (a : A) (ha : a.1 ∈ Subgroup.centralizer (A : Set Γ))
    (u : EuclideanSpace ℝ (Fin d)), C_act_E.smul ⟨a.1, ha⟩ u = u + vec a
  C_act_A_triv_Y : ∀ (a : A) (ha : a.1 ∈ Subgroup.centralizer (A : Set Γ)) (y : Y),
    C_act_Y.smul ⟨a.1, ha⟩ y = y

/-- The intersection `A ∩ C_Γ(A)` (which equals `A` whenever `A` is abelian) is central, hence
normal, in `C_Γ(A)`. -/
instance centralizerSubgroupNormal {Γ : Type*} [Group Γ] (A : Subgroup Γ) :
    (A.subgroupOf (Subgroup.centralizer (A : Set Γ))).Normal where
  conj_mem := by
    intro n hn g
    change (g.1 * n.1 * g.1⁻¹) ∈ A
    have hcomm : n.1 * g.1 = g.1 * n.1 := g.2 n.1 hn
    have heq : g.1 * n.1 * g.1⁻¹ = n.1 := by rw [← hcomm, mul_inv_cancel_right]
    rw [heq]
    exact hn

/-- The induced action of the quotient `Q = C_Γ(A) / (A ∩ C_Γ(A))` on the transverse factor
`FT.Y` of a Flat Torus splitting (`C_act_Y` factors through `Q` by `C_act_A_triv_Y`). -/
@[instance_reducible]
def FlatTorusSplitting.quotAction {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] {A : Subgroup Γ} {d : ℕ}
    (FT : FlatTorusSplitting (X := X) A d) :
    MulAction ((Subgroup.centralizer (A : Set Γ)) ⧸
      (A.subgroupOf (Subgroup.centralizer (A : Set Γ)))) FT.Y where
  smul q y := Quotient.liftOn' q (fun g => FT.C_act_Y.smul g y) fun g₁ g₂ hrel => by
    have hmem : (g₁⁻¹ * g₂).1 ∈ A := by
      change g₁⁻¹ * g₂ ∈ A.subgroupOf (Subgroup.centralizer (A : Set Γ))
      exact QuotientGroup.leftRel_apply.mp hrel
    have htriv : FT.C_act_Y.smul (g₁⁻¹ * g₂) y = y :=
      FT.C_act_A_triv_Y ⟨(g₁⁻¹ * g₂).1, hmem⟩ (g₁⁻¹ * g₂).2 y
    have hmul : g₂ = g₁ * (g₁⁻¹ * g₂) := by rw [mul_inv_cancel_left]
    have hact2 : FT.C_act_Y.smul g₂ y = FT.C_act_Y.smul g₁ (FT.C_act_Y.smul (g₁⁻¹ * g₂) y) := by
      conv_lhs => rw [hmul]
      exact FT.C_act_Y.mul_smul g₁ (g₁⁻¹ * g₂) y
    rw [hact2, htriv]
  one_smul y := FT.C_act_Y.one_smul y
  mul_smul q₁ q₂ y := Quotient.inductionOn₂' q₁ q₂ fun g₁ g₂ => FT.C_act_Y.mul_smul g₁ g₂ y

/-- Published Flat Torus Theorem (`[BH99, Thm. II.7.1]`): every hyperbolic isometry `c ∈ Γ`
of a geometric CAT(0) action generates `⟨c⟩ ≅ ℤ` with a Flat Torus splitting `Min(⟨c⟩) = ℝ × Y`. -/
def FlatTorusTheoremExists (Γ X : Type*) [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] : Prop :=
  ∀ c : Γ, IsHyperbolicIsometry (fun x : X => c • x) →
    Nonempty (FlatTorusSplitting (X := X) (Subgroup.zpowers c) 1)

/-- Companion theorem `[STA26, Thm. 1.1]`: every group acting geometrically on a nonempty
proper CAT(0) space of flat rank at most two satisfies the strong Tits alternative. -/
def STA26FlatRankTwo.{u} : Prop :=
  ∀ (Q : Type u) (Y : Type) [Group Q] [MetricSpace Y] [ProperSpace Y] [Nonempty Y]
    [MulAction Q Y], IsGeometricAction Q Y → HasFlatRankLE Y 2 → SatisfiesSTA Q

/-! ### Section 7: Real-Analytic 4-Manifolds Classification (Theorem 1.1) -/

/-- Published Bieberbach / Tits fact for discrete Euclidean isometry groups: every group
acting properly discontinuously by isometries on `ℝ^d` is amenable (virtually abelian). -/
def BieberbachEuclideanAmenable.{u} : Prop :=
  ∀ (d : ℕ) (H : Type u) [Group H] (act : MulAction H (EuclideanSpace ℝ (Fin d))),
    (∀ h : H, Isometry (fun v : EuclideanSpace ℝ (Fin d) => act.smul h v)) →
    (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      {h : H | ((fun v => act.smul h v) '' K ∩ K).Nonempty}.Finite) →
    IsAmenableGroup H

/-- Published geometry of the universal cover `X` of a closed real-analytic 4-manifold of
nonpositive sectional curvature:
- Higher rank (`[Bal85, BS87]` Rank Rigidity in dimension 4, ruling out irreducible higher-rank
  symmetric spaces since `dim(SL₃(ℝ)/SO(3)) = 5 > 4`): `X` splits into `ℝ^m` and irreducible
  factors each of flat rank `≤ 2`;
- Rank one (`[HS98, Sch89, Xie04]` 5-alternative classification of Tits components): `X` has
  flat rank `≤ 3`, and for every f.g. nonamenable `H ≤ Γ` without `F₂`, the Tits component `C`
  containing the hitting support `S` (with antipodal pair in `S` by Lemma 2.1) satisfies one of
  the five published geometric alternatives: (i) singleton `Subsingleton C`, (v) isometric to a
  closed interval `[0, L]` with `L < π`, (ii)/(iii) `C = ∂F` with bounded transverse factor `Y`
  in the parallel set `P(F) = F × Y`, or (iv) complete CAT(1) metric graph with uniformly
  separated vertices. All exclusions (i)/(v), circumcenter fixed point in (ii)/(iii), and metric
  graph fixed point + rank-3 centralizer contradiction in (iv) are proved in Lean in
  `StrongTitsCAT0.Proofs.FourManifolds`. -/
structure RealAnalytic4ManifoldData.{u} (Γ : Type u) (X : Type*) [Group Γ] [MetricSpace X]
    [ProperSpace X] [Nonempty X] [MulAction Γ X] (hact : IsGeometricAction Γ X) where
  o : X
  hAB : AdamsBallmannCaprace Γ X hact
  hBH : BridsonHaefligerGeometricBounds Γ X
  hBieb : BieberbachEuclideanAmenable.{u}
  hFT_cyc : FlatTorusTheoremExists Γ X
  hSTA2 : STA26FlatRankTwo.{u}
  rank_dichotomy :
    -- Case 1 (Higher rank, [Bal85, BS87]): splits into ℝ^m and flat-rank-≤2 factors (no buildings)
    (∃ (S : ProductSplittingData Γ X),
      (∀ i : Fin S.k, @HasFlatRankLE (S.X_i i) (S.instMetric i) 2) ∧
      Nonempty (ProductTheoremInputs Γ X hact S)) ∨
    -- Case 2 (Rank one, [HS98, Sch89, Xie04]): flat rank ≤ 3 and genuine 5-alternative
    -- classification of the Tits component `C` containing the hitting support `S`
    (HasFlatRankLE X 3 ∧
      ∀ (H : Subgroup Γ), Group.FG H → ¬ IsAmenableGroup H → ¬ ContainsFreeSubgroup2 H →
        ∃ (C : Type) (instC : MetricSpace C) (actC : MulAction H C)
          (embed : C → GeodesicRay o),
          (∀ x y : C, titsAngle (embed x) (embed y) ≤ @dist C instC.toDist x y) ∧
          (∃ p q : C, titsAngle (embed p) (embed q) = Real.pi) ∧
          ( -- (i): C is a single point
            Subsingleton C ∨
            -- (v): C is isometric to a closed interval [0, L] of length L < π
            (∃ (L : ℝ) (ι : C → ℝ), L < Real.pi ∧
              (∀ x : C, ι x ∈ Set.Icc (0 : ℝ) L) ∧
              @Isometry C ℝ instC.toPseudoMetricSpace.toPseudoEMetricSpace _ ι) ∨
            -- (ii) or (iii): C = ∂F (d = 2 or 3) with parallel set P(F) = F × Y, Y proper CAT(0) bounded
            (∃ (d : ℕ) (Y : Type) (instY : MetricSpace Y) (_hPropY : @ProperSpace Y instY.toPseudoMetricSpace)
              (_hNeY : Nonempty Y),
              (d = 2 ∨ d = 3) ∧
              @IsCAT0 Y instY ∧
              @Bornology.IsBounded Y instY.toPseudoMetricSpace.toBornology Set.univ ∧
              ∃ (e : EuclideanSpace ℝ (Fin d) → Y → X)
                (actF : MulAction H (EuclideanSpace ℝ (Fin d)))
                (actY : MulAction H Y),
                (∀ u v y₁ y₂, dist (e u y₁) (e v y₂) ^ 2 =
                  dist u v ^ 2 + (@dist Y instY.toDist y₁ y₂) ^ 2) ∧
                (∀ h : H, Isometry (fun u => actF.smul h u)) ∧
                (∀ h : H, @Isometry Y Y instY.toPseudoMetricSpace.toPseudoEMetricSpace
                  instY.toPseudoMetricSpace.toPseudoEMetricSpace (fun y => actY.smul h y)) ∧
                (∀ (h : H) u y, h.1 • e u y = e (actF.smul h u) (actY.smul h y))) ∨
            -- (iv): C is a complete CAT(1) metric-graph structure with supplied boundary data
            (Nonempty (@CompleteCAT1MetricGraph C instC) ∧
             ∃ (μ : FinSuppProb H), μ.IsSymmetric ∧ μ.IsGenerating ∧ HasPositiveDrift H X μ o ∧
               Nonempty (@MetricGraphBoundaryInput X C H _ _ instC _ _ actC o μ))))

/-! ### Section 8: Local Hausdorff Convergence, Covering Dimension, Asymptotic Cones, and Carriers (Section 5) -/

/-- Lebesgue covering dimension `≤ d`: every finite open cover of `K` admits a finite open
refinement of order at most `d + 1`. -/
def HasCoveringDimLE (K : Type*) [TopologicalSpace K] (d : ℕ) : Prop :=
  letI := Classical.propDecidable
  ∀ (m : ℕ) (U : Fin m → Set K),
    (∀ i, IsOpen (U i)) → (∀ x : K, ∃ i, x ∈ U i) →
    ∃ (n : ℕ) (V : Fin n → Set K),
      (∀ j, IsOpen (V j)) ∧ (∀ x : K, ∃ j, x ∈ V j) ∧
      (∀ j, ∃ i, V j ⊆ U i) ∧
      ∀ x : K, (Finset.univ.filter fun j : Fin n => x ∈ V j).card ≤ d + 1

/-- Local Hausdorff (Chabauty–Fell) convergence of nonempty closed subsets `A_j → A_∞` in `X`
(noting Mathlib sets `Metric.infDist x ∅ = 0`; every use below requires nonemptiness):
locally uniform convergence of `x ↦ infDist x (A_j)` to `x ↦ infDist x A_∞`. -/
def LocalHausdorffTendsto {X : Type*} [MetricSpace X] (A : ℕ → Set X) (A_inf : Set X) : Prop :=
  ∀ (x₀ : X) (R ε : ℝ), 0 < ε →
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Metric.closedBall x₀ R,
      |Metric.infDist x (A n) - Metric.infDist x A_inf| < ε

/-- `(Z, cls)` is the pointed metric ultralimit (asymptotic cone) of `(W, r_i⁻¹ d, ★_i)`
along an ultrafilter `ω` with scales `r_i → ∞`. -/
def IsAsymptoticCone {X : Type*} [MetricSpace X] (W : Set X)
    (ω : Ultrafilter ℕ) (r : ℕ → ℝ) (star : ℕ → W)
    (Z : Type*) [MetricSpace Z] (cls : (ℕ → W) → Z) : Prop :=
  (∀ n : ℕ, 0 < r n) ∧
  Filter.Tendsto r Filter.atTop Filter.atTop ∧
  (∀ x y : ℕ → W,
    (∃ C : ℝ, ∀ n : ℕ, dist (x n).1 (star n).1 ≤ C * r n) →
    (∃ C : ℝ, ∀ n : ℕ, dist (y n).1 (star n).1 ≤ C * r n) →
    Filter.Tendsto (fun n : ℕ => (r n)⁻¹ * dist (x n).1 (y n).1) (ω : Filter ℕ)
      (nhds (dist (cls x) (cls y)))) ∧
  (∀ z : Z, ∃ x : ℕ → W,
    (∃ C : ℝ, ∀ n : ℕ, dist (x n).1 (star n).1 ≤ C * r n) ∧ cls x = z)

/-- Every asymptotic cone of `W` (with arbitrary moving basepoints) has compact topological
dimension at most `d`. -/
def HasAsymptoticConeCompactDimLE {X : Type*} [MetricSpace X] (W : Set X) (d : ℕ) : Prop :=
  ∀ (ω : Ultrafilter ℕ), (∀ s : Set ℕ, s.Finite → s ∉ (ω : Filter ℕ)) →
    ∀ (r : ℕ → ℝ) (star : ℕ → W) (Z : Type) [MetricSpace Z] (cls : (ℕ → W) → Z),
      IsAsymptoticCone W ω r star Z cls →
      ∀ K : Set Z, IsCompact K → HasCoveringDimLE K d

/-- A compact metric space `K` is an asymptotic subset of `W ⊆ X` (`[KL20, Rem. 4.3]`):
every finite subset `S ⊆ K` is approximated up to `ε` at arbitrarily large scales `r ≥ 1/ε`
by rescaled distances inside `W`. -/
def IsAsymptoticSubset {X : Type*} [MetricSpace X] (W : Set X)
    (K : Type*) [MetricSpace K] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ S : Finset K,
    ∃ (r : ℝ) (φ : K → X), 1 / ε ≤ r ∧ (∀ x ∈ S, φ x ∈ W) ∧
      ∀ x ∈ S, ∀ y ∈ S, |r⁻¹ * dist (φ x) (φ y) - dist x y| < ε

/-- Typed external and Section 5 bridge inputs for Theorem 1.4 and Corollary 5.4.
Lean proves Lemma 5.1 parts (1), (4) and covering-dimension versions of parts (2)–(3), the
2-separated closed-ball properness packing bound of Lemma 5.2, the transverse dimension drop
to `≤ 1` in Lemma 5.3, Theorem 1.4, and Corollary 5.4 in `StrongTitsCAT0.Proofs.Carriers`, while
cited theorems (`[AB98]`, `[BH99]`, `[Kle99]`, `[KL20]`, Hurewicz/Brouwer) together with
`bh99_line_parallel_split`, `sta26_transverse_dim0_free`, and
`sta26_sec2_carrier_engine` are supplied here as explicit typed fields. -/
structure CarrierExternalInputs (Γ X : Type*) [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] (hact : IsGeometricAction Γ X) (W : Set X) where
  hAB : AdamsBallmannCaprace Γ X hact
  hBH : BridsonHaefligerGeometricBounds Γ X
  /-- `[Kle99, Thm. C]`: if `X` has flat rank `≤ n`, then every asymptotic cone of `X` has
  compact topological dimension `≤ n`. -/
  kleiner_thm_C : ∀ n : ℕ, HasFlatRankLE X n → HasAsymptoticConeCompactDimLE (Set.univ : Set X) n
  /-- `[KL20, Rem. 4.3]` (asymptotic subset → dimension bound): if `K` is a compact asymptotic
  subset of `W'` and every asymptotic cone of `W'` has compact dim `≤ d`, then `dim K ≤ d`. -/
  kl20_dim_of_asymp_subset : ∀ (W' : Set X) (d : ℕ) (K : Type) [MetricSpace K] [CompactSpace K],
    IsAsymptoticSubset W' K →
    HasAsymptoticConeCompactDimLE W' d → HasCoveringDimLE K d
  /-- `[KL20, Rem. 4.3]` (compact cone subset → asymptotic subset). -/
  kl20_cone_is_asymp_subset : ∀ (W' : Set X) (ω : Ultrafilter ℕ),
    (∀ s : Set ℕ, s.Finite → s ∉ (ω : Filter ℕ)) →
    ∀ (r : ℕ → ℝ) (star : ℕ → W') (Z : Type) [MetricSpace Z] (cls : (ℕ → W') → Z),
      IsAsymptoticCone W' ω r star Z cls →
      ∀ K : Set Z, IsCompact K → IsAsymptoticSubset W' K
  /-- Hurewicz product theorem: `dim([0, 1]^k × K) ≤ n` implies `dim K ≤ n - k` for nonempty
  compact metric `K`. -/
  hurewicz_prod : ∀ (k n : ℕ) (K : Type) [MetricSpace K] [CompactSpace K] [Nonempty K],
    k ≤ n →
    HasCoveringDimLE ({v : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, v i ∈ Set.Icc (0 : ℝ) 1} × K) n →
    HasCoveringDimLE K (n - k)
  /-- Brouwer / Lebesgue dimension of the unit 3-cube: `[0, 1]³` does not have covering dim `≤ 2`. -/
  unit_cube3_not_dim2 : ¬ HasCoveringDimLE ({v : EuclideanSpace ℝ (Fin 3) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1}) 2
  /-- Finite closed sum theorem for covering dimension of compact metric spaces. -/
  finite_closed_sum : ∀ (K : Type) [MetricSpace K] [CompactSpace K] (A B : Set K) (d : ℕ),
    IsClosed A → IsClosed B → A ∪ B = Set.univ →
    HasCoveringDimLE A d → HasCoveringDimLE B d → HasCoveringDimLE K d
  /-- `[BH99, Thm. II.2.13-14]`: parallel 2-flats at distance `D` in a closed convex CAT(0) set
  `W_∞` span an isometric copy of `[0, D]³` inside `W_∞`. -/
  bh99_flat_strip_2 : ∀ (W_inf : Set X), IsClosedConvex W_inf →
    ∀ (f₁ f₂ : EuclideanSpace ℝ (Fin 2) → X), IsFlat 2 f₁ → IsFlat 2 f₂ →
      Set.range f₁ ⊆ W_inf → Set.range f₂ ⊆ W_inf →
      (∃ C : ℝ, ∀ u, dist (f₁ u) (f₂ u) ≤ C) →
      ∃ e : EuclideanSpace ℝ (Fin 3) → X,
        (∀ v w, (∀ i : Fin 3, v i ∈ Set.Icc (0 : ℝ) (Metric.infDist (f₁ 0) (Set.range f₂))) →
                (∀ i : Fin 3, w i ∈ Set.Icc (0 : ℝ) (Metric.infDist (f₁ 0) (Set.range f₂))) →
                e v ∈ W_inf ∧ dist (e v) (e w) = dist v w)
  /-- `[BH99, Thm. II.2.14]` (ambient Parallel Set Theorem in `X`): for a geodesic line
  `σ : ℝ → X` whose endpoints are fixed by `H' ≤ Γ`, the ambient parallel set `P_X(σ)` splits
  isometrically as `ℝ × Y` with `Y` closed convex, `y₀ ∈ Y` having `y₀.1 = σ 0` and
  `e t y₀ = σ t`, `e 0 y = y`, and `H'` acting by `(t + β h', actY h' y)`. (Restricting to
  `P_{W_∞}(σ) = ℝ × W₂ ⊆ W_∞` via convexity of `dist · W_∞` is proved in `Carriers.lean`.) -/
  bh99_line_parallel_split : ∀ (H' : Subgroup Γ) (σ : ℝ → X),
    IsGeodesicLine σ →
    (∀ h : H', ∃ C : ℝ, ∀ t : ℝ, dist (σ t) (h.1 • σ t) ≤ C) →
    ∃ (Y : Set X) (y₀ : Y) (e : ℝ → Y → X) (β : H' →* Multiplicative ℝ) (actY : MulAction H' Y),
      IsClosedConvex Y ∧ y₀.1 = σ 0 ∧
      (∀ t : ℝ, e t y₀ = σ t) ∧
      (∀ y : Y, e 0 y = y.1) ∧
      (∀ t₁ t₂ (y₁ y₂ : Y), dist (e t₁ y₁) (e t₂ y₂) ^ 2 = (t₁ - t₂) ^ 2 + dist y₁.1 y₂.1 ^ 2) ∧
      (∀ (h : H') t (y : Y), h.1 • e t y = e (t + Multiplicative.toAdd (β h)) (actY.smul h y))
  /-- `[STA26, Lem. 3.9(4), Lem. 3.4, Prop. 3.5]`: once `P_{W_∞}(σ) = ℝ × W_2 ↪ W_∞` has
  transverse asymptotic-cone compact dimension `≤ 1` (proved in Lean in `Carriers.lean` from
  Lemma 5.1(1) + Hurewicz, hence `dim ∂_T W_2 ≤ 0`), SLLN on the mean-zero Busemann walk `β`
  preserves positive drift on `W_2` and produces `F₂ ≤ H'`. -/
  sta26_transverse_dim0_free : ∀ (H' : Subgroup Γ) (W₂ : Set X) (e : ℝ → W₂ → X)
    (β : H' →* Multiplicative ℝ) (act₂ : MulAction H' W₂),
    Group.FG H' → ¬ IsAmenableGroup H' →
    IsClosedConvex W₂ → W₂.Nonempty →
    HasAsymptoticConeCompactDimLE W₂ 1 →
    (∀ t₁ t₂ (y₁ y₂ : W₂), dist (e t₁ y₁) (e t₂ y₂) ^ 2 = (t₁ - t₂) ^ 2 + dist y₁.1 y₂.1 ^ 2) →
    (∀ (h : H') t (y : W₂), h.1 • e t y = e (t + Multiplicative.toAdd (β h)) (act₂.smul h y)) →
    ContainsFreeSubgroup2 H'
  /-- `[STA26, Sec. 2 / Thm. 2.1]` non-cocompact carrier engine inside a nonempty closed convex
  carrier `W` of asymptotic-cone compact dimension `≤ 2`, explicitly taking as hypotheses ALL
  five own-paper results proved in `Carriers.lean`:
  (1) `IsClosedConvex W ∧ W.Nonempty ∧ HasAsymptoticConeCompactDimLE W 2`,
  (2) Lemma 5.1(2) (Tits compact dimension `≤ 1` on `W` and local Hausdorff limits),
  (3) Lemma 5.1(3) (double asymptotic cone compact dimension `≤ 2`),
  (4) Lemma 5.1(4) (uniform parallel-flat separation `Λ_W`),
  (5) Lemma 5.2 (properness packing bound on `2`-separated sets in closed balls),
  (6) Lemma 5.3 (fixed boundary ray in `∂W` yields `F₂ ≤ H`). -/
  sta26_sec2_carrier_engine :
    IsClosedConvex W → W.Nonempty → HasAsymptoticConeCompactDimLE W 2 →
    (∀ (g : ℕ → Γ) (W_inf : Set X),
      IsClosedConvex W_inf → W_inf.Nonempty →
      LocalHausdorffTendsto (fun j => (fun x : X => g j • x) '' W) W_inf →
      ∀ (K : Type) [MetricSpace K] [CompactSpace K],
        IsAsymptoticSubset W_inf ({v : EuclideanSpace ℝ (Fin 1) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} × K) →
        HasCoveringDimLE K 1) →
    (∀ (K : Type) [MetricSpace K] [CompactSpace K] (A B : Set K),
      IsClosed A → IsClosed B → A ∪ B = Set.univ →
      IsAsymptoticSubset W A → IsAsymptoticSubset W B →
      HasCoveringDimLE K 2) →
    (∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (g : ℕ → Γ) (W_inf : Set X),
      IsClosedConvex W_inf → W_inf.Nonempty →
      LocalHausdorffTendsto (fun j => (fun x : X => g j • x) '' W) W_inf →
      ∀ (f₁ f₂ : EuclideanSpace ℝ (Fin 2) → X), IsFlat 2 f₁ → IsFlat 2 f₂ →
        Set.range f₁ ⊆ W_inf → Set.range f₂ ⊆ W_inf →
        (∃ C : ℝ, ∀ u, dist (f₁ u) (f₂ u) ≤ C) →
        Metric.infDist (f₁ 0) (Set.range f₂) ≤ Λ) →
    (∀ (x₀ : X) (R : ℝ), ∃ N : ℕ, ∀ (S : Finset X),
      (∀ x ∈ S, x ∈ Metric.closedBall x₀ R) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 ≤ dist x y) →
      S.card ≤ N) →
    ∀ (H : Subgroup Γ), Group.FG H → ¬ IsAmenableGroup H →
      (∀ h : H, ∀ x ∈ W, h.1 • x ∈ W) →
      (∀ (o : X), o ∈ W →
        (∃ ξ : GeodesicRay o, (∀ t : NNReal, ξ t ∈ W) ∧ ∀ h : H, BoundaryFixes h.1 ξ) →
        ContainsFreeSubgroup2 H) →
      ContainsFreeSubgroup2 H

end StrongTitsCAT0
