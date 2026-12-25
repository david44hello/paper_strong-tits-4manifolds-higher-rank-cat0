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
# RegistryChallenge: Standalone Compared Statements (StrongTitsCAT0)

Standalone Mathlib-only specification of the two own-step-free compared main theorems
(`StrongTitsCAT0.theorem_2_4` and `StrongTitsCAT0.theorem_1_3`), containing verbatim
copies of the required definitions from `StrongTitsCAT0/Defs.lean`.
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

/-- Published `[BH99, Cor. II.2.8 & Prop. II.6.10(2)]`: uniform finite-order bound and
semisimplicity for every element of a geometric CAT(0) group action. -/
def BridsonHaefligerGeometricBounds (Γ X : Type*) [Group Γ] [MetricSpace X] [MulAction Γ X] :
    Prop :=
  (∃ k₀ : ℕ, 0 < k₀ ∧ ∀ g : Γ, (∃ m : ℕ, 0 < m ∧ g ^ m = 1) → ∃ m : ℕ, 0 < m ∧ m ≤ k₀ ∧ g ^ m = 1) ∧
  (∀ g : Γ, IsSemisimpleIsometry (fun x : X => g • x))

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

/-! ### Compared Main Theorem Statements (v1) -/

/-- Conditional version of Theorem 2.4: given a countable isometric action `H ↷ Y` on a proper
CAT(0) space `(Y, o)`, a symmetric finite-support generating probability measure `μ` with
positive linear drift, a complete CAT(1) metric-graph Tits component `C` with marked vertex
set separated by `alphaMin > 0` and open vertex-free geodesic subarcs of length `< π/2`
(`CompleteCAT1MetricGraph C`), and supplied boundary data `MetricGraphBoundaryInput o μ`
(providing nonempty cone-compact `H`-invariant `M ⊆ S ⊆ ∂Y` with `S` meeting `C` and the
listed angle-density properties; applying this result to an actual random walk's hitting
measure requires showing externally that its support satisfies those boundary-data conditions),
either `H` fixes a point in `C` or `H` contains `F₂`. -/
theorem theorem_2_4 {Y C H : Type*} [MetricSpace Y] [ProperSpace Y] [MetricSpace C]
    [Group H] [Countable H] [MulAction H Y] [MulAction H C] (o : Y)
    (hY : IsCAT0 Y) (hiso : ∀ h : H, Isometry (fun y : Y => h • y))
    (μ : FinSuppProb H) (hμ_sym : μ.IsSymmetric) (hμ_gen : μ.IsGenerating)
    (hμ_drift : HasPositiveDrift H Y μ o)
    (hG : CompleteCAT1MetricGraph C)
    (hB : MetricGraphBoundaryInput (Y := Y) (C := C) (H := H) o μ) :
    (∃ ξ : C, ∀ h : H, h • ξ = ξ) ∨ ContainsFreeSubgroup2 H := by
  sorry

universe u

theorem theorem_1_3 {Γ : Type u} {X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] (o : X) (n : ℕ) (hact : IsGeometricAction Γ X)
    (hX : HasFlatRankLE X n)
    (hAB : AdamsBallmannCaprace Γ X hact)
    (hBH : BridsonHaefligerGeometricBounds Γ X)
    (hFT_cyc : FlatTorusTheoremExists Γ X)
    (hSTA2 : STA26FlatRankTwo.{u}) :
    (n ≤ 3 →
      ∀ H : Subgroup Γ,
        ((Subgroup.centralizer (H : Set Γ) : Set Γ).Infinite ∨ HasFiniteBoundaryOrbit H o) →
        IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H) ∧
    (∀ (d : ℕ) (_hd : 1 ≤ d) (A : Subgroup Γ) (_FT : FlatTorusSplitting (X := X) A d),
      n ≤ d + 2 →
      ∀ H : Subgroup Γ, H ≤ Subgroup.normalizer A →
        IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H) := by
  sorry

end StrongTitsCAT0
