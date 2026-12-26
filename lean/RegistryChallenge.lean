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
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Standalone statements and inputs for the strong Tits alternative

The theorem numbers refer to version 1. See README.md for the sources
of the geometric, random-walk and group-theoretic inputs. -/

@[expose] public section

namespace StrongTitsCAT0
open scoped BoundedContinuousFunction

def IsGeodesicSegment {X : Type*} [MetricSpace X] (x y : X) (γ : ℝ → X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = |s - t| * dist x y

def IsUnitGeodesic {X : Type*} [MetricSpace X] (x y : X) (γ : ℝ → X) : Prop :=
  γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Set.Icc (0 : ℝ) (dist x y), ∀ t ∈ Set.Icc (0 : ℝ) (dist x y),
      dist (γ s) (γ t) = |s - t|

def IsGeodesicLine {X : Type*} [MetricSpace X] (σ : ℝ → X) : Prop :=
  ∀ s t : ℝ, dist (σ s) (σ t) = |s - t|

def IsCAT0 (X : Type*) [MetricSpace X] : Prop :=
  (∀ x y : X, ∃ γ : ℝ → X, IsGeodesicSegment x y γ) ∧
  ∀ (x y z : X) (γ η : ℝ → X), IsGeodesicSegment x y γ → IsGeodesicSegment x z η →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      dist (γ t) (η u) ^ 2 ≤
        (t ^ 2 - t * u) * dist x y ^ 2 +
        (u ^ 2 - t * u) * dist x z ^ 2 + t * u * dist y z ^ 2

def IsClosedConvex {X : Type*} [MetricSpace X] (W : Set X) : Prop :=
  IsClosed W ∧
  ∀ x ∈ W, ∀ y ∈ W, ∀ γ : ℝ → X, IsGeodesicSegment x y γ →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ W

def IsFlat {X : Type*} [MetricSpace X] (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → X) : Prop :=
  Isometry f

def HasFlatRankLE (X : Type*) [MetricSpace X] (n : ℕ) : Prop :=
  ∀ d : ℕ, ∀ f : EuclideanSpace ℝ (Fin d) → X, IsFlat d f → d ≤ n

def IsGeometricAction (Γ X : Type*) [Group Γ] [MetricSpace X] [MulAction Γ X] : Prop :=
  IsCAT0 X ∧
  (∀ g : Γ, Isometry (fun x : X => g • x)) ∧
  (∀ K : Set X, IsCompact K → {g : Γ | ((fun x : X => g • x) '' K ∩ K).Nonempty}.Finite) ∧
  ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : Γ, ∃ k ∈ K, g • k = x

def IsEllipticIsometry {X : Type*} [MetricSpace X] (g : X → X) : Prop :=
  Isometry g ∧ ∃ x : X, g x = x

def IsHyperbolicIsometry {X : Type*} [MetricSpace X] (g : X → X) : Prop :=
  Isometry g ∧ ∃ (σ : ℝ → X) (τ : ℝ), IsGeodesicLine σ ∧ 0 < τ ∧ ∀ t : ℝ, g (σ t) = σ (t + τ)

def IsSemisimpleIsometry {X : Type*} [MetricSpace X] (g : X → X) : Prop :=
  IsEllipticIsometry g ∨ IsHyperbolicIsometry g

noncomputable def translationLength {X : Type*} [MetricSpace X] [Nonempty X] (g : X → X) : ℝ :=
  ⨅ x : X, dist x (g x)

def MinSet {Γ X : Type*} [Group Γ] [MetricSpace X] [Nonempty X] [MulAction Γ X]
    (A : Subgroup Γ) : Set X :=
  {x : X | ∀ a : A, dist x (a.1 • x) = translationLength (fun y : X => a.1 • y)}

def IsVirtuallyAbelian (G : Type*) [Group G] : Prop :=
  ∃ A : Subgroup G, (∀ x y : A, x * y = y * x) ∧ A.FiniteIndex

def ContainsFreeSubgroup2 (G : Type*) [Group G] : Prop :=
  ∃ f : FreeGroup (Fin 2) →* G, Function.Injective f

def SatisfiesSTA (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H

noncomputable def leftTranslateDisc {G : Type*} [Group G] (g : G)
    (f : @BoundedContinuousFunction G ℂ ⊥ _) :
    @BoundedContinuousFunction G ℂ ⊥ _ :=
  letI : TopologicalSpace G := ⊥
  f.compContinuous ⟨fun x => g⁻¹ * x, continuous_bot⟩

def IsAmenableGroup (G : Type*) [Group G] : Prop :=
  letI : TopologicalSpace G := ⊥
  ∃ m : (G →ᵇ ℂ) →ₗ[ℂ] ℂ,
    m (BoundedContinuousFunction.const G 1) = 1 ∧
    (∀ f : G →ᵇ ℂ, (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
      0 ≤ (m f).re ∧ (m f).im = 0) ∧
    ∀ (g : G) (f : G →ᵇ ℂ), m (leftTranslateDisc g f) = m f

def AdamsBallmannCaprace (Γ X : Type*) [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (_hact : IsGeometricAction Γ X) : Prop :=
  ∀ H : Subgroup Γ, IsAmenableGroup H → IsVirtuallyAbelian H

structure FinSuppProb (G : Type*) where
  supp : Finset G
  weight : G → ℝ
  nonneg : ∀ g, 0 ≤ weight g
  support_subset : ∀ g, g ∉ supp → weight g = 0
  sum_eq_one : ∑ g ∈ supp, weight g = 1

def FinSuppProb.IsSymmetric {G : Type*} [Group G] (μ : FinSuppProb G) : Prop :=
  ∀ g : G, μ.weight g⁻¹ = μ.weight g

def FinSuppProb.IsGenerating {G : Type*} [Group G] (μ : FinSuppProb G) : Prop :=
  Subgroup.closure {g : G | 0 < μ.weight g} = ⊤

def walkProd {G : Type*} [Group G] {n : ℕ} (v : Fin n → G) : G :=
  (List.ofFn v).prod

def pathWeight {G : Type*} (μ : FinSuppProb G) {n : ℕ} (v : Fin n → μ.supp) : ℝ :=
  ∏ i : Fin n, μ.weight (v i).1

noncomputable def walkExpectedDist {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (μ : FinSuppProb G) (o : X) (n : ℕ) : ℝ :=
  ∑ v : Fin n → μ.supp, pathWeight μ v * dist o ((walkProd (fun i => (v i).1)) • o)

def HasPositiveDrift (G X : Type*) [Group G] [MetricSpace X] [MulAction G X]
    (μ : FinSuppProb G) (o : X) : Prop :=
  ∃ ℓ : ℝ, 0 < ℓ ∧
    Filter.Tendsto (fun n : ℕ => walkExpectedDist μ o n / (n : ℝ)) Filter.atTop (nhds ℓ)

@[ext]
structure GeodesicRay {X : Type*} [MetricSpace X] (o : X) where
  toFun : NNReal → X
  map_zero' : toFun 0 = o
  dist_eq : ∀ s t : NNReal, dist (toFun s) (toFun t) = |(s : ℝ) - (t : ℝ)|
instance {X : Type*} [MetricSpace X] {o : X} : CoeFun (GeodesicRay o) (fun _ => NNReal → X) where
  coe := GeodesicRay.toFun

def GeodesicRay.toContinuousMap {X : Type*} [MetricSpace X] {o : X} (ξ : GeodesicRay o) :
    C(NNReal, X) :=
  ⟨ξ.toFun, (LipschitzWith.of_dist_le_mul (K := 1) fun s t => by
    rw [ξ.dist_eq, NNReal.coe_one, one_mul, NNReal.dist_eq]).continuous⟩
instance {X : Type*} [MetricSpace X] {o : X} : TopologicalSpace (GeodesicRay o) :=
  TopologicalSpace.induced GeodesicRay.toContinuousMap inferInstance

noncomputable def titsAngle {X : Type*} [MetricSpace X] {o : X}
    (ξ η : GeodesicRay o) : ℝ :=
  2 * Real.arcsin (⨆ t : Set.Ioi (0 : ℝ),
    dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1))

def BoundaryFixes {G X : Type*} [Group G] [MetricSpace X] [MulAction G X] {o : X}
    (g : G) (ξ : GeodesicRay o) : Prop :=
  ∃ C : ℝ, ∀ t : NNReal, dist (ξ t) (g • ξ t) ≤ C

def FixesBoundaryPoint (G : Type*) {X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (o : X) : Prop :=
  ∃ ξ : GeodesicRay o, ∀ g : G, BoundaryFixes g ξ

def HasFiniteBoundaryOrbit (H : Type*) {X : Type*} [Group H] [MetricSpace X] [MulAction H X]
    (o : X) : Prop :=
  ∃ F : Finset (GeodesicRay o), F.Nonempty ∧
    ∀ (h : H) (ξ : GeodesicRay o), ξ ∈ F →
      ∃ η ∈ F, ∃ C : ℝ, ∀ t : NNReal, dist (η t) (h • ξ t) ≤ C

structure CompleteCAT1MetricGraph (C : Type*) [MetricSpace C] where
  complete : CompleteSpace C
  is_length_space : ∀ (x y : C) (ε : ℝ), 0 < ε →
    ∃ α : ℝ → C, ContinuousOn α (Set.Icc (0 : ℝ) 1) ∧ α 0 = x ∧ α 1 = y ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, dist x (α s) + dist (α s) y ≤ dist x y + ε
  unique_geod : ∀ x y : C, dist x y < Real.pi →
    (∃ γ : ℝ → C, IsUnitGeodesic x y γ) ∧
    ∀ γ₁ γ₂ : ℝ → C, IsUnitGeodesic x y γ₁ → IsUnitGeodesic x y γ₂ →
      ∀ t ∈ Set.Icc (0 : ℝ) (dist x y), γ₁ t = γ₂ t
  alphaMin : ℝ
  alphaMin_pos : 0 < alphaMin
  vertices : Set C
  vertices_sep : ∀ u ∈ vertices, ∀ v ∈ vertices, u ≠ v → alphaMin ≤ dist u v
  open_edge : ∀ (p : ℝ → C) (len : ℝ),
    0 < len → len < Real.pi / 2 →
    (∀ s ∈ Set.Icc (0 : ℝ) len, ∀ t ∈ Set.Icc (0 : ℝ) len, dist (p s) (p t) = |s - t|) →
    (∀ t ∈ Set.Ioo (0 : ℝ) len, p t ∉ vertices) →
    IsOpen (p '' Set.Ioo (0 : ℝ) len)

structure TitsBoundaryComponent {X : Type*} [MetricSpace X] (o : X) (C : Type*) [MetricSpace C] where
  embed : C → GeodesicRay o
  inj : Function.Injective embed
  cont : Continuous embed
  connected : ConnectedSpace C
  closed : ∀ (x : C) (ξ : GeodesicRay o), titsAngle (embed x) ξ < Real.pi →
    ξ ∈ Set.range embed
  short : ∀ x y : C, titsAngle (embed x) (embed y) < Real.pi →
    dist x y = titsAngle (embed x) (embed y)
  angle_le : ∀ x y : C, titsAngle (embed x) (embed y) ≤ dist x y
open MeasureTheory
noncomputable scoped instance geodesicRayMeasurableSpace {Y : Type*} [MetricSpace Y] {o : Y} :
    MeasurableSpace (GeodesicRay o) := borel _

structure RawLaws (H : Type*) {Y : Type*} [Group H] [MetricSpace Y] [MulAction H Y]
    (o : Y) (S : Set (GeodesicRay o)) where
  ν : Measure (GeodesicRay o)
  prob : IsProbabilityMeasure ν
  support : ν.support = S
  S_inv : ∀ (h : H) (ξ : GeodesicRay o), ξ ∈ S →
    ∃ η ∈ S, ∃ B : ℝ, ∀ t : NNReal, dist (η t) (h • ξ t) ≤ B
  M : Set (GeodesicRay o)
  M_nonempty : M.Nonempty
  M_sub_S : M ⊆ S
  M_compact : IsCompact M
  M_inv : ∀ (h : H) (ξ : GeodesicRay o), ξ ∈ M →
    ∃ η ∈ M, ∃ B : ℝ, ∀ t : NNReal, dist (η t) (h • ξ t) ≤ B
  thetaM : ℝ
  thetaM_ge : Real.pi / 2 ≤ thetaM
  ae_const : ∀ x ∈ M, ∀ᵐ z ∂ν, titsAngle x z = thetaM
  ae_antipodal : ∀ᵐ p ∂ν.prod ν, titsAngle p.1 p.2 = Real.pi
  ae_realized_M : ¬ ContainsFreeSubgroup2 H → Real.pi / 2 < thetaM →
    ∀ᵐ p ∂ν.prod ν, ∀ r ∈ Set.Icc (Real.pi - thetaM) thetaM,
      ∃ q ∈ M, titsAngle p.1 q = r ∧ titsAngle q p.2 = Real.pi - r
  ae_realized_S : ¬ ContainsFreeSubgroup2 H →
    ∀ᵐ p ∂ν.prod ν, ∀ r ∈ Set.Icc (0 : ℝ) Real.pi,
      ∃ q ∈ S, titsAngle p.1 q = r ∧ titsAngle q p.2 = Real.pi - r

structure WalkLaw (H : Type*) where
  mass : H → ℝ
  nonneg : ∀ h, 0 ≤ mass h
  total : HasSum mass 1

def WalkLaw.Admissible {H Y : Type*} [Group H] [MetricSpace Y] [MulAction H Y]
    (μ : WalkLaw H) (o : Y) : Prop :=
  (∀ h, μ.mass h⁻¹ = μ.mass h) ∧ Subgroup.closure {h | 0 < μ.mass h} = ⊤ ∧
  Summable (fun h : H => μ.mass h * dist o (h • o)) ∧
  ∃ (a : ℕ → ℝ) (ℓ : ℝ), 0 < ℓ ∧
    (∀ n, HasSum (fun v : Fin n → H => (∏ i, μ.mass (v i)) * dist o (walkProd v • o)) (a n)) ∧
    Filter.Tendsto (fun n : ℕ => a n / n) Filter.atTop (nhds ℓ)

def WalkLaw.hittingSupport {H Y : Type*} [Group H] [MetricSpace Y] [MulAction H Y]
    (μ : WalkLaw H) (o : Y) : Set (GeodesicRay o) :=
  {ξ | ∀ R : NNReal, ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧
    ∀ᶠ n : ℕ in Filter.atTop, ∃ paths : Finset (Fin n → H),
      b < ∑ v ∈ paths, ∏ i, μ.mass (v i) ∧
      ∀ v ∈ paths, ∃ γ : ℝ → Y, (let y := walkProd v • o;
        IsGeodesicSegment o y γ ∧ (R : ℝ) < dist o y ∧
        dist (γ ((R : ℝ) / dist o y)) (ξ R) < ε)}

def WalkBoundaryTheorems (H Y : Type*) [Group H] [MetricSpace Y] [MulAction H Y] : Prop :=
  ∀ (o : Y) (μ : WalkLaw H), IsCAT0 Y → (∀ h : H, Isometry (fun y : Y => h • y)) →
    μ.Admissible o → ¬ ContainsFreeSubgroup2 H →
    Nonempty (RawLaws H o (μ.hittingSupport o))

abbrev SphereVec (d : ℕ) := {v : EuclideanSpace ℝ (Fin d) // ‖v‖ = 1}

noncomputable def sphereDist {d : ℕ} (u v : SphereVec d) : ℝ :=
  Real.arccos (inner ℝ u.1 v.1)

def applyOrth {d : ℕ} (w : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (u : SphereVec d) : SphereVec d :=
  ⟨w u.1, by simpa using u.2⟩

def IsOrthoReflection {d : ℕ}
    (r : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ α : EuclideanSpace ℝ (Fin d), α ≠ 0 ∧
    ∀ v, r v = v - (2 * inner ℝ v α / ‖α‖ ^ 2) • α

def IsWallNormal {d : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (α : EuclideanSpace ℝ (Fin d)) : Prop :=
  α ≠ 0 ∧ ∃ r ∈ W, ∀ v, r v = v - (2 * inner ℝ v α / ‖α‖ ^ 2) • α

def IsFiniteReflectionGroup {d : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))) : Prop :=
  Finite W ∧
  W = Subgroup.closure {r | r ∈ W ∧ IsOrthoReflection r} ∧
  ∀ v : EuclideanSpace ℝ (Fin d), (∀ w ∈ W, w v = v) → v = 0

def IsRegularVec {d : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (v₀ : SphereVec d) : Prop :=
  ∀ α, IsWallNormal W α → inner ℝ v₀.1 α ≠ 0

def modelChamber {d : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (v₀ : SphereVec d) : Set (SphereVec d) :=
  {u | ∀ α, IsWallNormal W α → 0 ≤ inner ℝ v₀.1 α → 0 ≤ inner ℝ u.1 α}

def IsSphericallyConvex {d : ℕ} (K : Set (SphereVec d)) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, u.1 + v.1 ≠ 0 →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w : SphereVec d,
      (∃ c : ℝ, 0 < c ∧ w.1 = c • ((1 - t) • u.1 + t • v.1)) → w ∈ K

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
  d_i : Fin k → ℕ
  d_i_spec : ∀ i : Fin k, @HasFlatRankLE (X_i i) (instMetric i) (d_i i + 1)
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

def BridsonHaefligerGeometricBounds (Γ X : Type*) [Group Γ] [MetricSpace X] [MulAction Γ X] :
    Prop :=
  (∃ k₀ : ℕ, 0 < k₀ ∧ ∀ g : Γ, (∃ m : ℕ, 0 < m ∧ g ^ m = 1) → ∃ m : ℕ, 0 < m ∧ m ≤ k₀ ∧ g ^ m = 1) ∧
  (∀ g : Γ, IsSemisimpleIsometry (fun x : X => g • x))

def WalkDuality (Γ X : Type*) [Group Γ] [MetricSpace X] [MulAction Γ X] : Prop :=
  ∀ (H : Subgroup Γ) (o : X) (μ : FinSuppProb H), Group.FG H → ¬ IsAmenableGroup H →
    μ.IsSymmetric → μ.IsGenerating → HasPositiveDrift H X μ o →
    ∀ ε : ℝ, 0 < ε → ∃ g : H,
      0 < dist o (g • o) ∧ (2 - ε) * dist o (g • o) ≤ dist o ((g ^ 2) • o)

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

def HasCoveringDimLE (K : Type*) [TopologicalSpace K] (d : ℕ) : Prop :=
  letI := Classical.propDecidable
  ∀ (m : ℕ) (U : Fin m → Set K),
    (∀ i, IsOpen (U i)) → (∀ x : K, ∃ i, x ∈ U i) →
    ∃ (n : ℕ) (V : Fin n → Set K),
      (∀ j, IsOpen (V j)) ∧ (∀ x : K, ∃ j, x ∈ V j) ∧
      (∀ j, ∃ i, V j ⊆ U i) ∧
      ∀ x : K, (Finset.univ.filter fun j : Fin n => x ∈ V j).card ≤ d + 1

namespace CarrierPeriod

abbrev Plane := EuclideanSpace ℝ (Fin 2)

abbrev HalfPlane := {z : Plane // 0 ≤ z 1}

noncomputable def xy (x h : ℝ) : Plane := !₂[x, h]

def origin : HalfPlane := ⟨0, by simp⟩

noncomputable def shift (s : ℝ) (z : HalfPlane) : HalfPlane :=
  ⟨z.val + xy s 0, by simpa [xy] using z.property⟩
variable {Y : Type*} [MetricSpace Y]

def Periodic (H : HalfPlane → Y) : Prop :=
  ∃ (a : Y ≃ᵢ Y) (τ : ℝ), 0 < τ ∧ ∀ z, a (H z) = H (shift τ z)

def branchDirections (H : HalfPlane → Y) : Set Plane :=
  {v | ‖v‖ = 1 ∧ ∃ hv : 0 < v 1, ∃ (ε : ℝ) (α : ℝ → GeodesicRay (H origin)),
    0 < ε ∧ ε ≤ Real.pi ∧
    (∀ t : NNReal, α 0 t = H ⟨(t : ℝ) • v, by
      simpa using mul_nonneg t.property hv.le⟩) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) ε, ∀ s ∈ Set.Icc (0 : ℝ) ε,
      titsAngle (α r) (α s) = |r - s|) ∧
    ∀ r ∈ Set.Ioc (0 : ℝ) ε, ∃ t : NNReal, α r t ∉ Set.range H}

def ParallelBound (Y : Type*) [MetricSpace Y] (Λ : ℝ) : Prop :=
  ∀ f₁ f₂ : Plane → Y, IsFlat 2 f₁ → IsFlat 2 f₂ →
    (∃ C : ℝ, ∀ u, dist (f₁ u) (f₂ u) ≤ C) →
    Metric.infDist (f₁ 0) (Set.range f₂) ≤ Λ
end CarrierPeriod
open CarrierPeriod

namespace RankTwo
variable {Y : Type*} [MetricSpace Y] {o : Y}

def DimOneLE (o : Y) : Prop :=
  ∀ (K : Type) [MetricSpace K] [CompactSpace K] (f : K → GeodesicRay o),
    Function.Injective f →
    (∀ x : K, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y, dist x y < δ → titsAngle (f x) (f y) < ε) →
    HasCoveringDimLE K 1

def ideal (o : Y) (A : Set Y) : Set (GeodesicRay o) :=
  {ξ | ∃ C : ℝ, ∀ t : NNReal, ∃ y ∈ A, dist (ξ t) y ≤ C}

def Ends (c : ℝ → Y) (p q : GeodesicRay o) : Prop :=
  (∃ B : ℝ, ∀ t : NNReal, dist (p t) (c t) ≤ B) ∧
  (∃ B : ℝ, ∀ t : NNReal, dist (q t) (c (-(t : ℝ))) ≤ B)

def Translates (g : Y → Y) (c : ℝ → Y) : Prop :=
  IsGeodesicLine c ∧ ∃ τ : ℝ, 0 < τ ∧ ∀ t, g (c t) = c (t + τ)

def Along (c : ℝ → Y) (a : ℝ) (F : Plane → Y) : Prop :=
  IsFlat 2 F ∧ (∀ t, Metric.infDist (c t) (Set.range F) ≤ a) ∧
  ∀ x ∈ Set.range F, ∃ l : ℝ → Y, IsGeodesicLine l ∧ l 0 = x ∧
    ∃ B : ℝ, ∀ t, dist (l t) (c t) ≤ B

def LocalArc (α : ℝ → GeodesicRay o) (L : ℝ) : Prop :=
  0 < L ∧ Set.InjOn α (Set.Icc 0 L) ∧ ∀ t ∈ Set.Icc (0 : ℝ) L,
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc (0 : ℝ) L, ∀ u ∈ Set.Icc (0 : ℝ) L,
      |s - t| < δ → |u - t| < δ → titsAngle (α s) (α u) = |s - u|

def Approaches (σ : Set (GeodesicRay o)) (ξ η : GeodesicRay o) : Prop :=
  ξ ∈ σ ∧ η ∈ σ ∧ titsAngle ξ η = Real.pi ∧
    ∃ (L : ℕ → ℝ) (α : ℕ → ℝ → GeodesicRay o),
      (∀ n, LocalArc (α n) (L n) ∧ α n 0 = ξ ∧ α n (L n) ∈ σ ∧
        ∀ t ∈ Set.Ioo 0 (L n), α n t ∉ σ) ∧
      Filter.Tendsto L Filter.atTop (nhds Real.pi) ∧
      Filter.Tendsto (fun n => titsAngle (α n (L n)) η) Filter.atTop (nhds 0)

def BranchAt (c : ℝ → Y) (p q : GeodesicRay o) (a β : ℝ) : Prop :=
  ∃ (F : Plane → Y) (D : HalfPlane → Y) (l : ℝ → Y),
    Along c a F ∧ Isometry D ∧ (∀ t, l t = D ⟨xy t 0, by simp [xy]⟩) ∧
    Set.range l ⊆ Set.range F ∧
    ideal o (Set.range D) ∩ ideal o (Set.range F) = ideal o (Set.range l) ∧
    ∃ u v : GeodesicRay o, Ends l u v ∧
      β = min (min (titsAngle p u) (titsAngle p v)) (min (titsAngle q u) (titsAngle q v))

def Equator (p q : GeodesicRay o) : Set (GeodesicRay o) :=
  {x | titsAngle p x = Real.pi / 2 ∧ titsAngle q x = Real.pi / 2}

def HittingSupport {H : Type*} [Group H] [MulAction H Y] (o : Y) (μ : FinSuppProb H) :
    Set (GeodesicRay o) := by
  classical
  exact {ξ | ∀ R : NNReal, ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧
    ∀ᶠ n : ℕ in Filter.atTop, b ≤ ∑ v : Fin n → μ.supp,
      if ∃ γ : ℝ → Y, (let y := walkProd (fun i => (v i).1) • o;
          IsGeodesicSegment o y γ ∧ (R : ℝ) < dist o y ∧
          dist (γ ((R : ℝ) / dist o y)) (ξ R) < ε) then pathWeight μ v else 0}

def PowerPiConvergence (H Y : Type*) [Group H] [MetricSpace Y] [MulAction H Y] : Prop :=
  ∀ [ProperSpace Y], IsCAT0 Y → (∀ h : H, Isometry (fun y : Y => h • y)) →
    ∀ (g : H) (c : ℝ → Y), Translates (fun y : Y => g • y) c →
    ∀ (o : Y) (p q : GeodesicRay o), Ends c p q →
    ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ (x y : GeodesicRay o) (v : ℕ → GeodesicRay o),
    (∀ n, ∃ B : ℝ, ∀ t : NNReal, dist (v n t) (g ^ ψ n • x t) ≤ B) →
    Filter.Tendsto v Filter.atTop (nhds y) → titsAngle p y + titsAngle q x ≤ Real.pi

structure BoundaryGeometry (Y : Type*) [MetricSpace Y] : Prop where
  proper : ProperSpace Y
  cat : IsCAT0 Y
  tripod : ∀ (o : Y), DimOneLE o → ∀ x y z : GeodesicRay o,
    titsAngle x y + titsAngle x z + titsAngle y z < 2 * Real.pi →
    ∃ m : GeodesicRay o, titsAngle x y = titsAngle x m + titsAngle y m ∧
      titsAngle x z = titsAngle x m + titsAngle z m ∧
      titsAngle y z = titsAngle y m + titsAngle z m
  aligned : ∀ (o : Y) (x y a b : GeodesicRay o), titsAngle x y < Real.pi →
    titsAngle x y = titsAngle x a + titsAngle y a →
    titsAngle x y = titsAngle x b + titsAngle y b →
    titsAngle a b = |titsAngle x a - titsAngle x b|
  ends : ∀ (o : Y) (c : ℝ → Y), IsGeodesicLine c →
    ∃ p q : GeodesicRay o, Ends c p q ∧ titsAngle p q = Real.pi
  extract : ∀ (o : Y), DimOneLE o → ∀ (g : Y ≃ᵢ Y) (c : ℝ → Y),
    Translates g c → ∀ (p q : GeodesicRay o), Ends c p q →
    ∀ (a : ℝ) (F : Plane → Y), 0 ≤ a → Along c a F →
    ∀ ξ η : GeodesicRay o, Approaches (ideal o (Set.range F)) ξ η →
    0 < titsAngle p ξ → titsAngle p ξ < Real.pi / 2 → BranchAt c p q a (titsAngle p ξ)
  nonaccumulation : ∀ (o : Y) (g : Y ≃ᵢ Y) (c : ℝ → Y), Translates g c →
    ∀ (p q : GeodesicRay o), Ends c p q →
    ∀ a : ℝ, 0 ≤ a → (∃ Λ : ℝ, 0 ≤ Λ ∧ ParallelBound Y Λ) →
    ∀ β : ℕ → ℝ, (∀ n, 0 < β n ∧ β n < Real.pi / 2 ∧ BranchAt c p q a (β n)) →
      ¬ Filter.Tendsto β Filter.atTop (nhds 0)

structure SupportInput (H Y : Type*) [Group H] [MetricSpace Y] [MulAction H Y] : Prop where
  pi_convergence : PowerPiConvergence H Y
  walk : ∀ [ProperSpace Y], IsCAT0 Y → (∀ h : H, Isometry (fun y : Y => h • y)) →
    ∀ (o : Y) (μ : FinSuppProb H), Group.FG H → μ.IsSymmetric → μ.IsGenerating →
    HasPositiveDrift H Y μ o → ¬ ContainsFreeSubgroup2 H →
    Nonempty (RawLaws H o (HittingSupport o μ))

def CocompactIsometries (Y : Type*) [MetricSpace Y] : Prop :=
  ∃ K : Set Y, IsCompact K ∧ ∀ x : Y, ∃ φ : Y ≃ᵢ Y, ∃ y ∈ K, φ y = x

structure FactorGeometry (Y : Type*) [MetricSpace Y] : Prop where
  boundary : BoundaryGeometry Y
  kleiner : IsCAT0 Y → CocompactIsometries Y → HasFlatRankLE Y 2 → ∀ o : Y, DimOneLE o
  strip : IsCAT0 Y → ∀ f₁ f₂ : Plane → Y, IsFlat 2 f₁ → IsFlat 2 f₂ →
    (∃ C : ℝ, ∀ u, dist (f₁ u) (f₂ u) ≤ C) → ∀ R : ℝ, 0 < R →
    2 * R ≤ Metric.infDist (f₁ 0) (Set.range f₂) →
    ∃ e : EuclideanSpace ℝ (Fin 3) → Y,
      ∀ v w, ‖v‖ ≤ R → ‖w‖ ≤ R → dist (e v) (e w) = dist v w
end RankTwo

structure ProductCaseOneInputs.{u} : Prop where
  sta26_full_angle_range : ∀ {H : Type u} [Group H] {Y : Type} [MetricSpace Y]
      [ProperSpace Y] [MulAction H Y] (μ : FinSuppProb H) (o : Y),
    Group.FG H → ¬ IsAmenableGroup H → IsCAT0 Y → (∀ h : H, Isometry (fun y : Y => h • y)) →
    μ.IsSymmetric → μ.IsGenerating → HasPositiveDrift H Y μ o → ¬ ContainsFreeSubgroup2 H →
    ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ ξ η : GeodesicRay o, titsAngle ξ η = θ
  mcf26_building : ∀ {H : Type u} [Group H] {Y : Type} [MetricSpace Y]
      [ProperSpace Y] [MulAction H Y] (μ : FinSuppProb H) (o : Y),
    Group.FG H → ¬ IsAmenableGroup H → IsCAT0 Y → (∀ h : H, Isometry (fun y : Y => h • y)) →
    μ.IsSymmetric → μ.IsGenerating → HasPositiveDrift H Y μ o →
    IsThickSphericalBuilding (GeodesicRay o) titsAngle → ContainsFreeSubgroup2 H
open scoped Classical in

def KestenSpectralEstimate (Γ : Type*) [Group Γ] : Prop :=
  ∀ (H : Subgroup Γ) (μ : FinSuppProb H),
    Group.FG H → ¬ IsAmenableGroup H → μ.IsSymmetric → μ.IsGenerating →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (n : ℕ) (h : H),
      (∑ v : Fin n → μ.supp with walkProd (fun i => (v i).1) = h, pathWeight μ v) ≤ ρ ^ n

structure ProductTheoremInputs.{u} (Γ : Type u) (X : Type*) [Group Γ] [MetricSpace X]
    [ProperSpace X] [Nonempty X] [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (S : ProductSplittingData Γ X) where
  hAB : AdamsBallmannCaprace Γ X hact
  hBH : BridsonHaefligerGeometricBounds Γ X
  tits_linear_eucl : ∀ (r : ℕ) (H : Type u) [Group H] (act : MulAction H (EuclideanSpace ℝ (Fin r))),
    Group.FG H → (∀ h : H, Isometry (fun v : EuclideanSpace ℝ (Fin r) => act.smul h v)) →
    ¬ ContainsFreeSubgroup2 H →
    IsAmenableGroup (H ⧸ actionKernel H act)
  kesten : KestenSpectralEstimate Γ
  bh99_prod_semisimple : ∀ (g : S.Γ₀) (i : Fin S.k),
    IsSemisimpleIsometry (fun x : X => g.1 • x) →
    @IsSemisimpleIsometry (S.X_i i) (S.instMetric i) (fun x => (S.act_i i).smul g x)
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
  case_one : ProductCaseOneInputs.{u}
  orbit_duality : WalkDuality Γ X
  geom : ∀ i : Fin S.k, @RankTwo.FactorGeometry (S.X_i i) (S.instMetric i)
  support : ∀ (i : Fin S.k) (H : Subgroup S.Γ₀),
    letI := S.instMetric i
    letI : MulAction H (S.X_i i) :=
      { smul := fun h x => (S.act_i i).smul h.1 x
        one_smul := fun x => (S.act_i i).one_smul x
        mul_smul := fun a b x => (S.act_i i).mul_smul a.1 b.1 x }
    RankTwo.SupportInput H (S.X_i i)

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
instance centralizerSubgroupNormal {Γ : Type*} [Group Γ] (A : Subgroup Γ) :
    (A.subgroupOf (Subgroup.centralizer (A : Set Γ))).Normal where
  conj_mem := by
    intro n hn g
    change (g.1 * n.1 * g.1⁻¹) ∈ A
    have hcomm : n.1 * g.1 = g.1 * n.1 := g.2 n.1 hn
    have heq : g.1 * n.1 * g.1⁻¹ = n.1 := by rw [← hcomm, mul_inv_cancel_right]
    rw [heq]
    exact hn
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

def FlatTorusTheoremExists (Γ X : Type*) [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] : Prop :=
  ∀ c : Γ, IsHyperbolicIsometry (fun x : X => c • x) →
    Nonempty (FlatTorusSplitting (X := X) (Subgroup.zpowers c) 1)

def STA26FlatRankTwo.{u} : Prop :=
  ∀ (Q : Type u) (Y : Type) [Group Q] [MetricSpace Y] [ProperSpace Y] [Nonempty Y]
    [MulAction Q Y], IsGeometricAction Q Y → HasFlatRankLE Y 2 → SatisfiesSTA Q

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

def HasAsymptoticConeCompactDimLE {X : Type*} [MetricSpace X] (W : Set X) (d : ℕ) : Prop :=
  ∀ (ω : Ultrafilter ℕ), (∀ s : Set ℕ, s.Finite → s ∉ (ω : Filter ℕ)) →
    ∀ (r : ℕ → ℝ) (star : ℕ → W) (Z : Type) [MetricSpace Z] (cls : (ℕ → W) → Z),
      IsAsymptoticCone W ω r star Z cls →
      ∀ K : Set Z, IsCompact K → HasCoveringDimLE K d

def IsAsymptoticSubset {X : Type*} [MetricSpace X] (W : Set X)
    (K : Type*) [MetricSpace K] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ S : Finset K,
    ∃ (r : ℝ) (φ : K → X), 1 / ε ≤ r ∧ (∀ x ∈ S, φ x ∈ W) ∧
      ∀ x ∈ S, ∀ y ∈ S, |r⁻¹ * dist (φ x) (φ y) - dist x y| < ε

structure TransverseInputs.{u,v} (Γ : Type u) (X : Type v) [Group Γ] [MetricSpace X]
    [ProperSpace X] [MulAction Γ X] (_hact : IsGeometricAction Γ X) : Prop where
  kesten : KestenSpectralEstimate Γ
  sta26_full_angle : ∀ (H : Subgroup Γ) (Y : Type v) [MetricSpace Y] [ProperSpace Y]
    [MulAction H Y] (o : Y) (μ : FinSuppProb H),
    Group.FG H → IsCAT0 Y → (∀ h : H, Isometry (fun y : Y => h • y)) →
    μ.IsSymmetric → μ.IsGenerating → HasPositiveDrift H Y μ o → ¬ ContainsFreeSubgroup2 H →
    ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ ξ η : GeodesicRay o, titsAngle ξ η = θ

structure CarrierExternalInputs (Γ X : Type*) [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] (hact : IsGeometricAction Γ X) (W : Set X) where
  hAB : AdamsBallmannCaprace Γ X hact
  hBH : BridsonHaefligerGeometricBounds Γ X
  kleiner_thm_C : ∀ n : ℕ, HasFlatRankLE X n → HasAsymptoticConeCompactDimLE (Set.univ : Set X) n
  kl20_dim_of_asymp_subset : ∀ (W' : Set X) (d : ℕ) (K : Type) [MetricSpace K] [CompactSpace K],
    IsAsymptoticSubset W' K →
    HasAsymptoticConeCompactDimLE W' d → HasCoveringDimLE K d
  kl20_cone_is_asymp_subset : ∀ (W' : Set X) (ω : Ultrafilter ℕ),
    (∀ s : Set ℕ, s.Finite → s ∉ (ω : Filter ℕ)) →
    ∀ (r : ℕ → ℝ) (star : ℕ → W') (Z : Type) [MetricSpace Z] (cls : (ℕ → W') → Z),
      IsAsymptoticCone W' ω r star Z cls →
      ∀ K : Set Z, IsCompact K → IsAsymptoticSubset W' K
  hurewicz_prod : ∀ (k n : ℕ) (K : Type) [MetricSpace K] [CompactSpace K] [Nonempty K],
    k ≤ n →
    HasCoveringDimLE ({v : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, v i ∈ Set.Icc (0 : ℝ) 1} × K) n →
    HasCoveringDimLE K (n - k)
  unit_cube3_not_dim2 : ¬ HasCoveringDimLE ({v : EuclideanSpace ℝ (Fin 3) | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1}) 2
  bh99_flat_strip_2 : ∀ (W_inf : Set X), IsClosedConvex W_inf →
    ∀ (f₁ f₂ : EuclideanSpace ℝ (Fin 2) → X), IsFlat 2 f₁ → IsFlat 2 f₂ →
      Set.range f₁ ⊆ W_inf → Set.range f₂ ⊆ W_inf →
      (∃ C : ℝ, ∀ u, dist (f₁ u) (f₂ u) ≤ C) →
      ∃ e : EuclideanSpace ℝ (Fin 3) → X,
        (∀ v w, (∀ i : Fin 3, v i ∈ Set.Icc (0 : ℝ) (Metric.infDist (f₁ 0) (Set.range f₂))) →
                (∀ i : Fin 3, w i ∈ Set.Icc (0 : ℝ) (Metric.infDist (f₁ 0) (Set.range f₂))) →
                e v ∈ W_inf ∧ dist (e v) (e w) = dist v w)
  bh99_line_parallel_split : ∀ (H' : Subgroup Γ) (σ : ℝ → X),
    IsGeodesicLine σ →
    (∀ h : H', ∃ C : ℝ, ∀ t : ℝ, dist (σ t) (h.1 • σ t) ≤ C) →
    ∃ (Y : Set X) (y₀ : Y) (e : ℝ → Y → X) (β : H' →* Multiplicative ℝ) (actY : MulAction H' Y),
      IsClosedConvex Y ∧ y₀.1 = σ 0 ∧
      (∀ t : ℝ, e t y₀ = σ t) ∧
      (∀ y : Y, e 0 y = y.1) ∧
      (∀ t₁ t₂ (y₁ y₂ : Y), dist (e t₁ y₁) (e t₂ y₂) ^ 2 = (t₁ - t₂) ^ 2 + dist y₁.1 y₂.1 ^ 2) ∧
      (∀ (h : H') t (y : Y), h.1 • e t y = e (t + Multiplicative.toAdd (β h)) (actY.smul h y))
  transverse : TransverseInputs Γ X hact
  orbit_duality : WalkDuality Γ X
  boundary : W.Nonempty → IsClosedConvex W → RankTwo.BoundaryGeometry W
  support : W.Nonempty → IsClosedConvex W →
    ∀ (H : Subgroup Γ) [MulAction H W], RankTwo.SupportInput H W

universe u

/-- Theorem 2.4. Let a countable group act isometrically on a proper CAT(0)
space and let a symmetric generating walk of finite first moment have positive
drift. Suppose its hitting support lies in a Tits component with the specified
complete metric graph geometry, separated marked vertices and open short
vertex-free arcs. Given the external random-walk facts, the action fixes a
point there or the group contains a nonabelian free subgroup. -/
theorem theorem_2_4 {Y C H : Type*} [MetricSpace Y] [ProperSpace Y] [MetricSpace C]
    [Group H] [Countable H] [MulAction H Y] (o : Y)
    (hY : IsCAT0 Y) (hiso : ∀ h : H, Isometry (fun y : Y => h • y))
    (μ : WalkLaw H) (hμ : μ.Admissible o) (hG : CompleteCAT1MetricGraph C)
    (E : TitsBoundaryComponent o C) (hS : μ.hittingSupport o ⊆ Set.range E.embed)
    (hwalk : WalkBoundaryTheorems H Y) :
    (∃ ξ : C, ∀ h : H, BoundaryFixes h (E.embed ξ)) ∨ ContainsFreeSubgroup2 H := by
  sorry

/-- Theorem 1.2 / 3.1. A geometric action on a nonempty proper CAT(0) space
with the indicated closed convex equivariant product embedding, preserved
factorwise by a finite-index normal subgroup, satisfies the strong Tits alternative
given the external inputs. Alongside a Euclidean part, factors are unbounded
proper CAT(0) spaces with the specified rank-at-most-two or thick spherical
building boundary condition. Projections need not be discrete. -/
theorem theorem_1_2 {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (S : ProductSplittingData Γ X)
    (hIn : ProductTheoremInputs Γ X hact S) :
    SatisfiesSTA Γ := by
  sorry

/-- Theorem 1.3 / 4.3. Assume a geometric action on a nonempty proper CAT(0)
space of flat rank at most n and the stated group, flat-torus and rank-two
inputs. For n ≤ 3 an infinite centralizer or a finite visual boundary orbit
suffices. In any rank the normalizer criterion assumes the given Min(A)
splitting for a free abelian lattice of rank d ≥ 1 and either n ≤ d + 2
or product data with the specified inputs for the transverse quotient action. -/
theorem theorem_1_3_general_splitting {Γ : Type u} {X : Type*} [Group Γ] [MetricSpace X]
    [ProperSpace X] [Nonempty X] [MulAction Γ X] (o : X) (n : ℕ) (hact : IsGeometricAction Γ X)
    (hX : HasFlatRankLE X n)
    (hAB : AdamsBallmannCaprace Γ X hact)
    (hBH : BridsonHaefligerGeometricBounds Γ X)
    (hFT_cyc : FlatTorusTheoremExists Γ X)
    (hSTA2 : STA26FlatRankTwo.{u}) :
    (n ≤ 3 →
      ∀ H : Subgroup Γ,
        ((Subgroup.centralizer (H : Set Γ) : Set Γ).Infinite ∨ HasFiniteBoundaryOrbit H o) →
        IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H) ∧
    (∀ (d : ℕ) (_hd : 1 ≤ d) (A : Subgroup Γ) (FT : FlatTorusSplitting (X := X) A d),
      letI : MetricSpace FT.Y := FT.instMetricY
      letI : ProperSpace FT.Y := FT.instProperY
      letI : Nonempty FT.Y := FT.instNonemptyY
      letI : MulAction ((Subgroup.centralizer (A : Set Γ)) ⧸
        (A.subgroupOf (Subgroup.centralizer (A : Set Γ)))) FT.Y := FT.quotAction
      (n ≤ d + 2 ∨
        ∃ (S : ProductSplittingData ((Subgroup.centralizer (A : Set Γ)) ⧸
            (A.subgroupOf (Subgroup.centralizer (A : Set Γ)))) FT.Y),
          ∀ (hQ : IsGeometricAction ((Subgroup.centralizer (A : Set Γ)) ⧸
            (A.subgroupOf (Subgroup.centralizer (A : Set Γ)))) FT.Y),
            Nonempty (ProductTheoremInputs _ FT.Y hQ S)) →
      ∀ H : Subgroup Γ, H ≤ Subgroup.normalizer A →
        IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H) := by
  sorry

/-- Theorem 1.4. For a geometric action on a nonempty proper CAT(0) space,
every subgroup preserving a nonempty closed convex carrier of compact-subset
dimension at most two in every moving-basepoint asymptotic cone satisfies the
alternative, given the indicated external group, geometry and walk inputs. -/
theorem theorem_1_4 {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (W : Set X) (hW_conv : IsClosedConvex W) (hW_ne : W.Nonempty)
    (hW_dim : HasAsymptoticConeCompactDimLE W 2)
    (hIn : CarrierExternalInputs Γ X hact W) :
    ∀ H : Subgroup Γ, (∀ h : H, ∀ x ∈ W, h.1 • x ∈ W) →
      IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H := by
  sorry

/-- Corollary 5.4. In a geometric action on a nonempty proper CAT(0) space
of flat rank at most n, n ≥ 2, assume the indicated external inputs and an
H-equivariant isometric product embedding of Euclidean (n − 2)-space and
a nonempty closed convex set W. The zero slice is W by the identity on W.
Amenability of the Euclidean image gives the alternative for H. -/
theorem corollary_5_4 {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (n : ℕ) (hn : 2 ≤ n) (hX : HasFlatRankLE X n)
    (W : Set X) (hW_conv : IsClosedConvex W) (hW_ne : W.Nonempty)
    (hIn : CarrierExternalInputs Γ X hact W)
    (H : Subgroup Γ)
    (e : EuclideanSpace ℝ (Fin (n - 2)) → W → X)
    (he_zero : ∀ w : W, e 0 w = w.1)
    (he_dist_sq : ∀ u v (w₁ w₂ : W),
      dist (e u w₁) (e v w₂) ^ 2 = dist u v ^ 2 + dist w₁.1 w₂.1 ^ 2)
    (actE : MulAction H (EuclideanSpace ℝ (Fin (n - 2))))
    (actW : MulAction H W)
    (he_equivar : ∀ (h : H) u (w : W), h.1 • e u w = e (actE.smul h u) (actW.smul h w))
    (hE_amen : IsAmenableGroup (H ⧸ actionKernel H actE)) :
    IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H := by
  sorry

end StrongTitsCAT0
