-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Defs
public import StrongTitsCAT0.Proofs.Amenability
public import StrongTitsCAT0.Proofs.CAT0Basics
public import StrongTitsCAT0.Proofs.MetricGraph
public import StrongTitsCAT0.Proofs.ProductsIzeki
public import StrongTitsCAT0.Proofs.Centralizers
public import StrongTitsCAT0.Proofs.TreeClosure
public import StrongTitsCAT0.Proofs.FourManifolds
public import StrongTitsCAT0.Proofs.Carriers

/-!
# StrongTitsCAT0: Main Theorem Exports (v1)

Re-exports the two own-step-free compared theorems (`theorem_2_4`, `theorem_1_3`) matching
`RegistryChallenge.lean` verbatim, together with the library-only theorems
(`theorem_1_3_general_splitting`, `proposition_4_4`, `theorem_1_2`, `theorem_1_1`,
`theorem_1_4`, `corollary_5_4`).
-/

@[expose] public section

namespace StrongTitsCAT0

theorem theorem_2_4 {Y C H : Type*} [MetricSpace Y] [ProperSpace Y] [MetricSpace C]
    [Group H] [Countable H] [MulAction H Y] [MulAction H C] (o : Y)
    (hY : IsCAT0 Y) (hiso : ∀ h : H, Isometry (fun y : Y => h • y))
    (μ : FinSuppProb H) (hμ_sym : μ.IsSymmetric) (hμ_gen : μ.IsGenerating)
    (hμ_drift : HasPositiveDrift H Y μ o)
    (hG : CompleteCAT1MetricGraph C)
    (hB : MetricGraphBoundaryInput (Y := Y) (C := C) (H := H) o μ) :
    (∃ ξ : C, ∀ h : H, h • ξ = ξ) ∨ ContainsFreeSubgroup2 H :=
  theorem_2_4_proof o hY hiso μ hμ_sym hμ_gen hμ_drift hG hB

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
        IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H) :=
  let h := theorem_1_3_proof o n hact hX hAB hBH hFT_cyc hSTA2
  ⟨h.1, fun d hd A FT hnd H hHN => h.2 d hd A FT (Or.inl hnd) H hHN⟩

theorem theorem_1_2 {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (S : ProductSplittingData Γ X)
    (hIn : ProductTheoremInputs Γ X hact S) :
    SatisfiesSTA Γ :=
  theorem_1_2_proof hact S hIn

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
        IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H) :=
  theorem_1_3_proof o n hact hX hAB hBH hFT_cyc hSTA2

theorem proposition_4_4 {Γ X V : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (hAB : AdamsBallmannCaprace Γ X hact)
    (T : SimpleGraph V) [MulAction Γ V] (hT : IsSimplicialTreeAction Γ V T)
    (hstab : ∀ v : V, SatisfiesSTA (MulAction.stabilizer Γ v)) :
    SatisfiesSTA Γ :=
  proposition_4_4_proof hact hAB T hT hstab

theorem theorem_1_1 {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (hM : RealAnalytic4ManifoldData Γ X hact) :
    SatisfiesSTA Γ :=
  theorem_1_1_proof hact hM

theorem theorem_1_4 {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (W : Set X) (hW_conv : IsClosedConvex W) (hW_ne : W.Nonempty)
    (hW_dim : HasAsymptoticConeCompactDimLE W 2)
    (hIn : CarrierExternalInputs Γ X hact W) :
    ∀ H : Subgroup Γ, (∀ h : H, ∀ x ∈ W, h.1 • x ∈ W) →
      IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H :=
  theorem_1_4_proof hact W hW_conv hW_ne hW_dim hIn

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
    IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H :=
  corollary_5_4_proof hact n hn hX W hW_conv hW_ne hIn H e he_zero he_dist_sq actE actW
    he_equivar hE_amen

end StrongTitsCAT0
