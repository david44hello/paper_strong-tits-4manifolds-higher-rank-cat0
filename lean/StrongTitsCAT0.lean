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
public import StrongTitsCAT0.Proofs.ManifoldReduction
public import StrongTitsCAT0.Proofs.Carriers

/-!
# StrongTitsCAT0: Main Theorem Exports (v1)

The comparison uses Theorem 2.4, Theorem 1.2, both parts of Theorem 1.3
(including the product branch), Theorem 1.4 and Corollary 5.4.
The geometric reduction for Theorem 1.1, the rank-bound specialization
of Theorem 1.3 and Proposition 4.4 are also proved in this library.
See README.md for the mathematical inputs of each result.
-/

@[expose] public section

namespace StrongTitsCAT0

theorem theorem_2_4 {Y C H : Type*} [MetricSpace Y] [ProperSpace Y] [MetricSpace C]
    [Group H] [Countable H] [MulAction H Y] (o : Y)
    (hY : IsCAT0 Y) (hiso : ∀ h : H, Isometry (fun y : Y => h • y))
    (μ : WalkLaw H) (hμ : μ.Admissible o) (hG : CompleteCAT1MetricGraph C)
    (E : TitsBoundaryComponent o C) (hS : μ.hittingSupport o ⊆ Set.range E.embed)
    (hwalk : WalkBoundaryTheorems H Y) :
    (∃ ξ : C, ∀ h : H, BoundaryFixes h (E.embed ξ)) ∨ ContainsFreeSubgroup2 H := by
  by_cases hf : ContainsFreeSubgroup2 H
  · exact Or.inr hf
  obtain ⟨raw⟩ := hwalk o μ hY hiso hμ hf
  obtain ⟨act, B, he, _⟩ :=
    ManifoldReduction.component_action raw.toBoundaryLaws hY hiso E hS
  rcases theorem_2_4_proof o hY hiso hG B with ⟨ξ, hξ⟩ | h
  · refine Or.inl ⟨ξ, fun g => ?_⟩
    have move := B.embed_equivar g ξ
    rwa [hξ, he] at move
  · exact Or.inr h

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
    (hM : ManifoldReduction.ManifoldInputs Γ X hact) :
    SatisfiesSTA Γ :=
  theorem_1_1_reduction hact hM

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
