-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Defs
public import StrongTitsCAT0.Proofs.Amenability
public import StrongTitsCAT0.Proofs.CAT0Basics
public import StrongTitsCAT0.Proofs.MetricGraph
public import StrongTitsCAT0.Proofs.ProductsIzeki
public import StrongTitsCAT0.Proofs.Centralizers

import Mathlib.Tactic.Linarith

/-!
# Section 2.3 (Theorem 1.1): Closed Real-Analytic 4-Manifolds of Nonpositive Curvature

Proves `theorem_1_1_proof` (`thm:intro_4mfld`) combining:
- Case 1 (Higher rank, `[Bal85, BS87]`): splits into `ℝ^m` and flat-rank-≤2 factors -> invokes `theorem_1_2_proof`;
- Case 2 (Rank one, `[HS98, Sch89, Xie04]`):
  - rules out alternative (i) (`Subsingleton C`) and alternative (v) (`C ↪ [0, L]` with `L < π`)
    against `∃ p q, ∠_T(p, q) = π`;
  - rules out alternatives (ii)/(iii) (`P(F) = F × Y` with `Y` proper CAT(0) bounded) by proving
    a circumcenter fixed point `y₀ ∈ Y` via `exists_fixed_point_of_isBounded_isClosedConvex`
    (`[BH99, Prop. II.2.7]`) and applying `BieberbachEuclideanAmenable` on `F × {y₀} ≅ ℝ^d`;
  - closes alternative (iv) (complete CAT(1) metric graph) by `theorem_2_4_proof` +
    `boundaryFixes_iff_smul_eq` + `theorem_1_3_proof` part (1) in flat rank `≤ 3`.
-/

@[expose] public section

namespace StrongTitsCAT0

/-- Every finitely generated group is countable (surjection from `List F`). -/
lemma countable_of_group_fg {H : Type*} [Group H] (hfg : Group.FG H) : Countable H := by
  obtain ⟨F, hF⟩ := hfg
  let φ : List F → H := fun l => (l.map Subtype.val).prod
  have hsurj : Function.Surjective φ := by
    intro x
    have hx : x ∈ Subsemigroup.closure (F : Set H) := by rw [hF]; trivial
    refine Subsemigroup.closure_induction
      (p := fun w _ => ∃ l : List F, φ l = w) ?_ ?_ hx
    · intro w hw
      exact ⟨[⟨w, hw⟩], by simp [φ]⟩
    · intro a b _ _ ⟨la, hla⟩ ⟨lb, hlb⟩
      refine ⟨la ++ lb, ?_⟩
      dsimp only [φ] at hla hlb ⊢
      rw [List.map_append, List.prod_append, hla, hlb]
  exact hsurj.countable

/-- Theorem 1.1 (`thm:intro_4mfld`): Every subgroup of `Γ = π₁(M)` for a closed real-analytic
4-manifold `M` of nonpositive sectional curvature satisfies the strong Tits alternative. -/
theorem theorem_1_1_proof {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (hM : RealAnalytic4ManifoldData Γ X hact) :
    SatisfiesSTA Γ := by
  rcases hM.rank_dichotomy with ⟨S, _, ⟨hIn⟩⟩ | ⟨hfr3, hcases⟩
  · -- Case 1: Higher rank — splits into Euclidean and flat-rank-≤2 factors -> Theorem 1.2!
    exact theorem_1_2_proof hact S hIn
  · -- Case 2: Rank one — flat rank ≤ 3 and Hummel–Schroeder–Xie 5-alternative classification!
    intro H
    by_cases ham : IsAmenableGroup H
    · exact Or.inl (hM.hAB H ham)
    · right
      by_contra hnoF
      obtain ⟨H₀, hH₀fg, hH₀nonam⟩ := exists_fg_not_amenable ham
      let H₀Γ : Subgroup Γ := H₀.map H.subtype
      let eH₀ : H₀ ≃* H₀Γ := Subgroup.equivMapOfInjective H₀ H.subtype Subtype.val_injective
      have hH₀Γ_fg : Group.FG H₀Γ := group_fg_of_mulEquiv eH₀ hH₀fg
      have hH₀Γ_nonam : ¬ IsAmenableGroup H₀Γ := fun h =>
        hH₀nonam (isAmenableGroup_of_mulEquiv eH₀.symm h)
      have hH₀Γ_noF : ¬ ContainsFreeSubgroup2 H₀Γ := fun hF =>
        hnoF (containsFreeSubgroup2_of_subgroup (K := H₀)
          (containsFreeSubgroup2_of_injective eH₀.symm.toMonoidHom eH₀.symm.injective hF))
      obtain ⟨C, instC, actC, embed, hangle_le, ⟨p, q, hpq_pi⟩, halt⟩ :=
        hcases H₀Γ hH₀Γ_fg hH₀Γ_nonam hH₀Γ_noF
      rcases halt with hsub | ⟨L, ι, hL_lt, hι_in, hι_isom⟩ |
        ⟨d, Y, instY, hPropY, hNeY, _, hcatY, hbddY, e, actF, actY, he_sq, hactF_isom, hactY_isom, he_eq⟩ |
        ⟨⟨hG⟩, μ, hμ_sym, hμ_gen, hμ_drift, ⟨hB⟩⟩
      · -- Alternative (i): `C` is a single point, contradicting `∠_T(p, q) = π`!
        let _ := instC
        have heq : p = q := Subsingleton.elim p q
        have hle := hangle_le p q
        rw [hpq_pi, heq, dist_self] at hle
        linarith [Real.pi_pos]
      · -- Alternative (v): `C` embeds isometrically into `[0, L]` with `L < π`, contradicting `∠_T(p, q) = π`!
        let _ := instC
        have hle := hangle_le p q
        have hd : dist p q = dist (ι p) (ι q) := (hι_isom.dist_eq p q).symm
        rw [Real.dist_eq] at hd
        have habs : |ι p - ι q| ≤ L :=
          abs_le.mpr ⟨by linarith [(hι_in p).1, (hι_in q).2], by linarith [(hι_in p).2, (hι_in q).1]⟩
        linarith [hpq_pi, hle, hd, habs, hL_lt]
      · -- Alternatives (ii) and (iii): `P(F) = F × Y` with `Y` proper CAT(0) bounded ->
        -- circumcenter `y₀ ∈ Y` fixed by `H₀Γ` -> proper isometric action on `F × {y₀} ≅ ℝ^d` -> amenable!
        have hex_y₀ : ∃ y₀ : Y, ∀ h : H₀Γ, actY.smul h y₀ = y₀ := by
          let _ := instY
          let _ := hPropY
          let _ := actY
          obtain ⟨y₀, _, hy₀⟩ := exists_fixed_point_of_isBounded_isClosedConvex hcatY hactY_isom
            Set.univ ⟨isClosed_univ, fun _ _ _ _ _ _ _ _ => Set.mem_univ _⟩
            Set.univ_nonempty hbddY (fun _ _ _ => Set.mem_univ _)
          exact ⟨y₀, hy₀⟩
        obtain ⟨y₀, hy₀_fix⟩ := hex_y₀
        let f : EuclideanSpace ℝ (Fin d) → X := fun u => e u y₀
        have hf_flat : IsFlat d f := by
          intro u v
          rw [edist_dist, edist_dist]
          congr 1
          have hsq := he_sq u v y₀ y₀
          rw [@dist_self Y instY.toPseudoMetricSpace y₀, zero_pow (by norm_num), add_zero] at hsq
          nlinarith [dist_nonneg (x := f u) (y := f v), dist_nonneg (x := u) (y := v)]
        have hactF_eq : ∀ (h : H₀Γ) (u : EuclideanSpace ℝ (Fin d)), h.1 • f u = f (actF.smul h u) := by
          intro h u
          dsimp only [f]
          rw [he_eq h u y₀, hy₀_fix h]
        have hpropF : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
            {h : H₀Γ | ((fun u => actF.smul h u) '' K ∩ K).Nonempty}.Finite := by
          intro K hK
          have hKf : IsCompact (f '' K) := hK.image hf_flat.continuous
          have hfinΓ := hact.2.2.1 (f '' K) hKf
          have hsub : Subtype.val '' {h : H₀Γ | ((fun u => actF.smul h u) '' K ∩ K).Nonempty} ⊆
              {g : Γ | ((fun x : X => g • x) '' (f '' K) ∩ (f '' K)).Nonempty} := by
            rintro _ ⟨h, ⟨y, ⟨u, huK, hu_eq⟩, hyK⟩, rfl⟩
            refine ⟨f y, ⟨f u, ⟨u, huK, rfl⟩, ?_⟩, ⟨y, hyK, rfl⟩⟩
            dsimp only
            rw [hactF_eq h u]
            exact congrArg f hu_eq
          exact Set.Finite.of_finite_image (hfinΓ.subset hsub) Subtype.val_injective.injOn
        exact hH₀Γ_nonam (hM.hBieb d H₀Γ actF hactF_isom hpropF)
      · -- Alternative (iv): `C` is a complete CAT(1) metric graph -> Theorem 2.4 gives fixed `ξ ∈ C`,
        -- hence `H₀Γ` fixes `hB.embed ξ ∈ ∂X`, so Theorem 1.3(1) gives `IsVirtuallyAbelian H₀Γ`!
        have hcount : Countable H₀Γ := countable_of_group_fg hH₀Γ_fg
        have hres := @theorem_2_4_proof X C H₀Γ _ _ instC _ hcount _ actC hM.o hact.1
          (fun h => hact.2.1 h.1) μ hμ_sym hμ_gen hμ_drift hG hB
        rcases hres with ⟨ξ, hξ⟩ | hF
        · have hforb : HasFiniteBoundaryOrbit H₀Γ hM.o := by
            refine ⟨{hB.embed ξ}, Finset.singleton_nonempty _, fun h η hη => ?_⟩
            have hηeq : η = hB.embed ξ := Finset.mem_singleton.mp hη
            subst hηeq
            have hbf : BoundaryFixes h (hB.embed ξ) :=
              (@boundaryFixes_iff_smul_eq X C H₀Γ _ _ instC _ _ actC hM.o μ hact.1 hB h ξ).mpr (hξ h)
            exact ⟨hB.embed ξ, Finset.mem_singleton_self _, hbf⟩
          have h13 := (theorem_1_3_proof hM.o 3 hact hfr3 hM.hAB hM.hBH hM.hFT_cyc hM.hSTA2).1
            le_rfl H₀Γ (Or.inr hforb)
          rcases h13 with hva | hF
          · exact hH₀Γ_nonam (isAmenableGroup_of_virtuallyAbelian hva)
          · exact hH₀Γ_noF hF
        · exact hH₀Γ_noF hF

end StrongTitsCAT0
