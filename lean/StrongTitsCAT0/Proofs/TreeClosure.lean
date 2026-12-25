-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Defs
public import StrongTitsCAT0.Proofs.Amenability

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Index

/-!
# Section 4 (Proposition 4.4): Simplicial Tree-Action Closure for the Strong Tits Alternative

Proves `proposition_4_4_proof` (`prop:tree_closure`) completely from Mathlib's
`SimpleGraph.IsTree` and `StrongTitsCAT0.Proofs.Amenability`, assuming ONLY
`AdamsBallmannCaprace` (`[Cap09, Cor. 1.4]`):
any CAT(0) group acting by simplicial automorphisms on a simplicial tree (not assumed
locally finite) whose vertex stabilizers satisfy the strong Tits alternative itself
satisfies the strong Tits alternative.
-/

@[expose] public section

namespace StrongTitsCAT0

open scoped Function Pointwise

/-! ### Part 1: Elementary Combinatorial and Group-Theoretic Helpers -/

private lemma exists_min_nat_aux (P : ℕ → Prop) :
    ∀ n : ℕ, (∃ k ≤ n, P k) → ∃ m ≤ n, P m ∧ ∀ j < m, ¬ P j
  | 0, ⟨k, hk0, hPk⟩ => by
    have hk : k = 0 := by omega
    exact ⟨0, le_rfl, hk ▸ hPk, fun j hj => by omega⟩
  | n + 1, ⟨k, hkn, hPk⟩ => by
    by_cases hex : ∃ k' ≤ n, P k'
    · obtain ⟨m, hmn, hPm, hmin⟩ := exists_min_nat_aux P n hex
      exact ⟨m, by omega, hPm, hmin⟩
    · have hkn1 : k = n + 1 := by
        by_contra hne
        exact hex ⟨k, by omega, hPk⟩
      exact ⟨n + 1, le_rfl, hkn1 ▸ hPk, fun j hj hPj => hex ⟨j, by omega, hPj⟩⟩

private lemma exists_min_nat (P : ℕ → Prop) {n : ℕ} (hn : P n) :
    ∃ m : ℕ, P m ∧ ∀ j < m, ¬ P j := by
  obtain ⟨m, _, hPm, hmin⟩ := exists_min_nat_aux P n ⟨n, le_rfl, hn⟩
  exact ⟨m, hPm, hmin⟩

private lemma exists_max_le (N : ℕ) (Q : ℕ → Prop) (h0 : Q 0) :
    ∃ k ≤ N, Q k ∧ ∀ j, k < j → j ≤ N → ¬ Q j := by
  induction N with
  | zero => exact ⟨0, le_rfl, h0, fun j hj hle => by omega⟩
  | succ N ih =>
    by_cases hN : Q (N + 1)
    · exact ⟨N + 1, le_rfl, hN, fun j hj hle => by omega⟩
    · obtain ⟨k, hk, hQk, hmax⟩ := ih
      refine ⟨k, by omega, hQk, fun j hj hle => ?_⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hN
      · exact hmax j hj (by omega)

private lemma getLast?_eq_some_getLast_aux {α : Type*} :
    ∀ (l : List α) (hl : l ≠ []), l.getLast? = some (l.getLast hl)
  | [], hl => absurd rfl hl
  | [_], _ => rfl
  | _ :: b :: t, _ => getLast?_eq_some_getLast_aux (b :: t) (List.cons_ne_nil b t)

private lemma head?_eq_some_head_aux {α : Type*} :
    ∀ (l : List α) (hl : l ≠ []), l.head? = some (l.head hl)
  | [], hl => absurd rfl hl
  | _ :: _, _ => rfl

private lemma smul_left_cancel_of_group {G α : Type*} [Group G] [MulAction G α]
    (g : G) {x y : α} (h : g • x = g • y) : x = y := by
  calc
    x = (1 : G) • x := (one_smul G x).symm
    _ = (g⁻¹ * g) • x := by rw [inv_mul_cancel]
    _ = g⁻¹ • (g • x) := mul_smul g⁻¹ g x
    _ = g⁻¹ • (g • y) := by rw [h]
    _ = (g⁻¹ * g) • y := (mul_smul g⁻¹ g y).symm
    _ = (1 : G) • y := by rw [inv_mul_cancel]
    _ = y := one_smul G y

private lemma isAmenableGroup_of_injective {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (hφ : Function.Injective φ) (hH : IsAmenableGroup H) :
    IsAmenableGroup G :=
  isAmenableGroup_of_mulEquiv (MonoidHom.ofInjective hφ).symm
    (isAmenableGroup_of_subgroup φ.range hH)

private lemma isAmenableGroup_of_hom_to_int {G : Type*} [Group G]
    (φ : G →* Multiplicative ℤ) (hker : IsAmenableGroup φ.ker) :
    IsAmenableGroup G := by
  have hrange : IsAmenableGroup φ.range :=
    isAmenableGroup_of_comm (fun x y => Subtype.ext (mul_comm x.1 y.1))
  have hquot : IsAmenableGroup (G ⧸ φ.ker) :=
    isAmenableGroup_of_mulEquiv (QuotientGroup.quotientKerEquivRange φ).symm hrange
  exact isAmenableGroup_of_extension φ.ker hker hquot

private lemma isAmenableGroup_stabilizer_of_subgroup {G α : Type*} [Group G] [MulAction G α]
    (K : Subgroup G) (v : α) (hv : IsAmenableGroup (MulAction.stabilizer G v)) :
    IsAmenableGroup (MulAction.stabilizer K v) := by
  let φ : MulAction.stabilizer K v →* MulAction.stabilizer G v :=
    { toFun := fun s =>
        ⟨s.1.1, MulAction.mem_stabilizer_iff.mpr (MulAction.mem_stabilizer_iff.mp s.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : MulAction.stabilizer G v => z.1) h))
  exact isAmenableGroup_of_injective φ hφ hv

private lemma isVirtuallyAbelian_of_injective_sta {G S : Type*} [Group G] [Group S]
    (φ : G →* S) (hφ : Function.Injective φ) (hS : SatisfiesSTA S)
    (hNoF2 : ¬ ContainsFreeSubgroup2 G) :
    IsVirtuallyAbelian G := by
  let e : G ≃* φ.range := MonoidHom.ofInjective hφ
  rcases hS φ.range with hva | hfree
  · exact isVirtuallyAbelian_of_mulEquiv e.symm hva
  · exfalso
    exact hNoF2 (containsFreeSubgroup2_of_injective (e.symm : φ.range →* G) e.symm.injective hfree)

/-! ### Part 2: Step 1 — Barycentric Subdivision (Eliminating Edge Inversions) -/

private inductive BaryVert {V : Type*} (T : SimpleGraph V)
  | vert (v : V)
  | edge (e : {e : Sym2 V // e ∈ T.edgeSet})

private def baryGraph {V : Type*} (T : SimpleGraph V) : SimpleGraph (BaryVert T) where
  Adj x y :=
    match x, y with
    | .vert v, .edge e => v ∈ e.1
    | .edge e, .vert v => v ∈ e.1
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

private lemma bary_reachable_vert {V : Type*} {T : SimpleGraph V} {u v : V}
    (p : T.Walk u v) : (baryGraph T).Reachable (.vert u) (.vert v) := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b _ hadj _ ih =>
    let e : {e : Sym2 V // e ∈ T.edgeSet} := ⟨s(a, b), T.mem_edgeSet.mpr hadj⟩
    have h1 : (baryGraph T).Adj (.vert a) (.edge e) := Sym2.mem_mk_left a b
    have h2 : (baryGraph T).Adj (.edge e) (.vert b) := Sym2.mem_mk_right a b
    exact h1.reachable.trans (h2.reachable.trans ih)

private lemma baryGraph_connected {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) :
    (baryGraph T).Connected := by
  have : Nonempty (BaryVert T) := ⟨.vert hT.connected.nonempty.some⟩
  refine SimpleGraph.Connected.mk fun x y => ?_
  have to_vert : ∀ z : BaryVert T, ∃ v : V, (baryGraph T).Reachable z (.vert v) := by
    intro z
    cases z with
    | vert v => exact ⟨v, SimpleGraph.Reachable.refl _⟩
    | edge e =>
      have hadj : (baryGraph T).Adj (.edge e) (.vert e.1.out.1) := Sym2.out_fst_mem e.1
      exact ⟨e.1.out.1, hadj.reachable⟩
  obtain ⟨u, hx⟩ := to_vert x
  obtain ⟨v, hy⟩ := to_vert y
  obtain ⟨p⟩ := hT.connected u v
  exact hx.trans ((bary_reachable_vert p).trans hy.symm)

private lemma bary_contract_aux {V : Type*} {T : SimpleGraph V} :
    ∀ (n : ℕ) {x y : BaryVert T} (p : (baryGraph T).Walk x y)
      {u v : V} (_hx : x = .vert u) (_hy : y = .vert v),
      p.length = n →
      List.IsChain (· ≠ ·) p.edges →
      ∃ q : T.Walk u v,
        2 * q.length = p.length ∧
        List.IsChain (· ≠ ·) q.edges ∧
        ∀ (z : Sym2 (BaryVert T)), z ∈ p.edges.head? →
          ∀ (e : {e : Sym2 V // e ∈ T.edgeSet}),
            z = s(BaryVert.vert u, BaryVert.edge e) →
            q.edges.head? = some e.1
  | 0, _, _, p, _, _, hx, hy, hlen, _ => by
    cases p with
    | nil =>
      have huv : _ = _ := BaryVert.vert.inj (hx.symm.trans hy)
      subst huv
      exact ⟨SimpleGraph.Walk.nil, by simp, List.isChain_nil,
        fun z hz => by simp [Option.mem_def] at hz⟩
    | cons _ _ => simp at hlen
  | 1, _, _, p, _, _, hx, hy, hlen, _ => by
    cases p with
    | nil => simp at hlen
    | cons h₁ p₁ =>
      cases p₁ with
      | nil =>
        subst hx; subst hy
        exact False.elim h₁
      | cons _ _ => simp at hlen
  | n + 2, _, _, p, u, v, hx, hy, hlen, hchain => by
    cases p with
    | nil => simp at hlen
    | @cons _ z₁ _ h₁ p₁ =>
      subst hx
      cases z₁ with
      | vert _ => exact False.elim h₁
      | edge e =>
        cases p₁ with
        | nil => simp at hlen
        | @cons _ z₂ _ h₂ r =>
          cases z₂ with
          | edge _ => exact False.elim h₂
          | vert w =>
            have hcc := List.isChain_cons_cons.mp hchain
            have hne_edge :
                s(BaryVert.vert u, BaryVert.edge e) ≠ s(BaryVert.edge e, BaryVert.vert w) :=
              hcc.1
            have hchain_tail :
                List.IsChain (· ≠ ·) (s(BaryVert.edge e, BaryVert.vert w) :: r.edges) :=
              hcc.2
            have huw : u ≠ w := by
              intro heq
              subst heq
              exact hne_edge Sym2.eq_swap
            have he_eq : e.1 = s(u, w) := (Sym2.mem_and_mem_iff huw).mp ⟨h₁, h₂⟩
            have hadj_uw : T.Adj u w := T.mem_edgeSet.mp (he_eq ▸ e.2)
            have hr_len : r.length = n := by simpa using hlen
            obtain ⟨q_r, hlen_r, hq_chain_r, hhead_r⟩ :=
              bary_contract_aux n r rfl hy hr_len hchain_tail.tail
            let q : T.Walk u v := SimpleGraph.Walk.cons hadj_uw q_r
            refine ⟨q, ?_, ?_, ?_⟩
            · simp only [q, SimpleGraph.Walk.length_cons]
              omega
            · rw [show q.edges = s(u, w) :: q_r.edges from rfl, List.isChain_cons]
              refine ⟨?_, hq_chain_r⟩
              intro y_edge hy_edge
              cases r with
              | nil =>
                have hq0 : q_r.length = 0 := by simpa using hlen_r
                have hq_nil : q_r.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp hq0
                rw [SimpleGraph.Walk.edges_eq_nil.mpr hq_nil] at hy_edge
                simp [Option.mem_def] at hy_edge
              | @cons _ z₃ _ h₃ r' =>
                cases z₃ with
                | vert _ => exact False.elim h₃
                | edge e' =>
                  have hqr_head : q_r.edges.head? = some e'.1 :=
                    hhead_r (s(.vert w, .edge e')) (by simp [Option.mem_def]) e' rfl
                  rw [hqr_head, Option.mem_def, Option.some.injEq] at hy_edge
                  have hne2 :
                      s(BaryVert.edge e, BaryVert.vert w) ≠
                        s(BaryVert.vert w, BaryVert.edge e') :=
                    (List.isChain_cons_cons.mp hchain_tail).1
                  intro hsame
                  have he_same : e = e' := Subtype.ext (he_eq.trans (hsame.trans hy_edge.symm))
                  subst he_same
                  exact hne2 Sym2.eq_swap
            · intro z hz e₀ hz_eq
              simp only [SimpleGraph.Walk.edges_cons, List.head?_cons, Option.mem_def,
                Option.some.injEq] at hz
              have hsym : s(BaryVert.vert u, BaryVert.edge e) =
                  s(BaryVert.vert u, BaryVert.edge e₀) := hz.trans hz_eq
              rw [Sym2.eq_iff] at hsym
              rcases hsym with ⟨_, hee₀⟩ | ⟨hve, _⟩
              · have he0 : e = e₀ := BaryVert.edge.inj hee₀
                subst he0
                simp [q, he_eq]
              · cases hve

private lemma baryGraph_isAcyclic {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) :
    (baryGraph T).IsAcyclic := by
  intro x c hc
  have ⟨u, hu⟩ : ∃ u : V, BaryVert.vert u ∈ c.support := by
    cases x with
    | vert u => exact ⟨u, c.start_mem_support⟩
    | edge e =>
      have hadj : (baryGraph T).Adj (.edge e) c.snd := c.adj_snd hc.not_nil
      have hmem : c.snd ∈ c.support := c.getVert_mem_support 1
      cases hs : c.snd with
      | vert u =>
        rw [hs] at hmem
        exact ⟨u, hmem⟩
      | edge _ =>
        rw [hs] at hadj
        exact False.elim hadj
  classical
  let c' : (baryGraph T).Walk (.vert u) (.vert u) := c.rotate (.vert u) hu
  have hc' : c'.IsCycle := hc.rotate hu
  obtain ⟨q, hq_len, hq_chain, _⟩ :=
    bary_contract_aux c'.length c' rfl rfl rfl hc'.isTrail.edges_nodup.isChain
  have hq_path : q.IsPath := (hT.isAcyclic.isPath_iff_isChain q).mpr hq_chain
  have hq_zero : q.length = 0 := (SimpleGraph.Walk.isPath_iff_nil.mp hq_path).length_eq_zero
  have hc'_ge : 3 ≤ c'.length := hc'.three_le_length
  omega

private lemma baryGraph_isTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) :
    (baryGraph T).IsTree :=
  ⟨baryGraph_connected hT, baryGraph_isAcyclic hT⟩

private def barySmul {Γ V : Type*} [Group Γ] (T : SimpleGraph V) [MulAction Γ V]
    (hAdj : ∀ (g : Γ) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v)
    (g : Γ) : BaryVert T → BaryVert T
  | .vert v => .vert (g • v)
  | .edge ⟨e, he⟩ =>
    .edge ⟨Sym2.map (fun v => g • v) e, by
      revert he
      refine Sym2.ind (fun u w huw => ?_) e
      exact T.mem_edgeSet.mpr ((hAdj g u w).mpr (T.mem_edgeSet.mp huw))⟩

@[instance_reducible] private def baryMulAction {Γ V : Type*} [Group Γ] (T : SimpleGraph V) [MulAction Γ V]
    (hAdj : ∀ (g : Γ) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v) :
    MulAction Γ (BaryVert T) where
  smul := barySmul T hAdj
  one_smul x := by
    cases x with
    | vert v => exact congrArg BaryVert.vert (one_smul Γ v)
    | edge e =>
      rcases e with ⟨e_val, _⟩
      apply congrArg BaryVert.edge
      apply Subtype.ext
      change Sym2.map (fun v : V => (1 : Γ) • v) e_val = e_val
      refine Sym2.ind (fun u w => ?_) e_val
      rw [Sym2.map_mk, one_smul, one_smul]
  mul_smul g₁ g₂ x := by
    cases x with
    | vert v => exact congrArg BaryVert.vert (mul_smul g₁ g₂ v)
    | edge e =>
      rcases e with ⟨e_val, _⟩
      apply congrArg BaryVert.edge
      apply Subtype.ext
      change Sym2.map (fun v : V => (g₁ * g₂) • v) e_val =
        Sym2.map (fun v : V => g₁ • v) (Sym2.map (fun v : V => g₂ • v) e_val)
      refine Sym2.ind (fun u w => ?_) e_val
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.map_mk, mul_smul, mul_smul]

private lemma mem_sym2_map_smul_iff {Γ V : Type*} [Group Γ] [MulAction Γ V]
    (g : Γ) (v : V) (e : Sym2 V) :
    g • v ∈ Sym2.map (fun w => g • w) e ↔ v ∈ e := by
  refine Sym2.ind (fun a b => ?_) e
  simp only [Sym2.map_mk, Sym2.mem_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (smul_left_cancel_of_group g h)
    · exact Or.inr (smul_left_cancel_of_group g h)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma baryGraph_adj_smul {Γ V : Type*} [Group Γ] (T : SimpleGraph V) [MulAction Γ V]
    (hAdj : ∀ (g : Γ) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v) :
    letI : MulAction Γ (BaryVert T) := baryMulAction T hAdj
    ∀ (g : Γ) (x y : BaryVert T), (baryGraph T).Adj (g • x) (g • y) ↔ (baryGraph T).Adj x y := by
  let : MulAction Γ (BaryVert T) := baryMulAction T hAdj
  intro g x y
  cases x with
  | vert v =>
    cases y with
    | vert _ => exact Iff.rfl
    | edge e => exact mem_sym2_map_smul_iff g v e.1
  | edge e =>
    cases y with
    | vert v => exact mem_sym2_map_smul_iff g v e.1
    | edge _ => exact Iff.rfl

private lemma baryGraph_no_inversion {Γ V : Type*} [Group Γ] (T : SimpleGraph V) [MulAction Γ V]
    (hAdj : ∀ (g : Γ) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v) :
    letI : MulAction Γ (BaryVert T) := baryMulAction T hAdj
    ∀ (g : Γ) (x y : BaryVert T), (baryGraph T).Adj x y → g • x ≠ y := by
  let : MulAction Γ (BaryVert T) := baryMulAction T hAdj
  intro g x y hadj heq
  cases x <;> cases y
  · exact hadj
  · cases heq
  · cases heq
  · exact hadj

private lemma bary_stabilizer_sta {Γ V : Type*} [Group Γ] (T : SimpleGraph V) [MulAction Γ V]
    (hAdj : ∀ (g : Γ) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v)
    (hstab : ∀ v : V, SatisfiesSTA (MulAction.stabilizer Γ v)) :
    letI : MulAction Γ (BaryVert T) := baryMulAction T hAdj
    ∀ x : BaryVert T, SatisfiesSTA (MulAction.stabilizer Γ x) := by
  let : MulAction Γ (BaryVert T) := baryMulAction T hAdj
  intro x
  cases x with
  | vert v =>
    intro K
    by_cases hF : ContainsFreeSubgroup2 K
    · exact Or.inr hF
    · left
      let φ : K →* MulAction.stabilizer Γ v :=
        { toFun := fun k =>
            ⟨k.1.1, MulAction.mem_stabilizer_iff.mpr
              (BaryVert.vert.inj (MulAction.mem_stabilizer_iff.mp k.1.2))⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hφ : Function.Injective φ := fun _ _ h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : MulAction.stabilizer Γ v => z.1) h))
      exact isVirtuallyAbelian_of_injective_sta φ hφ (hstab v) hF
  | edge e =>
    rcases e with ⟨e_val, he⟩
    revert he
    refine Sym2.ind (fun v w he => ?_) e_val
    intro K
    by_cases hF : ContainsFreeSubgroup2 K
    · exact Or.inr hF
    · left
      let K₀ : Subgroup K :=
        { carrier := {k : K | k.1.1 • v = v}
          one_mem' := one_smul Γ v
          mul_mem' := fun {a b} ha hb => by
            change (a.1.1 * b.1.1) • v = v
            rw [mul_smul, hb, ha]
          inv_mem' := fun {a} ha => by
            change a.1.1⁻¹ • v = v
            have h := congrArg (fun z => a.1.1⁻¹ • z) ha
            simpa [mul_smul] using h.symm }
      have h_act : ∀ k : K,
          (k.1.1 • v = v ∧ k.1.1 • w = w) ∨ (k.1.1 • v = w ∧ k.1.1 • w = v) := by
        intro k
        have hk : k.1.1 • BaryVert.edge ⟨s(v, w), he⟩ = BaryVert.edge ⟨s(v, w), he⟩ :=
          MulAction.mem_stabilizer_iff.mp k.1.2
        have hsym : s(k.1.1 • v, k.1.1 • w) = s(v, w) :=
          congrArg Subtype.val (BaryVert.edge.inj hk)
        exact Sym2.eq_iff.mp hsym
      have h_dvd : K₀.index ∣ 2 := by
        rw [Subgroup.index_dvd_two_iff]
        by_cases hall : ∀ b : K, b ∈ K₀
        · exact ⟨1, fun b => Or.inr (hall b)⟩
        · obtain ⟨a, ha⟩ := Classical.not_forall.mp hall
          have ha_swap : a.1.1 • v = w ∧ a.1.1 • w = v := by
            rcases h_act a with ⟨hv, _⟩ | hsw
            · exact absurd hv ha
            · exact hsw
          refine ⟨a, fun b => ?_⟩
          by_cases hb : b ∈ K₀
          · exact Or.inr hb
          · left
            have hb_swap : b.1.1 • v = w ∧ b.1.1 • w = v := by
              rcases h_act b with ⟨hv, _⟩ | hsw
              · exact absurd hv hb
              · exact hsw
            change (b.1.1 * a.1.1) • v = v
            rw [mul_smul, ha_swap.1, hb_swap.2]
      have : K₀.FiniteIndex := ⟨fun h0 => by
        rw [h0] at h_dvd
        exact absurd (Nat.zero_dvd.mp h_dvd) (by decide)⟩
      have hNoF2_K₀ : ¬ ContainsFreeSubgroup2 K₀ :=
        fun hF₀ => hF (containsFreeSubgroup2_of_subgroup hF₀)
      let φ : K₀ →* MulAction.stabilizer Γ v :=
        { toFun := fun k => ⟨k.1.1.1, MulAction.mem_stabilizer_iff.mpr k.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hφ : Function.Injective φ := fun _ _ h =>
        Subtype.ext (Subtype.ext (Subtype.ext
          (congrArg (fun z : MulAction.stabilizer Γ v => z.1) h)))
      have hva₀ : IsVirtuallyAbelian K₀ :=
        isVirtuallyAbelian_of_injective_sta φ hφ (hstab v) hNoF2_K₀
      exact isVirtuallyAbelian_of_finiteIndex K₀ hva₀

/-! ### Part 3: Tree Geodesics, Convex Subtrees, Medians, Helly Property, and Discrete Walks -/

private lemma isPath_append_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsAcyclic)
    {u v w : V} {p : T.Walk u v} {q : T.Walk v w} (hp : p.IsPath) (hq : q.IsPath) :
    (p.append q).IsPath ↔ (¬ p.Nil → ¬ q.Nil → p.penultimate ≠ q.snd) := by
  rw [hT.isPath_iff_isChain, SimpleGraph.Walk.edges_append, List.isChain_append]
  have hp_chain : List.IsChain (· ≠ ·) p.edges := (hT.isPath_iff_isChain p).mp hp
  have hq_chain : List.IsChain (· ≠ ·) q.edges := (hT.isPath_iff_isChain q).mp hq
  constructor
  · intro ⟨_, _, hrel⟩ hp_nil hq_nil heq
    have hp_ne : p.edges ≠ [] := SimpleGraph.Walk.edges_eq_nil.not.mpr hp_nil
    have hq_ne : q.edges ≠ [] := SimpleGraph.Walk.edges_eq_nil.not.mpr hq_nil
    have hx : p.edges.getLast hp_ne ∈ p.edges.getLast? := by
      rw [Option.mem_def, getLast?_eq_some_getLast_aux p.edges hp_ne]
    have hy : q.edges.head hq_ne ∈ q.edges.head? := by
      rw [Option.mem_def, head?_eq_some_head_aux q.edges hq_ne]
    have hne := hrel _ hx _ hy
    rw [SimpleGraph.Walk.getLast_edges_eq_mk_penultimate_end,
      SimpleGraph.Walk.head_edges_eq_mk_start_snd, heq] at hne
    exact hne Sym2.eq_swap
  · intro hcond
    refine ⟨hp_chain, hq_chain, ?_⟩
    intro x hx y hy
    by_cases hp_nil : p.Nil
    · rw [SimpleGraph.Walk.edges_eq_nil.mpr hp_nil] at hx
      simp [Option.mem_def] at hx
    · by_cases hq_nil : q.Nil
      · rw [SimpleGraph.Walk.edges_eq_nil.mpr hq_nil] at hy
        simp [Option.mem_def] at hy
      · have hp_ne : p.edges ≠ [] := SimpleGraph.Walk.edges_eq_nil.not.mpr hp_nil
        have hq_ne : q.edges ≠ [] := SimpleGraph.Walk.edges_eq_nil.not.mpr hq_nil
        rw [getLast?_eq_some_getLast_aux p.edges hp_ne, Option.mem_def, Option.some.injEq] at hx
        rw [head?_eq_some_head_aux q.edges hq_ne, Option.mem_def, Option.some.injEq] at hy
        rw [← hx, ← hy, SimpleGraph.Walk.getLast_edges_eq_mk_penultimate_end,
          SimpleGraph.Walk.head_edges_eq_mk_start_snd]
        intro heq
        have hne_pv : p.penultimate ≠ v := (p.adj_penultimate hp_nil).ne
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hpv, _⟩ | ⟨hpq, _⟩
        · exact hne_pv hpv
        · exact hcond hp_nil hq_nil hpq

private noncomputable def treePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

private lemma treePath_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    (treePath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

private lemma eq_treePath_of_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) : p = treePath hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

private lemma isPath_length_eq_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) : p.length = T.dist u v := by
  obtain ⟨q, hq, hq_len⟩ := hT.connected.exists_path_of_dist u v
  rw [eq_treePath_of_isPath hT hp, ← eq_treePath_of_isPath hT hq, hq_len]

private lemma treePath_length {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    (treePath hT u v).length = T.dist u v :=
  isPath_length_eq_dist hT (treePath_isPath hT u v)

private def treeSeg {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) : Set V :=
  {w : V | w ∈ (treePath hT u v).support}

private lemma mem_treeSeg_iff_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v w : V) :
    w ∈ treeSeg hT u v ↔ T.dist u w + T.dist w v = T.dist u v := by
  change w ∈ (treePath hT u v).support ↔ _
  constructor
  · intro hw
    obtain ⟨q, r, hq, hr, hqr⟩ := (treePath_isPath hT u v).mem_support_iff_exists_append.mp hw
    have hlen := congrArg SimpleGraph.Walk.length hqr
    rw [SimpleGraph.Walk.length_append, treePath_length hT u v,
      isPath_length_eq_dist hT hq, isPath_length_eq_dist hT hr] at hlen
    exact hlen.symm
  · intro hdist
    let p : T.Walk u v := (treePath hT u w).append (treePath hT w v)
    have hp_len : p.length = T.dist u v := by
      simp [p, treePath_length hT, hdist]
    have hp_path : p.IsPath := p.isPath_of_length_eq_dist hp_len
    rw [← eq_treePath_of_isPath hT hp_path]
    exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr
      (Or.inl (SimpleGraph.Walk.end_mem_support _))

private lemma dist_getVert_treePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) {i : ℕ} (hi : i ≤ T.dist u v) :
    T.dist u ((treePath hT u v).getVert i) = i := by
  have hi' : i ≤ (treePath hT u v).length := by rwa [treePath_length hT u v]
  have htake : ((treePath hT u v).take i).IsPath := (treePath_isPath hT u v).take i
  have hlen := isPath_length_eq_dist hT htake
  rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hi'] at hlen
  exact hlen.symm

private lemma getVert_dist_of_mem_treeSeg {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v w : V} (hw : w ∈ treeSeg hT u v) :
    (treePath hT u v).getVert (T.dist u w) = w := by
  obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw
  rw [treePath_length hT u v] at hi
  rw [dist_getVert_treePath hT u v hi]

private lemma eq_of_mem_treeSeg_of_dist_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v z₁ z₂ : V} (h₁ : z₁ ∈ treeSeg hT u v) (h₂ : z₂ ∈ treeSeg hT u v)
    (hd : T.dist u z₁ = T.dist u z₂) : z₁ = z₂ := by
  rw [← getVert_dist_of_mem_treeSeg hT h₁, ← getVert_dist_of_mem_treeSeg hT h₂, hd]

private lemma dist_subsegment_of_mem_treeSeg {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v z₁ z₂ : V} (h₁ : z₁ ∈ treeSeg hT u v) (h₂ : z₂ ∈ treeSeg hT u v)
    (hle : T.dist u z₁ ≤ T.dist u z₂) :
    T.dist z₁ z₂ = T.dist u z₂ - T.dist u z₁ := by
  let p := treePath hT u v
  let i := T.dist u z₁
  let j := T.dist u z₂
  have hj_le : j ≤ p.length := by
    rw [treePath_length hT u v]
    have := (mem_treeSeg_iff_dist hT u v z₂).mp h₂
    omega
  have hsub_path : ((p.take j).drop i).IsPath := ((treePath_isPath hT u v).take j).drop i
  have hlen := isPath_length_eq_dist hT hsub_path
  rw [SimpleGraph.Walk.drop_length, SimpleGraph.Walk.take_length,
    Nat.min_eq_left hj_le] at hlen
  have hstart : (p.take j).getVert i = z₁ := by
    rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right hle]
    exact getVert_dist_of_mem_treeSeg hT h₁
  have hend : p.getVert j = z₂ := getVert_dist_of_mem_treeSeg hT h₂
  rw [hstart, hend] at hlen
  exact hlen.symm

private lemma treeAct_dist {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hT : T.IsTree) (hAdj : ∀ (g : G) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v)
    (g : G) (u v : V) :
    T.dist (g • u) (g • v) = T.dist u v := by
  let f : T →g T := ⟨fun w => g • w, fun h => (hAdj g _ _).mpr h⟩
  have hf : Function.Injective f := fun _ _ h => smul_left_cancel_of_group g h
  have hp : ((treePath hT u v).map f).IsPath := (treePath_isPath hT u v).map hf
  have hlen := isPath_length_eq_dist hT hp
  rw [SimpleGraph.Walk.length_map, treePath_length hT u v] at hlen
  exact hlen.symm

private lemma smul_mem_treeSeg {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hT : T.IsTree) (hAdj : ∀ (g : G) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v)
    (g : G) {u v w : V} (hw : w ∈ treeSeg hT u v) :
    g • w ∈ treeSeg hT (g • u) (g • v) := by
  rw [mem_treeSeg_iff_dist] at hw ⊢
  rwa [treeAct_dist hT hAdj, treeAct_dist hT hAdj, treeAct_dist hT hAdj]

private lemma exists_tree_median {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v w : V) :
    ∃ m : V, m ∈ treeSeg hT u v ∧ m ∈ treeSeg hT v w ∧ m ∈ treeSeg hT u w := by
  let p := treePath hT u v
  have h0 : p.getVert 0 ∈ treeSeg hT u w := by
    rw [SimpleGraph.Walk.getVert_zero, mem_treeSeg_iff_dist, T.dist_self, zero_add]
  obtain ⟨k, hk_le, hQk, hmax⟩ := exists_max_le p.length (fun i => p.getVert i ∈ treeSeg hT u w) h0
  let m := p.getVert k
  have hm_uv : m ∈ treeSeg hT u v := p.getVert_mem_support k
  have hm_uw : m ∈ treeSeg hT u w := hQk
  refine ⟨m, hm_uv, ?_, hm_uw⟩
  let q₁ : T.Walk v m := (p.drop k).reverse
  let q₂ : T.Walk m w := treePath hT m w
  have hq₁_path : q₁.IsPath := ((treePath_isPath hT u v).drop k).reverse
  have hq₂_path : q₂.IsPath := treePath_isPath hT m w
  have happ_path : (q₁.append q₂).IsPath := by
    rw [isPath_append_iff hT.isAcyclic hq₁_path hq₂_path]
    intro hq₁_nil hq₂_nil heq
    have hdrop_not_nil : ¬ (p.drop k).Nil := fun h => hq₁_nil (SimpleGraph.Walk.nil_reverse.mpr h)
    have hk_lt : k < p.length := by
      by_contra hge
      exact hdrop_not_nil ((SimpleGraph.Walk.nil_drop_iff p k).mpr (by omega))
    have hpen : q₁.penultimate = p.getVert (k + 1) := by
      change (p.drop k).reverse.penultimate = _
      rw [SimpleGraph.Walk.penultimate_reverse]
      exact SimpleGraph.Walk.drop_getVert p k 1
    have hsnd_eq : q₂.snd = p.getVert (k + 1) := heq.symm.trans hpen
    have htail_path : q₂.tail.IsPath := hq₂_path.tail
    have htail_len : q₂.tail.length = T.dist q₂.snd w := isPath_length_eq_dist hT htail_path
    have hq₂_len : q₂.tail.length + 1 = T.dist m w := by
      rw [SimpleGraph.Walk.length_tail_add_one hq₂_nil]
      exact treePath_length hT m w
    have hp_len : p.length = T.dist u v := treePath_length hT u v
    have hk_dist : T.dist u m = k :=
      dist_getVert_treePath hT u v (by omega : k ≤ T.dist u v)
    have hk1_dist : T.dist u (p.getVert (k + 1)) = k + 1 :=
      dist_getVert_treePath hT u v (by omega : k + 1 ≤ T.dist u v)
    have huw_dist : T.dist u m + T.dist m w = T.dist u w :=
      (mem_treeSeg_iff_dist hT u w m).mp hm_uw
    have hdist_snd_w : T.dist (p.getVert (k + 1)) w + 1 = T.dist m w := by
      rw [← hsnd_eq, ← htail_len]
      exact hq₂_len
    have hk1_mem : p.getVert (k + 1) ∈ treeSeg hT u w := by
      rw [mem_treeSeg_iff_dist]
      omega
    exact hmax (k + 1) (by omega) (by omega) hk1_mem
  have hvw_len := isPath_length_eq_dist hT happ_path
  rw [SimpleGraph.Walk.length_append, isPath_length_eq_dist hT hq₁_path,
    isPath_length_eq_dist hT hq₂_path] at hvw_len
  exact (mem_treeSeg_iff_dist hT v w m).mpr hvw_len

private def IsTreeConvex {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (S : Set V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, treeSeg hT u v ⊆ S

private lemma isTreeConvex_inter {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {S₁ S₂ : Set V} (h₁ : IsTreeConvex hT S₁) (h₂ : IsTreeConvex hT S₂) :
    IsTreeConvex hT (S₁ ∩ S₂) :=
  fun u hu v hv _ hw => ⟨h₁ u hu.1 v hv.1 hw, h₂ u hu.2 v hv.2 hw⟩

private lemma helly_three {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {S₁ S₂ S₃ : Set V}
    (h₁ : IsTreeConvex hT S₁) (h₂ : IsTreeConvex hT S₂) (h₃ : IsTreeConvex hT S₃)
    (h12 : (S₁ ∩ S₂).Nonempty) (h23 : (S₂ ∩ S₃).Nonempty) (h31 : (S₃ ∩ S₁).Nonempty) :
    (S₁ ∩ S₂ ∩ S₃).Nonempty := by
  obtain ⟨x, hx1, hx2⟩ := h12
  obtain ⟨y, hy2, hy3⟩ := h23
  obtain ⟨z, hz3, hz1⟩ := h31
  obtain ⟨m, hm_xy, hm_yz, hm_xz⟩ := exists_tree_median hT x y z
  exact ⟨m, ⟨h₁ x hx1 z hz1 hm_xz, h₂ x hx2 y hy2 hm_xy⟩, h₃ y hy3 z hz3 hm_yz⟩

private lemma helly_list {V ι : Type*} {T : SimpleGraph V} (hT : T.IsTree) :
    ∀ (L : List ι) (S : ι → Set V),
      (∀ i ∈ L, IsTreeConvex hT (S i)) →
      (∀ i ∈ L, ∀ j ∈ L, (S i ∩ S j).Nonempty) →
      ∃ v : V, ∀ i ∈ L, v ∈ S i
  | [], _, _, _ => ⟨hT.connected.nonempty.some, fun _ hi => by simp at hi⟩
  | [a], S, _, hpw => by
    obtain ⟨v, hv, _⟩ := hpw a (List.mem_singleton.mpr rfl) a (List.mem_singleton.mpr rfl)
    exact ⟨v, fun i hi => by
      rw [List.mem_singleton] at hi
      exact hi ▸ hv⟩
  | a :: b :: rest, S, hconv, hpw => by
    let S' : ι → Set V := fun i => S i ∩ S a
    have ha_mem : a ∈ a :: b :: rest := List.mem_cons_self
    have hconv' : ∀ i ∈ b :: rest, IsTreeConvex hT (S' i) := fun i hi =>
      isTreeConvex_inter hT (hconv i (List.mem_cons_of_mem a hi)) (hconv a ha_mem)
    have hpw' : ∀ i ∈ b :: rest, ∀ j ∈ b :: rest, (S' i ∩ S' j).Nonempty := by
      intro i hi j hj
      have hi' : i ∈ a :: b :: rest := List.mem_cons_of_mem a hi
      have hj' : j ∈ a :: b :: rest := List.mem_cons_of_mem a hj
      obtain ⟨w, ⟨hwi, hwj⟩, hwa⟩ :=
        helly_three hT (hconv i hi') (hconv j hj') (hconv a ha_mem)
          (hpw i hi' j hj') (hpw j hj' a ha_mem) (hpw a ha_mem i hi')
      exact ⟨w, ⟨hwi, hwa⟩, ⟨hwj, hwa⟩⟩
    obtain ⟨v, hv⟩ := helly_list hT (b :: rest) S' hconv' hpw'
    have hvb : v ∈ S' b := hv b List.mem_cons_self
    refine ⟨v, fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | htail
    · exact hvb.2
    · exact (hv i htail).1

private def seqWalk {V : Type*} {T : SimpleGraph V} (f : ℕ → V)
    (hadj : ∀ n : ℕ, T.Adj (f n) (f (n + 1))) (a : ℕ) :
    ∀ k : ℕ, T.Walk (f a) (f (a + k))
  | 0 => SimpleGraph.Walk.nil
  | k + 1 => (seqWalk f hadj a k).concat (hadj (a + k))

private lemma seqWalk_length {V : Type*} {T : SimpleGraph V} (f : ℕ → V)
    (hadj : ∀ n : ℕ, T.Adj (f n) (f (n + 1))) (a : ℕ) :
    ∀ k : ℕ, (seqWalk f hadj a k).length = k
  | 0 => rfl
  | k + 1 => by simp [seqWalk, seqWalk_length f hadj a k]

private lemma seqWalk_penultimate {V : Type*} {T : SimpleGraph V} (f : ℕ → V)
    (hadj : ∀ n : ℕ, T.Adj (f n) (f (n + 1))) (a k : ℕ) :
    (seqWalk f hadj a (k + 1)).penultimate = f (a + k) := by
  simp [seqWalk]

private lemma seqWalk_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsAcyclic) (f : ℕ → V)
    (hadj : ∀ n : ℕ, T.Adj (f n) (f (n + 1))) (hnb : ∀ n : ℕ, f (n + 2) ≠ f n) (a : ℕ) :
    ∀ k : ℕ, (seqWalk f hadj a k).IsPath
  | 0 => SimpleGraph.Walk.IsPath.nil
  | k + 1 => by
    have ih := seqWalk_isPath hT f hadj hnb a k
    change ((seqWalk f hadj a k).append (SimpleGraph.Walk.cons (hadj (a + k)) .nil)).IsPath
    rw [isPath_append_iff hT ih (hadj (a + k)).isPath_toWalk]
    intro hp_nil _
    cases k with
    | zero => exact absurd SimpleGraph.Walk.nil_nil hp_nil
    | succ m =>
      rw [seqWalk_penultimate]
      simp only [SimpleGraph.Walk.snd_cons]
      exact fun heq => hnb (a + m) heq.symm

private lemma seq_dist_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (f : ℕ → V)
    (hadj : ∀ n : ℕ, T.Adj (f n) (f (n + 1))) (hnb : ∀ n : ℕ, f (n + 2) ≠ f n) (a k : ℕ) :
    T.dist (f a) (f (a + k)) = k := by
  rw [← isPath_length_eq_dist hT (seqWalk_isPath hT.isAcyclic f hadj hnb a k), seqWalk_length]

/-! ### Part 4: Step 2 — Fixed Subtrees, Bridge Lemma, and Case 1 (All-Elliptic Amenability) -/

private lemma isTreeConvex_fixSet {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hT : T.IsTree) (hAdj : ∀ (g : G) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v)
    (g : G) :
    IsTreeConvex hT {v : V | g • v = v} := by
  intro u hu v hv w hw
  change g • u = u at hu
  change g • v = v at hv
  have hgw : g • w ∈ treeSeg hT u v := by
    have h := smul_mem_treeSeg hT hAdj g hw
    rwa [hu, hv] at h
  have hdist : T.dist u (g • w) = T.dist u w := by
    calc
      T.dist u (g • w) = T.dist (g • u) (g • w) := by rw [hu]
      _ = T.dist u w := treeAct_dist hT hAdj g u w
  exact eq_of_mem_treeSeg_of_dist_eq hT hgw hw hdist

private lemma elliptic_bridge_lemma {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hT : T.IsTree) (hAdj : ∀ (g : G) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v)
    (a b : G) (ha : ∃ u : V, a • u = u) (hb : ∃ v : V, b • v = v)
    (hab : ∃ w : V, (a * b) • w = w) :
    ({z : V | a • z = z} ∩ {z : V | b • z = z}).Nonempty := by
  by_contra hdisj
  have hno_common : ∀ z : V, ¬ (a • z = z ∧ b • z = z) :=
    fun z hz => hdisj ⟨z, hz.1, hz.2⟩
  obtain ⟨u₀, hu₀⟩ := ha
  obtain ⟨v₀, hv₀⟩ := hb
  obtain ⟨w₀, hw₀⟩ := hab
  let P : ℕ → Prop := fun n => ∃ u v : V, a • u = u ∧ b • v = v ∧ T.dist u v = n
  obtain ⟨L, ⟨u, v, hu, hv, huv_dist⟩, hL_min⟩ :=
    exists_min_nat P ⟨u₀, v₀, hu₀, hv₀, rfl⟩
  have hL_pos : 0 < L := by
    by_contra hL0
    have h0 : T.dist u v = 0 := by omega
    have heq : u = v := (hT.connected.dist_eq_zero_iff).mp h0
    subst heq
    exact hno_common u ⟨hu, hv⟩
  let p := treePath hT u v
  have hp_len : p.length = L := (treePath_length hT u v).trans huv_dist
  have hp_not_nil : ¬ p.Nil := by
    rw [SimpleGraph.Walk.not_nil_iff_lt_length]
    omega
  have hsnd_not_fix : a • p.snd ≠ p.snd := by
    intro hfix
    have htail_len : T.dist p.snd v = L - 1 := by
      have hp_path : p.IsPath := treePath_isPath hT u v
      have h1 : p.tail.length = T.dist p.snd v := isPath_length_eq_dist hT hp_path.tail
      have h2 : p.tail.length + 1 = p.length := SimpleGraph.Walk.length_tail_add_one hp_not_nil
      omega
    exact hL_min (L - 1) (by omega) ⟨p.snd, v, hfix, hv, htail_len⟩
  have huv_av_dist : T.dist u (a • v) = L := by
    calc
      T.dist u (a • v) = T.dist (a • u) (a • v) := by rw [hu]
      _ = T.dist u v := treeAct_dist hT hAdj a u v
      _ = L := huv_dist
  let q₁ : T.Walk v u := p.reverse
  let q₂ : T.Walk u (a • v) := treePath hT u (a • v)
  have hq₂_snd : q₂.snd = a • p.snd := by
    have hsnd_mem : p.snd ∈ treeSeg hT u v := p.getVert_mem_support 1
    have hasnd_mem : a • p.snd ∈ treeSeg hT u (a • v) := by
      have h := smul_mem_treeSeg hT hAdj a hsnd_mem
      rwa [hu] at h
    have hq₂_snd_mem : q₂.snd ∈ treeSeg hT u (a • v) := q₂.getVert_mem_support 1
    have hd1 : T.dist u q₂.snd = 1 :=
      dist_getVert_treePath hT u (a • v) (by omega : 1 ≤ T.dist u (a • v))
    have hd2 : T.dist u (a • p.snd) = 1 := by
      calc
        T.dist u (a • p.snd) = T.dist (a • u) (a • p.snd) := by rw [hu]
        _ = T.dist u p.snd := treeAct_dist hT hAdj a u p.snd
        _ = 1 := dist_getVert_treePath hT u v (by omega : 1 ≤ T.dist u v)
    exact eq_of_mem_treeSeg_of_dist_eq hT hq₂_snd_mem hasnd_mem (hd1.trans hd2.symm)
  have happ_path : (q₁.append q₂).IsPath := by
    rw [isPath_append_iff hT.isAcyclic (treePath_isPath hT u v).reverse (treePath_isPath hT u (a • v))]
    intro _ _ heq
    rw [SimpleGraph.Walk.penultimate_reverse, hq₂_snd] at heq
    exact hsnd_not_fix heq.symm
  have hv_av_dist : T.dist v (a • v) = 2 * L := by
    rw [← isPath_length_eq_dist hT happ_path, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_reverse, hp_len, treePath_length hT, huv_av_dist]
    omega
  have hvu_dist : T.dist v u = L := T.dist_comm.trans huv_dist
  have hu_on_seg : u ∈ treeSeg hT v (a • v) := by
    rw [mem_treeSeg_iff_dist, hvu_dist, huv_av_dist, hv_av_dist]
    omega
  let g := a * b
  have hgv : g • v = a • v := by
    change (a * b) • v = a • v
    rw [mul_smul, hv]
  obtain ⟨m, hm_vw, hm_wgv, hm_vgv⟩ := exists_tree_median hT v w₀ (g • v)
  have hd_vw : T.dist v m + T.dist m w₀ = T.dist v w₀ :=
    (mem_treeSeg_iff_dist hT v w₀ m).mp hm_vw
  have hd_wgv : T.dist w₀ m + T.dist m (g • v) = T.dist w₀ (g • v) :=
    (mem_treeSeg_iff_dist hT w₀ (g • v) m).mp hm_wgv
  have hd_vgv : T.dist v m + T.dist m (g • v) = T.dist v (g • v) :=
    (mem_treeSeg_iff_dist hT v (g • v) m).mp hm_vgv
  have hd_w_eq : T.dist w₀ (g • v) = T.dist v w₀ := by
    calc
      T.dist w₀ (g • v) = T.dist (g • w₀) (g • v) := by rw [hw₀]
      _ = T.dist w₀ v := treeAct_dist hT hAdj g w₀ v
      _ = T.dist v w₀ := T.dist_comm
  have hd_mw : T.dist m w₀ = T.dist w₀ m := T.dist_comm
  have hd_vgv_val : T.dist v (g • v) = 2 * L := by rwa [hgv]
  have hvm_eq_L : T.dist v m = L := by omega
  have hgm_mem : g • m ∈ treeSeg hT w₀ (g • v) := by
    rw [mem_treeSeg_iff_dist]
    have h1 : T.dist (g • v) (g • m) = T.dist v m := treeAct_dist hT hAdj g v m
    have h2 : T.dist (g • m) w₀ = T.dist m w₀ := by
      calc
        T.dist (g • m) w₀ = T.dist (g • m) (g • w₀) := by rw [hw₀]
        _ = T.dist m w₀ := treeAct_dist hT hAdj g m w₀
    have h3 : T.dist w₀ (g • m) = T.dist (g • m) w₀ := T.dist_comm
    have h4 : T.dist (g • m) (g • v) = T.dist (g • v) (g • m) := T.dist_comm
    omega
  have hgm_dist : T.dist w₀ (g • m) = T.dist w₀ m := by
    calc
      T.dist w₀ (g • m) = T.dist (g • w₀) (g • m) := by rw [hw₀]
      _ = T.dist w₀ m := treeAct_dist hT hAdj g w₀ m
  have hgm_eq : g • m = m := eq_of_mem_treeSeg_of_dist_eq hT hgm_mem hm_wgv hgm_dist
  have hm_in_vav : m ∈ treeSeg hT v (a • v) := by rwa [← hgv]
  have hm_eq_u : m = u :=
    eq_of_mem_treeSeg_of_dist_eq hT hm_in_vav hu_on_seg (hvm_eq_L.trans hvu_dist.symm)
  rw [hm_eq_u] at hgm_eq
  have hab_u : a • (b • u) = a • u := by
    calc
      a • (b • u) = (a * b) • u := (mul_smul a b u).symm
      _ = u := hgm_eq
      _ = a • u := hu.symm
  exact hno_common u ⟨hu, smul_left_cancel_of_group a hab_u⟩

private lemma amenable_of_all_elliptic {K V : Type*} [Group K] {T : SimpleGraph V} [MulAction K V]
    (hT : T.IsTree) (hAdj : ∀ (k : K) (u v : V), T.Adj (k • u) (k • v) ↔ T.Adj u v)
    (hstab : ∀ v : V, IsAmenableGroup (MulAction.stabilizer K v))
    (hall : ∀ k : K, ∃ v : V, k • v = v) :
    IsAmenableGroup K := by
  apply isAmenableGroup_of_fg_amenable
  intro K₀ hfg
  obtain ⟨_, S, _, hS_closure⟩ := Group.fg_iff'.mp hfg
  have hconv : ∀ s ∈ S.toList, IsTreeConvex hT {v : V | s.1 • v = v} :=
    fun s _ => isTreeConvex_fixSet hT hAdj s.1
  have hpw : ∀ s₁ ∈ S.toList, ∀ s₂ ∈ S.toList,
      ({v : V | s₁.1 • v = v} ∩ {v : V | s₂.1 • v = v}).Nonempty :=
    fun s₁ _ s₂ _ =>
      elliptic_bridge_lemma hT hAdj s₁.1 s₂.1 (hall s₁.1) (hall s₂.1) (hall (s₁.1 * s₂.1))
  obtain ⟨v₀, hv₀⟩ := helly_list hT S.toList (fun s : K₀ => {v : V | s.1 • v = v}) hconv hpw
  let M : Subgroup K₀ := MulAction.stabilizer K₀ v₀
  have hS_sub : (S : Set K₀) ⊆ (M : Set K₀) := by
    intro s hs
    have hs_list : s ∈ S.toList := Finset.mem_toList.mpr (Finset.mem_coe.mp hs)
    exact MulAction.mem_stabilizer_iff.mpr (hv₀ s hs_list)
  have htop_le : (⊤ : Subgroup K₀) ≤ M := by
    rw [← hS_closure]
    exact (Subgroup.closure_le (K := M)).mpr hS_sub
  have hk_fix : ∀ k : K₀, k.1 • v₀ = v₀ :=
    fun k => MulAction.mem_stabilizer_iff.mp (htop_le (Subgroup.mem_top k))
  let φ : K₀ →* MulAction.stabilizer K v₀ :=
    { toFun := fun k => ⟨k.1, MulAction.mem_stabilizer_iff.mpr (hk_fix k)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := fun _ _ h =>
    Subtype.ext (congrArg (fun z : MulAction.stabilizer K v₀ => z.1) h)
  exact isAmenableGroup_of_injective φ hφ (hstab v₀)

/-! ### Part 5: Hyperbolic Elements and Bi-Infinite Geodesic Axes -/

private structure HypAxis {G V : Type*} [Group G] (T : SimpleGraph V) [MulAction G V] (g : G) where
  α : ℤ → V
  L : ℕ
  L_pos : 0 < L
  adj : ∀ z : ℤ, T.Adj (α z) (α (z + 1))
  no_backtrack : ∀ z : ℤ, α (z + 2) ≠ α z
  trans_eq : ∀ z : ℤ, g • α z = α (z + (L : ℤ))

private noncomputable def hypAxisFun {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (g : G) {v₀ : V} (L : ℕ) (p₀ : T.Walk v₀ (g • v₀)) (z : ℤ) : V :=
  (g ^ (z / (L : ℤ))) • p₀.getVert (z % (L : ℤ)).toNat

private lemma hypAxisFun_decomp {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (g : G) {v₀ : V} {L : ℕ} (hL : 0 < L) (p₀ : T.Walk v₀ (g • v₀)) (hp₀ : p₀.length = L)
    (q : ℤ) (r : ℕ) (hr : r ≤ L) :
    hypAxisFun g L p₀ ((r : ℤ) + (L : ℤ) * q) = (g ^ q) • p₀.getVert r := by
  have hL_ne : (L : ℤ) ≠ 0 := by omega
  rcases lt_or_eq_of_le hr with hr_lt | hr_eq
  · have hdiv : ((r : ℤ) + (L : ℤ) * q) / (L : ℤ) = q := by
      rw [Int.add_mul_ediv_left (r : ℤ) q hL_ne,
        Int.ediv_eq_zero_of_lt (by omega : (0 : ℤ) ≤ (r : ℤ)) (by omega : (r : ℤ) < (L : ℤ)),
        zero_add]
    have hmod : ((r : ℤ) + (L : ℤ) * q) % (L : ℤ) = (r : ℤ) := by
      rw [Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (r : ℤ)) (by omega : (r : ℤ) < (L : ℤ))]
    simp [hypAxisFun, hdiv, hmod]
  · rw [hr_eq]
    have heq : (L : ℤ) + (L : ℤ) * q = (L : ℤ) * (q + 1) := by ring
    have hdiv : ((L : ℤ) * (q + 1)) / (L : ℤ) = q + 1 :=
      Int.mul_ediv_cancel_left (q + 1) hL_ne
    have hmod : ((L : ℤ) * (q + 1)) % (L : ℤ) = 0 :=
      Int.mul_emod_right (L : ℤ) (q + 1)
    rw [hypAxisFun, heq, hdiv, hmod]
    simp only [Int.toNat_zero, SimpleGraph.Walk.getVert_zero]
    rw [zpow_add, zpow_one, mul_smul, ← hp₀, SimpleGraph.Walk.getVert_length]

private noncomputable def buildHypAxis {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hT : T.IsTree) (hAdj : ∀ (g : G) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v)
    (hNoInv : ∀ (g : G) (u v : V), T.Adj u v → g • u ≠ v)
    (g : G) (hno_fix : ∀ v : V, g • v ≠ v) :
    HypAxis T g := by
  let v_init : V := hT.connected.nonempty.some
  let hmin_ex := exists_min_nat (fun n => ∃ v : V, T.dist v (g • v) = n) ⟨v_init, rfl⟩
  let L : ℕ := hmin_ex.choose
  let v₀ : V := hmin_ex.choose_spec.1.choose
  have hv₀ : T.dist v₀ (g • v₀) = L := hmin_ex.choose_spec.1.choose_spec
  have hL_min : ∀ j < L, ¬ ∃ v : V, T.dist v (g • v) = j := hmin_ex.choose_spec.2
  have hL_pos : 0 < L := by
    by_contra hL0
    have h0 : T.dist v₀ (g • v₀) = 0 := by omega
    exact hno_fix v₀ ((hT.connected.dist_eq_zero_iff).mp h0).symm
  let p₀ := treePath hT v₀ (g • v₀)
  have hp₀_path : p₀.IsPath := treePath_isPath hT v₀ (g • v₀)
  have hp₀_len : p₀.length = L := (treePath_length hT v₀ (g • v₀)).trans hv₀
  have hpen_ne_gsnd : p₀.penultimate ≠ g • p₀.snd := by
    intro heq
    by_cases hL1 : L = 1
    · have hp1 : p₀.length = 1 := hp₀_len.trans hL1
      have hpen : p₀.penultimate = v₀ := by
        change p₀.getVert (p₀.length - 1) = v₀
        rw [hp1]
        exact p₀.getVert_zero
      have hsnd : p₀.snd = g • v₀ := by
        change p₀.getVert 1 = g • v₀
        rw [← hp1]
        exact p₀.getVert_length
      have hadj_vgv : T.Adj v₀ (g • v₀) := T.dist_eq_one_iff_adj.mp (hv₀.trans hL1)
      rw [hpen, hsnd] at heq
      exact hNoInv g (g • v₀) v₀ hadj_vgv.symm heq.symm
    · have hL2 : 2 ≤ L := by omega
      have hsnd_mem : p₀.snd ∈ treeSeg hT v₀ (g • v₀) := p₀.getVert_mem_support 1
      have hpen_mem : p₀.penultimate ∈ treeSeg hT v₀ (g • v₀) := p₀.getVert_mem_support (p₀.length - 1)
      have hd_snd : T.dist v₀ p₀.snd = 1 :=
        dist_getVert_treePath hT v₀ (g • v₀) (by omega : 1 ≤ T.dist v₀ (g • v₀))
      have hd_pen : T.dist v₀ p₀.penultimate = L - 1 := by
        change T.dist v₀ (p₀.getVert (p₀.length - 1)) = L - 1
        rw [hp₀_len]
        exact dist_getVert_treePath hT v₀ (g • v₀) (by omega : L - 1 ≤ T.dist v₀ (g • v₀))
      have hd_sub : T.dist p₀.snd p₀.penultimate = L - 2 := by
        rw [dist_subsegment_of_mem_treeSeg hT hsnd_mem hpen_mem (by omega), hd_pen, hd_snd]
        omega
      rw [heq] at hd_sub
      exact hL_min (L - 2) (by omega) ⟨p₀.snd, hd_sub⟩
  refine
    { α := hypAxisFun g L p₀
      L := L
      L_pos := hL_pos
      adj := ?_
      no_backtrack := ?_
      trans_eq := ?_ }
  · intro z
    have hL_ne : (L : ℤ) ≠ 0 := by omega
    let q := z / (L : ℤ)
    let r := (z % (L : ℤ)).toNat
    have hm_nonneg : 0 ≤ z % (L : ℤ) := Int.emod_nonneg z hL_ne
    have hm_lt : z % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos z (by omega)
    have hr_eq : (r : ℤ) = z % (L : ℤ) := Int.toNat_of_nonneg hm_nonneg
    have hr_lt : r < L := by omega
    have hz_eq : z = (r : ℤ) + (L : ℤ) * q := by
      rw [hr_eq]
      exact (Int.emod_add_mul_ediv z (L : ℤ)).symm
    have hz1_eq : z + 1 = ((r + 1 : ℕ) : ℤ) + (L : ℤ) * q := by
      push_cast
      omega
    rw [hz1_eq, hz_eq, hypAxisFun_decomp g hL_pos p₀ hp₀_len q r (by omega),
      hypAxisFun_decomp g hL_pos p₀ hp₀_len q (r + 1) (by omega)]
    exact (hAdj (g ^ q) _ _).mpr (p₀.adj_getVert_succ (by omega))
  · intro z
    have hL_ne : (L : ℤ) ≠ 0 := by omega
    let q := z / (L : ℤ)
    let r := (z % (L : ℤ)).toNat
    have hm_nonneg : 0 ≤ z % (L : ℤ) := Int.emod_nonneg z hL_ne
    have hm_lt : z % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos z (by omega)
    have hr_eq : (r : ℤ) = z % (L : ℤ) := Int.toNat_of_nonneg hm_nonneg
    have hr_lt : r < L := by omega
    have hz_eq : z = (r : ℤ) + (L : ℤ) * q := by
      rw [hr_eq]
      exact (Int.emod_add_mul_ediv z (L : ℤ)).symm
    by_cases hr2 : r + 2 ≤ L
    · have hz2_eq : z + 2 = ((r + 2 : ℕ) : ℤ) + (L : ℤ) * q := by
        push_cast
        omega
      rw [hz2_eq, hz_eq, hypAxisFun_decomp g hL_pos p₀ hp₀_len q (r + 2) hr2,
        hypAxisFun_decomp g hL_pos p₀ hp₀_len q r (by omega)]
      intro heq
      have hvert := smul_left_cancel_of_group (g ^ q) heq
      have hidx : r + 2 = r := hp₀_path.getVert_injOn
        (show r + 2 ≤ p₀.length by omega) (show r ≤ p₀.length by omega) hvert
      omega
    · have hr_last : r = L - 1 := by omega
      have hz2_eq : z + 2 = ((1 : ℕ) : ℤ) + (L : ℤ) * (q + 1) := by
        have : (r : ℤ) = (L : ℤ) - 1 := by omega
        calc
          z + 2 = ((L : ℤ) - 1) + (L : ℤ) * q + 2 := by rw [hz_eq, this]
          _ = ((1 : ℕ) : ℤ) + (L : ℤ) * (q + 1) := by push_cast; ring
      rw [hz2_eq, hz_eq, hypAxisFun_decomp g hL_pos p₀ hp₀_len (q + 1) 1 (by omega),
        hypAxisFun_decomp g hL_pos p₀ hp₀_len q r (by omega)]
      rw [zpow_add, zpow_one, mul_smul]
      intro heq
      have hvert := smul_left_cancel_of_group (g ^ q) heq
      have hp_pen : p₀.getVert r = p₀.penultimate := by
        change p₀.getVert r = p₀.getVert (p₀.length - 1)
        rw [hp₀_len, hr_last]
      rw [hp_pen] at hvert
      exact hpen_ne_gsnd hvert.symm
  · intro z
    have hL_ne : (L : ℤ) ≠ 0 := by omega
    let q := z / (L : ℤ)
    let r := (z % (L : ℤ)).toNat
    have hm_nonneg : 0 ≤ z % (L : ℤ) := Int.emod_nonneg z hL_ne
    have hm_lt : z % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos z (by omega)
    have hr_eq : (r : ℤ) = z % (L : ℤ) := Int.toNat_of_nonneg hm_nonneg
    have hr_lt : r < L := by omega
    have hz_eq : z = (r : ℤ) + (L : ℤ) * q := by
      rw [hr_eq]
      exact (Int.emod_add_mul_ediv z (L : ℤ)).symm
    have hzL_eq : z + (L : ℤ) = (r : ℤ) + (L : ℤ) * (1 + q) := by
      rw [hz_eq]
      ring
    rw [hzL_eq, hz_eq, hypAxisFun_decomp g hL_pos p₀ hp₀_len (1 + q) r (by omega),
      hypAxisFun_decomp g hL_pos p₀ hp₀_len q r (by omega),
      zpow_add, zpow_one, mul_smul]

private def HypAxis.inv {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    {g : G} (A : HypAxis T g) : HypAxis T g⁻¹ where
  α z := A.α (-z)
  L := A.L
  L_pos := A.L_pos
  adj z := by
    have h := A.adj (-z - 1)
    have h1 : -z - 1 + 1 = -z := by omega
    have h2 : -(z + 1) = -z - 1 := by omega
    rw [h1] at h
    rw [h2]
    exact h.symm
  no_backtrack z := by
    have h := A.no_backtrack (-(z + 2))
    have h1 : -(z + 2) + 2 = -z := by omega
    rw [h1] at h
    exact fun heq => h heq.symm
  trans_eq z := by
    apply smul_left_cancel_of_group g
    have hlhs : g • (g⁻¹ • A.α (-z)) = A.α (-z) := by
      rw [← mul_smul, mul_inv_cancel, one_smul]
    rw [hlhs, A.trans_eq]
    congr 1
    omega

private def HypAxis.conj {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hAdj : ∀ (g : G) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v)
    {g : G} (A : HypAxis T g) (f : G) : HypAxis T (f * g * f⁻¹) where
  α z := f • A.α z
  L := A.L
  L_pos := A.L_pos
  adj z := (hAdj f _ _).mpr (A.adj z)
  no_backtrack z := fun h => A.no_backtrack z (smul_left_cancel_of_group f h)
  trans_eq z := by
    calc
      (f * g * f⁻¹) • (f • A.α z) = (f * g * (f⁻¹ * f)) • A.α z := by
        rw [← mul_smul, mul_assoc]
      _ = (f * g) • A.α z := by rw [inv_mul_cancel, mul_one]
      _ = f • (g • A.α z) := mul_smul f g _
      _ = f • A.α (z + (A.L : ℤ)) := by rw [A.trans_eq]

private lemma HypAxis.pow_smul {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    {g : G} (A : HypAxis T g) :
    ∀ (n : ℕ) (z : ℤ), (g ^ n) • A.α z = A.α (z + (n : ℤ) * (A.L : ℤ))
  | 0, z => by simp
  | n + 1, z => by
    rw [pow_add, pow_one, mul_smul, A.trans_eq, A.pow_smul n]
    congr 1
    push_cast
    ring

private lemma HypAxis.zpow_smul {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    {g : G} (A : HypAxis T g) (k : ℤ) (z : ℤ) :
    (g ^ k) • A.α z = A.α (z + k * (A.L : ℤ)) := by
  cases k with
  | ofNat n =>
    change (g ^ (n : ℤ)) • A.α z = _
    rw [zpow_natCast, A.pow_smul n z]
    rfl
  | negSucc n =>
    rw [zpow_negSucc]
    apply smul_left_cancel_of_group (g ^ (n + 1))
    have hlhs : (g ^ (n + 1)) • ((g ^ (n + 1))⁻¹ • A.α z) = A.α z := by
      rw [← mul_smul, mul_inv_cancel, one_smul]
    rw [hlhs, A.pow_smul (n + 1)]
    congr 1
    have hneg : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
    rw [hneg]
    ring

/-! ### Part 6: Projection onto a Geodesic Line in a Tree -/

private lemma line_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (α : ℤ → V) (hα_adj : ∀ z : ℤ, T.Adj (α z) (α (z + 1)))
    (hα_nb : ∀ z : ℤ, α (z + 2) ≠ α z) (m n : ℤ) :
    T.dist (α m) (α n) = (n - m).natAbs := by
  have aux : ∀ (a : ℤ) (k : ℕ), T.dist (α a) (α (a + (k : ℤ))) = k := by
    intro a k
    let f : ℕ → V := fun i => α (a + (i : ℤ))
    have hf_adj : ∀ i : ℕ, T.Adj (f i) (f (i + 1)) := by
      intro i
      change T.Adj (α (a + (i : ℤ))) (α (a + ((i + 1 : ℕ) : ℤ)))
      have heq : a + ((i + 1 : ℕ) : ℤ) = (a + (i : ℤ)) + 1 := by omega
      rw [heq]
      exact hα_adj _
    have hf_nb : ∀ i : ℕ, f (i + 2) ≠ f i := by
      intro i
      change α (a + ((i + 2 : ℕ) : ℤ)) ≠ α (a + (i : ℤ))
      have heq : a + ((i + 2 : ℕ) : ℤ) = (a + (i : ℤ)) + 2 := by omega
      rw [heq]
      exact hα_nb _
    have hd := seq_dist_eq hT f hf_adj hf_nb 0 k
    simpa [f] using hd
  by_cases hle : m ≤ n
  · let k : ℕ := (n - m).toNat
    have h1 : α (m + (k : ℤ)) = α n := congrArg α (by omega)
    have h2 : k = (n - m).natAbs := by omega
    rw [← h1, aux m k, h2]
  · let k : ℕ := (m - n).toNat
    have h1 : α (n + (k : ℤ)) = α m := congrArg α (by omega)
    have h2 : k = (n - m).natAbs := by omega
    rw [T.dist_comm, ← h1, aux n k, h2]

private lemma line_injective {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (α : ℤ → V) (hα_adj : ∀ z : ℤ, T.Adj (α z) (α (z + 1)))
    (hα_nb : ∀ z : ℤ, α (z + 2) ≠ α z) :
    Function.Injective α := by
  intro m n hmn
  have hd : T.dist (α m) (α n) = 0 := by rw [hmn, T.dist_self]
  rw [line_dist hT α hα_adj hα_nb] at hd
  omega

private lemma line_mem_treeSeg_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (α : ℤ → V) (hα_adj : ∀ z : ℤ, T.Adj (α z) (α (z + 1)))
    (hα_nb : ∀ z : ℤ, α (z + 2) ≠ α z) {a b : ℤ} (hab : a ≤ b) (w : V) :
    w ∈ treeSeg hT (α a) (α b) ↔ ∃ z : ℤ, a ≤ z ∧ z ≤ b ∧ w = α z := by
  have mem_of_le : ∀ z : ℤ, a ≤ z → z ≤ b → α z ∈ treeSeg hT (α a) (α b) := by
    intro z haz hzb
    rw [mem_treeSeg_iff_dist, line_dist hT α hα_adj hα_nb,
      line_dist hT α hα_adj hα_nb, line_dist hT α hα_adj hα_nb]
    omega
  constructor
  · intro hw
    have hdist : T.dist (α a) w + T.dist w (α b) = (b - a).natAbs := by
      rw [← line_dist hT α hα_adj hα_nb a b]
      exact (mem_treeSeg_iff_dist hT (α a) (α b) w).mp hw
    let z : ℤ := a + (T.dist (α a) w : ℤ)
    have haz : a ≤ z := by omega
    have hzb : z ≤ b := by omega
    have hz_mem : α z ∈ treeSeg hT (α a) (α b) := mem_of_le z haz hzb
    have hz_dist : T.dist (α a) (α z) = T.dist (α a) w := by
      rw [line_dist hT α hα_adj hα_nb]
      omega
    exact ⟨z, haz, hzb, eq_of_mem_treeSeg_of_dist_eq hT hw hz_mem hz_dist.symm⟩
  · rintro ⟨z, haz, hzb, rfl⟩
    exact mem_of_le z haz hzb

private lemma existsUnique_lineProj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (α : ℤ → V) (hα_adj : ∀ z : ℤ, T.Adj (α z) (α (z + 1)))
    (hα_nb : ∀ z : ℤ, α (z + 2) ≠ α z) (x : V) :
    ∃! p : ℤ, ∀ n : ℤ, T.dist x (α n) = T.dist x (α p) + (n - p).natAbs := by
  let D : ℤ := (T.dist x (α 0) : ℤ)
  let A : ℤ := -(D + 1)
  let B : ℤ := D + 1
  have hAB : A ≤ B := by omega
  obtain ⟨m, hm_xA, hm_AB, hm_xB⟩ := exists_tree_median hT x (α A) (α B)
  obtain ⟨p, hAp, hpB, rfl⟩ := (line_mem_treeSeg_iff hT α hα_adj hα_nb hAB m).mp hm_AB
  have hp_xA : T.dist x (α p) + (p - A).natAbs = T.dist x (α A) := by
    have h := (mem_treeSeg_iff_dist hT x (α A) (α p)).mp hm_xA
    rwa [line_dist hT α hα_adj hα_nb p A,
      show (A - p).natAbs = (p - A).natAbs by omega] at h
  have hp_xB : T.dist x (α p) + (B - p).natAbs = T.dist x (α B) := by
    have h := (mem_treeSeg_iff_dist hT x (α B) (α p)).mp hm_xB
    rwa [line_dist hT α hα_adj hα_nb p B] at h
  have hp_all : ∀ n : ℤ, T.dist x (α n) = T.dist x (α p) + (n - p).natAbs := by
    intro n
    let A' : ℤ := min A n - 1
    let B' : ℤ := max B n + 1
    have hA'A : A' < A := by omega
    have hBB' : B < B' := by omega
    have hA'n : A' ≤ n := by omega
    have hnB' : n ≤ B' := by omega
    have hA'B' : A' ≤ B' := by omega
    obtain ⟨m', hm'_xA', hm'_A'B', hm'_xB'⟩ := exists_tree_median hT x (α A') (α B')
    obtain ⟨p', hA'p', hp'B', rfl⟩ :=
      (line_mem_treeSeg_iff hT α hα_adj hα_nb hA'B' m').mp hm'_A'B'
    have hp'_xA' : T.dist x (α p') + (p' - A').natAbs = T.dist x (α A') := by
      have h := (mem_treeSeg_iff_dist hT x (α A') (α p')).mp hm'_xA'
      rwa [line_dist hT α hα_adj hα_nb p' A',
        show (A' - p').natAbs = (p' - A').natAbs by omega] at h
    have hp'_xB' : T.dist x (α p') + (B' - p').natAbs = T.dist x (α B') := by
      have h := (mem_treeSeg_iff_dist hT x (α B') (α p')).mp hm'_xB'
      rwa [line_dist hT α hα_adj hα_nb p' B'] at h
    have hp'_interval : ∀ z : ℤ, A' ≤ z → z ≤ B' →
        T.dist x (α z) = T.dist x (α p') + (z - p').natAbs := by
      intro z hA'z hzB'
      by_cases hzp' : z ≤ p'
      · have htr1 : T.dist x (α A') ≤ T.dist x (α z) + T.dist (α z) (α A') :=
          hT.connected.dist_triangle
        have htr2 : T.dist x (α z) ≤ T.dist x (α p') + T.dist (α p') (α z) :=
          hT.connected.dist_triangle
        rw [line_dist hT α hα_adj hα_nb] at htr1 htr2
        omega
      · have htr1 : T.dist x (α B') ≤ T.dist x (α z) + T.dist (α z) (α B') :=
          hT.connected.dist_triangle
        have htr2 : T.dist x (α z) ≤ T.dist x (α p') + T.dist (α p') (α z) :=
          hT.connected.dist_triangle
        rw [line_dist hT α hα_adj hα_nb] at htr1 htr2
        omega
    have hd_A_le : T.dist x (α A) ≤ 2 * T.dist x (α 0) + 1 := by
      have htr : T.dist x (α A) ≤ T.dist x (α 0) + T.dist (α 0) (α A) :=
        hT.connected.dist_triangle
      rw [line_dist hT α hα_adj hα_nb] at htr
      omega
    have hd_B_le : T.dist x (α B) ≤ 2 * T.dist x (α 0) + 1 := by
      have htr : T.dist x (α B) ≤ T.dist x (α 0) + T.dist (α 0) (α B) :=
        hT.connected.dist_triangle
      rw [line_dist hT α hα_adj hα_nb] at htr
      omega
    have hp'_At : T.dist x (α A) = T.dist x (α p') + (A - p').natAbs :=
      hp'_interval A (by omega) (by omega)
    have hp'_Bt : T.dist x (α B) = T.dist x (α p') + (B - p').natAbs :=
      hp'_interval B (by omega) (by omega)
    have hp'_eq_p : p' = p := by omega
    rw [← hp'_eq_p]
    exact hp'_interval n hA'n hnB'
  refine ⟨p, hp_all, fun q hq => ?_⟩
  have h1 := hp_all q
  have h2 := hq p
  omega

private noncomputable def lineProj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (α : ℤ → V) (hα_adj : ∀ z : ℤ, T.Adj (α z) (α (z + 1)))
    (hα_nb : ∀ z : ℤ, α (z + 2) ≠ α z) (x : V) : ℤ :=
  (existsUnique_lineProj hT α hα_adj hα_nb x).choose

private lemma lineProj_spec {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (α : ℤ → V) (hα_adj : ∀ z : ℤ, T.Adj (α z) (α (z + 1)))
    (hα_nb : ∀ z : ℤ, α (z + 2) ≠ α z) (x : V) (n : ℤ) :
    T.dist x (α n) = T.dist x (α (lineProj hT α hα_adj hα_nb x)) +
      (n - lineProj hT α hα_adj hα_nb x).natAbs :=
  (existsUnique_lineProj hT α hα_adj hα_nb x).choose_spec.1 n

private lemma lineProj_eq_of_spec {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (α : ℤ → V) (hα_adj : ∀ z : ℤ, T.Adj (α z) (α (z + 1)))
    (hα_nb : ∀ z : ℤ, α (z + 2) ≠ α z) {x : V} {p : ℤ}
    (hp : ∀ n : ℤ, T.dist x (α n) = T.dist x (α p) + (n - p).natAbs) :
    lineProj hT α hα_adj hα_nb x = p :=
  ((existsUnique_lineProj hT α hα_adj hα_nb x).choose_spec.2 p hp).symm

private lemma lineProj_self {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (α : ℤ → V) (hα_adj : ∀ z : ℤ, T.Adj (α z) (α (z + 1)))
    (hα_nb : ∀ z : ℤ, α (z + 2) ≠ α z) (k : ℤ) :
    lineProj hT α hα_adj hα_nb (α k) = k := by
  apply lineProj_eq_of_spec hT α hα_adj hα_nb
  intro n
  rw [T.dist_self, zero_add, line_dist hT α hα_adj hα_nb]

private lemma dist_eq_of_lineProj_lt {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (α : ℤ → V) (hα_adj : ∀ z : ℤ, T.Adj (α z) (α (z + 1)))
    (hα_nb : ∀ z : ℤ, α (z + 2) ≠ α z) {u v : V}
    (hlt : lineProj hT α hα_adj hα_nb u < lineProj hT α hα_adj hα_nb v) :
    T.dist u v =
      T.dist u (α (lineProj hT α hα_adj hα_nb u)) +
      (lineProj hT α hα_adj hα_nb v - lineProj hT α hα_adj hα_nb u).natAbs +
      T.dist v (α (lineProj hT α hα_adj hα_nb v)) := by
  let p := lineProj hT α hα_adj hα_nb u
  let q := lineProj hT α hα_adj hα_nb v
  change p < q at hlt
  change T.dist u v = T.dist u (α p) + (q - p).natAbs + T.dist v (α q)
  obtain ⟨m, hm_uq, hm_qv, hm_uv⟩ := exists_tree_median hT u (α q) v
  have hd_uq : T.dist u m + T.dist m (α q) = T.dist u (α q) :=
    (mem_treeSeg_iff_dist hT u (α q) m).mp hm_uq
  have hd_qv : T.dist (α q) m + T.dist m v = T.dist (α q) v :=
    (mem_treeSeg_iff_dist hT (α q) v m).mp hm_qv
  have hd_uv : T.dist u m + T.dist m v = T.dist u v :=
    (mem_treeSeg_iff_dist hT u v m).mp hm_uv
  have hu_at_q : T.dist u (α q) = T.dist u (α p) + (q - p).natAbs :=
    lineProj_spec hT α hα_adj hα_nb u q
  have hαp_mem : α p ∈ treeSeg hT u (α q) := by
    rw [mem_treeSeg_iff_dist, line_dist hT α hα_adj hα_nb p q]
    exact hu_at_q.symm
  by_cases hle : T.dist u (α p) ≤ T.dist u m
  · have hd_pm : T.dist (α p) m = T.dist u m - T.dist u (α p) :=
      dist_subsegment_of_mem_treeSeg hT hαp_mem hm_uq hle
    have hm_pq : m ∈ treeSeg hT (α p) (α q) := by
      rw [mem_treeSeg_iff_dist, line_dist hT α hα_adj hα_nb p q]
      omega
    obtain ⟨z, _, _, hmz⟩ := (line_mem_treeSeg_iff hT α hα_adj hα_nb hlt.le m).mp hm_pq
    have hv_at_z : T.dist v m = T.dist v (α q) + T.dist m (α q) := by
      rw [hmz, lineProj_spec hT α hα_adj hα_nb v z, line_dist hT α hα_adj hα_nb z q]
      have : (z - q).natAbs = (q - z).natAbs := by omega
      rw [this]
    have hcomm1 : T.dist (α q) m = T.dist m (α q) := T.dist_comm
    have hcomm2 : T.dist (α q) v = T.dist v (α q) := T.dist_comm
    have hcomm3 : T.dist m v = T.dist v m := T.dist_comm
    omega
  · have hle' : T.dist u m ≤ T.dist u (α p) := by omega
    have hd_mp : T.dist m (α p) = T.dist u (α p) - T.dist u m :=
      dist_subsegment_of_mem_treeSeg hT hm_uq hαp_mem hle'
    have hv_at_p : T.dist v (α p) = T.dist v (α q) + (p - q).natAbs :=
      lineProj_spec hT α hα_adj hα_nb v p
    have htr : T.dist v (α p) ≤ T.dist v m + T.dist m (α p) :=
      hT.connected.dist_triangle
    have hcomm1 : T.dist (α q) m = T.dist m (α q) := T.dist_comm
    have hcomm2 : T.dist (α q) v = T.dist v (α q) := T.dist_comm
    have hcomm3 : T.dist m v = T.dist v m := T.dist_comm
    exfalso
    omega

private lemma dist_eq_of_lineProj_ne {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (α : ℤ → V) (hα_adj : ∀ z : ℤ, T.Adj (α z) (α (z + 1)))
    (hα_nb : ∀ z : ℤ, α (z + 2) ≠ α z) {u v : V}
    (hne : lineProj hT α hα_adj hα_nb u ≠ lineProj hT α hα_adj hα_nb v) :
    T.dist u v =
      T.dist u (α (lineProj hT α hα_adj hα_nb u)) +
      (lineProj hT α hα_adj hα_nb v - lineProj hT α hα_adj hα_nb u).natAbs +
      T.dist v (α (lineProj hT α hα_adj hα_nb v)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact dist_eq_of_lineProj_lt hT α hα_adj hα_nb hlt
  · have hcomm : T.dist u v = T.dist v u := T.dist_comm
    rw [hcomm, dist_eq_of_lineProj_lt hT α hα_adj hα_nb hgt]
    omega

private lemma lineProj_zpow_smul {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hT : T.IsTree) (hAdj : ∀ (g : G) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v)
    {g : G} (A : HypAxis T g) (k : ℤ) (x : V) :
    lineProj hT A.α A.adj A.no_backtrack ((g ^ k) • x) =
      lineProj hT A.α A.adj A.no_backtrack x + k * (A.L : ℤ) := by
  let p := lineProj hT A.α A.adj A.no_backtrack x
  apply lineProj_eq_of_spec hT A.α A.adj A.no_backtrack
  intro n
  have hn_shift : A.α n = (g ^ k) • A.α (n - k * (A.L : ℤ)) := by
    rw [A.zpow_smul]
    congr 1
    ring
  calc
    T.dist ((g ^ k) • x) (A.α n)
      = T.dist ((g ^ k) • x) ((g ^ k) • A.α (n - k * (A.L : ℤ))) := by rw [hn_shift]
    _ = T.dist x (A.α (n - k * (A.L : ℤ))) := treeAct_dist hT hAdj (g ^ k) _ _
    _ = T.dist x (A.α p) + ((n - k * (A.L : ℤ)) - p).natAbs :=
        lineProj_spec hT A.α A.adj A.no_backtrack x _
    _ = T.dist ((g ^ k) • x) ((g ^ k) • A.α p) + (n - (p + k * (A.L : ℤ))).natAbs := by
        rw [treeAct_dist hT hAdj (g ^ k) x (A.α p)]
        congr 1
        omega
    _ = T.dist ((g ^ k) • x) (A.α (p + k * (A.L : ℤ))) +
        (n - (p + k * (A.L : ℤ))).natAbs := by
        rw [A.zpow_smul]

/-! ### Part 7: Tree Ends, Busemann Homomorphism (Subcase 2b), and Axis-End Stabilizer (Subcase 2a) -/

private structure TreeRay {V : Type*} (T : SimpleGraph V) where
  v : ℕ → V
  adj : ∀ n : ℕ, T.Adj (v n) (v (n + 1))
  no_backtrack : ∀ n : ℕ, v (n + 2) ≠ v n

private lemma TreeRay.injective {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r : TreeRay T) : Function.Injective r.v := by
  intro i j hij
  have hd : T.dist (r.v i) (r.v j) = 0 := by rw [hij, T.dist_self]
  by_cases hle : i ≤ j
  · have heq : i + (j - i) = j := by omega
    rw [← heq, seq_dist_eq hT r.v r.adj r.no_backtrack i (j - i)] at hd
    omega
  · have heq : j + (i - j) = i := by omega
    rw [T.dist_comm, ← heq, seq_dist_eq hT r.v r.adj r.no_backtrack j (i - j)] at hd
    omega

private def raySmul {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hAdj : ∀ (g : G) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v)
    (g : G) (r : TreeRay T) : TreeRay T where
  v n := g • r.v n
  adj n := (hAdj g _ _).mpr (r.adj n)
  no_backtrack n := fun h => r.no_backtrack n (smul_left_cancel_of_group g h)

private def RayEquiv {V : Type*} {T : SimpleGraph V} (r₁ r₂ : TreeRay T) : Prop :=
  ∃ a b : ℕ, ∀ k : ℕ, r₁.v (a + k) = r₂.v (b + k)

private def raySetoid {V : Type*} (T : SimpleGraph V) : Setoid (TreeRay T) :=
  ⟨RayEquiv,
    ⟨fun _ => ⟨0, 0, fun _ => rfl⟩,
     fun ⟨a, b, h⟩ => ⟨b, a, fun k => (h k).symm⟩,
     fun {r₁ r₂ r₃} ⟨a, b, h₁⟩ ⟨c, d, h₂⟩ =>
       ⟨a + c, d + b, fun k => by
         calc
           r₁.v ((a + c) + k) = r₁.v (a + (c + k)) := by rw [add_assoc]
           _ = r₂.v (b + (c + k)) := h₁ (c + k)
           _ = r₂.v (c + (b + k)) := by rw [← add_assoc, add_comm b c, add_assoc]
           _ = r₃.v (d + (b + k)) := h₂ (b + k)
           _ = r₃.v ((d + b) + k) := by rw [add_assoc]⟩⟩⟩

private abbrev TreeEnd {V : Type*} (T : SimpleGraph V) := Quotient (raySetoid T)

private def endSmul {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hAdj : ∀ (g : G) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v)
    (g : G) (ξ : TreeEnd T) : TreeEnd T :=
  Quotient.liftOn ξ (fun r => Quotient.mk (raySetoid T) (raySmul hAdj g r))
    (fun _ _ ⟨a, b, h⟩ => Quotient.sound ⟨a, b, fun k => congrArg (fun z => g • z) (h k)⟩)

private lemma rayEquiv_shift_unique {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r₁ r₂ : TreeRay T} {a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : ∀ k : ℕ, r₁.v (a₁ + k) = r₂.v (b₁ + k))
    (h₂ : ∀ k : ℕ, r₁.v (a₂ + k) = r₂.v (b₂ + k)) :
    (a₁ : ℤ) - (b₁ : ℤ) = (a₂ : ℤ) - (b₂ : ℤ) := by
  have heq : r₁.v (a₁ + b₂) = r₁.v (a₂ + b₁) := by
    calc
      r₁.v (a₁ + b₂) = r₂.v (b₁ + b₂) := h₁ b₂
      _ = r₂.v (b₂ + b₁) := by rw [add_comm]
      _ = r₁.v (a₂ + b₁) := (h₂ b₁).symm
  have hinj := r₁.injective hT heq
  omega

private lemma amenable_of_fixes_end {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hT : T.IsTree) (hAdj : ∀ (g : G) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v)
    (hstab : ∀ v : V, IsAmenableGroup (MulAction.stabilizer G v))
    (ξ : TreeEnd T) (hfix : ∀ g : G, endSmul hAdj g ξ = ξ) :
    IsAmenableGroup G := by
  refine Quotient.inductionOn ξ (fun r hr_fix => ?_) hfix
  have hex : ∀ g : G, ∃ p : ℕ × ℕ, ∀ k : ℕ, r.v (p.1 + k) = g • r.v (p.2 + k) := by
    intro g
    obtain ⟨a, b, hab⟩ := Quotient.exact (hr_fix g).symm
    exact ⟨(a, b), hab⟩
  let busZ : G → ℤ := fun g => ((hex g).choose.1 : ℤ) - ((hex g).choose.2 : ℤ)
  have busZ_spec : ∀ (g : G) (a b : ℕ),
      (∀ k : ℕ, r.v (a + k) = g • r.v (b + k)) → busZ g = (a : ℤ) - (b : ℤ) := by
    intro g a b hab
    exact rayEquiv_shift_unique (r₂ := raySmul hAdj g r) hT (hex g).choose_spec hab
  let β : G →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd (busZ g)
      map_one' := by
        have h1 : busZ 1 = (0 : ℕ) - (0 : ℕ) :=
          busZ_spec 1 0 0 (fun k => (one_smul G (r.v (0 + k))).symm)
        simp [h1]
      map_mul' := fun g₁ g₂ => by
        let p₁ := (hex g₁).choose
        have hp₁ : ∀ k : ℕ, r.v (p₁.1 + k) = g₁ • r.v (p₁.2 + k) := (hex g₁).choose_spec
        let p₂ := (hex g₂).choose
        have hp₂ : ∀ k : ℕ, r.v (p₂.1 + k) = g₂ • r.v (p₂.2 + k) := (hex g₂).choose_spec
        have hmul : ∀ k : ℕ,
            r.v ((p₁.1 + p₂.1) + k) = (g₁ * g₂) • r.v ((p₂.2 + p₁.2) + k) := by
          intro k
          calc
            r.v ((p₁.1 + p₂.1) + k) = r.v (p₁.1 + (p₂.1 + k)) := by rw [add_assoc]
            _ = g₁ • r.v (p₁.2 + (p₂.1 + k)) := hp₁ (p₂.1 + k)
            _ = g₁ • r.v (p₂.1 + (p₁.2 + k)) := by rw [← add_assoc, add_comm p₁.2 p₂.1, add_assoc]
            _ = g₁ • (g₂ • r.v (p₂.2 + (p₁.2 + k))) := by rw [hp₂ (p₁.2 + k)]
            _ = (g₁ * g₂) • r.v ((p₂.2 + p₁.2) + k) := by rw [mul_smul, add_assoc]
        have hbus := busZ_spec (g₁ * g₂) (p₁.1 + p₂.1) (p₂.2 + p₁.2) hmul
        rw [← ofAdd_add]
        apply congrArg Multiplicative.ofAdd
        change busZ (g₁ * g₂) = ((p₁.1 : ℤ) - (p₁.2 : ℤ)) + ((p₂.1 : ℤ) - (p₂.2 : ℤ))
        rw [hbus]
        push_cast
        ring }
  have hker_ell : ∀ k : β.ker, ∃ v : V, k • v = v := by
    intro k
    have hk0 : busZ k.1 = 0 := by
      have hk_mem : Multiplicative.ofAdd (busZ k.1) = 1 := MonoidHom.mem_ker.mp k.2
      exact Multiplicative.toAdd.injective hk_mem
    let p := (hex k.1).choose
    have hp : ∀ j : ℕ, r.v (p.1 + j) = k.1 • r.v (p.2 + j) := (hex k.1).choose_spec
    have hab_eq : p.1 = p.2 := by
      have : (p.1 : ℤ) - (p.2 : ℤ) = 0 := hk0
      omega
    refine ⟨r.v p.1, ?_⟩
    have h0 := hp 0
    rw [hab_eq] at h0 ⊢
    exact h0.symm
  have hker_adj : ∀ (k : β.ker) (u v : V), T.Adj (k • u) (k • v) ↔ T.Adj u v :=
    fun k u v => hAdj k.1 u v
  have hker_stab : ∀ v : V, IsAmenableGroup (MulAction.stabilizer β.ker v) :=
    fun v => isAmenableGroup_stabilizer_of_subgroup β.ker v (hstab v)
  have hker_amen : IsAmenableGroup β.ker :=
    amenable_of_all_elliptic hT hker_adj hker_stab hker_ell
  exact isAmenableGroup_of_hom_to_int β hker_amen

private def HypAxis.posRay {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    {g : G} (A : HypAxis T g) : TreeRay T where
  v n := A.α (n : ℤ)
  adj n := by
    have : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
    rw [this]
    exact A.adj (n : ℤ)
  no_backtrack n := by
    have : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by omega
    rw [this]
    exact A.no_backtrack (n : ℤ)

private def HypAxis.negRay {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    {g : G} (A : HypAxis T g) : TreeRay T :=
  A.inv.posRay

private def HypAxis.endPos {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    {g : G} (A : HypAxis T g) : TreeEnd T :=
  Quotient.mk (raySetoid T) A.posRay

private def HypAxis.endNeg {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    {g : G} (A : HypAxis T g) : TreeEnd T :=
  Quotient.mk (raySetoid T) A.negRay

private lemma HypAxis.endPos_ne_endNeg {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hT : T.IsTree) {g : G} (A : HypAxis T g) :
    A.endPos ≠ A.endNeg := by
  intro heq
  obtain ⟨a, b, hab⟩ := Quotient.exact heq
  have h1 : A.α ((a + 1 : ℕ) : ℤ) = A.α (-((b + 1 : ℕ) : ℤ)) := hab 1
  have hinj := line_injective hT A.α A.adj A.no_backtrack h1
  omega

private lemma HypAxis.inv_endPos {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    {g : G} (A : HypAxis T g) : A.inv.endPos = A.endNeg := rfl

private lemma HypAxis.inv_endNeg {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    {g : G} (A : HypAxis T g) : A.inv.endNeg = A.endPos := by
  apply Quotient.sound
  refine ⟨0, 0, fun k => ?_⟩
  change A.α (- -((0 + k : ℕ) : ℤ)) = A.α ((0 + k : ℕ) : ℤ)
  rw [neg_neg]

private lemma HypAxis.conj_endPos {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hAdj : ∀ (g : G) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v)
    {g : G} (A : HypAxis T g) (f : G) :
    (A.conj hAdj f).endPos = endSmul hAdj f A.endPos := rfl

private lemma HypAxis.conj_endNeg {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hAdj : ∀ (g : G) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v)
    {g : G} (A : HypAxis T g) (f : G) :
    (A.conj hAdj f).endNeg = endSmul hAdj f A.endNeg := rfl

private lemma HypAxis.pow_fixes_endPos {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hAdj : ∀ (g : G) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v)
    {g : G} (A : HypAxis T g) (n : ℕ) :
    endSmul hAdj (g ^ n) A.endPos = A.endPos := by
  apply Quotient.sound
  refine ⟨0, n * A.L, fun k => ?_⟩
  change (g ^ n) • A.α ((0 + k : ℕ) : ℤ) = A.α ((n * A.L + k : ℕ) : ℤ)
  rw [A.pow_smul]
  congr 1
  push_cast
  ring

private lemma endSmul_one {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hAdj : ∀ (g : G) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v) (ξ : TreeEnd T) :
    endSmul hAdj (1 : G) ξ = ξ := by
  refine Quotient.inductionOn ξ (fun r => ?_)
  apply Quotient.sound
  exact ⟨0, 0, fun k => one_smul G (r.v (0 + k))⟩

private lemma endSmul_mul {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hAdj : ∀ (g : G) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v)
    (g₁ g₂ : G) (ξ : TreeEnd T) :
    endSmul hAdj (g₁ * g₂) ξ = endSmul hAdj g₁ (endSmul hAdj g₂ ξ) := by
  refine Quotient.inductionOn ξ (fun r => ?_)
  apply Quotient.sound
  exact ⟨0, 0, fun k => mul_smul g₁ g₂ (r.v (0 + k))⟩

private lemma endSmul_cancel {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hAdj : ∀ (g : G) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v)
    (g : G) {ξ₁ ξ₂ : TreeEnd T} (h : endSmul hAdj g ξ₁ = endSmul hAdj g ξ₂) :
    ξ₁ = ξ₂ := by
  calc
    ξ₁ = endSmul hAdj (1 : G) ξ₁ := (endSmul_one hAdj ξ₁).symm
    _ = endSmul hAdj (g⁻¹ * g) ξ₁ := by rw [inv_mul_cancel]
    _ = endSmul hAdj g⁻¹ (endSmul hAdj g ξ₁) := endSmul_mul hAdj g⁻¹ g ξ₁
    _ = endSmul hAdj g⁻¹ (endSmul hAdj g ξ₂) := by rw [h]
    _ = endSmul hAdj (g⁻¹ * g) ξ₂ := (endSmul_mul hAdj g⁻¹ g ξ₂).symm
    _ = endSmul hAdj (1 : G) ξ₂ := by rw [inv_mul_cancel]
    _ = ξ₂ := endSmul_one hAdj ξ₂

private lemma amenable_of_preserves_axis_ends {G V : Type*} [Group G] {T : SimpleGraph V}
    [MulAction G V] (hT : T.IsTree)
    (hAdj : ∀ (g : G) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v)
    (hstab : ∀ v : V, IsAmenableGroup (MulAction.stabilizer G v))
    {g₀ : G} (A₀ : HypAxis T g₀)
    (hpres : ∀ h : G,
      (endSmul hAdj h A₀.endPos = A₀.endPos ∨ endSmul hAdj h A₀.endPos = A₀.endNeg) ∧
      (endSmul hAdj h A₀.endNeg = A₀.endPos ∨ endSmul hAdj h A₀.endNeg = A₀.endNeg)) :
    IsAmenableGroup G := by
  let H₀ : Subgroup G :=
    { carrier := {h : G | endSmul hAdj h A₀.endPos = A₀.endPos}
      one_mem' := endSmul_one hAdj A₀.endPos
      mul_mem' := fun {a b} ha hb => by
        change endSmul hAdj (a * b) A₀.endPos = A₀.endPos
        rw [endSmul_mul, hb, ha]
      inv_mem' := fun {a} ha => by
        change endSmul hAdj a⁻¹ A₀.endPos = A₀.endPos
        apply endSmul_cancel hAdj a
        rw [← endSmul_mul, mul_inv_cancel, endSmul_one, ha] }
  have h_swap : ∀ h : G, h ∉ H₀ →
      endSmul hAdj h A₀.endPos = A₀.endNeg ∧ endSmul hAdj h A₀.endNeg = A₀.endPos := by
    intro h hh
    have hp : endSmul hAdj h A₀.endPos = A₀.endNeg := by
      rcases (hpres h).1 with h1 | h2
      · exact absurd h1 hh
      · exact h2
    refine ⟨hp, ?_⟩
    rcases (hpres h).2 with h1 | h2
    · exact h1
    · exfalso
      exact A₀.endPos_ne_endNeg hT (endSmul_cancel hAdj h (hp.trans h2.symm))
  have h_dvd : H₀.index ∣ 2 := by
    rw [Subgroup.index_dvd_two_iff]
    by_cases hall : ∀ b : G, b ∈ H₀
    · exact ⟨1, fun b => Or.inr (hall b)⟩
    · obtain ⟨a, ha⟩ := Classical.not_forall.mp hall
      refine ⟨a, fun b => ?_⟩
      by_cases hb : b ∈ H₀
      · exact Or.inr hb
      · left
        change endSmul hAdj (b * a) A₀.endPos = A₀.endPos
        rw [endSmul_mul, (h_swap a ha).1, (h_swap b hb).2]
  have : H₀.FiniteIndex := ⟨fun h0 => by
    rw [h0] at h_dvd
    exact absurd (Nat.zero_dvd.mp h_dvd) (by decide)⟩
  have hH₀_adj : ∀ (k : H₀) (u v : V), T.Adj (k • u) (k • v) ↔ T.Adj u v :=
    fun k u v => hAdj k.1 u v
  have hH₀_stab : ∀ v : V, IsAmenableGroup (MulAction.stabilizer H₀ v) :=
    fun v => isAmenableGroup_stabilizer_of_subgroup H₀ v (hstab v)
  have hH₀_fix : ∀ k : H₀, endSmul hH₀_adj k A₀.endPos = A₀.endPos :=
    fun k => k.2
  have hH₀_amen : IsAmenableGroup H₀ :=
    amenable_of_fixes_end hT hH₀_adj hH₀_stab A₀.endPos hH₀_fix
  exact isAmenableGroup_of_finiteIndex H₀ hH₀_amen

/-! ### Part 8: Eventual Projection of Rays and Subcase 2c (Ping-Pong) -/

private lemma eq_alpha_of_adj_of_lineProj_ne {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (α : ℤ → V) (hα_adj : ∀ z : ℤ, T.Adj (α z) (α (z + 1)))
    (hα_nb : ∀ z : ℤ, α (z + 2) ≠ α z) {u v : V} (hadj : T.Adj u v)
    (hne : lineProj hT α hα_adj hα_nb u ≠ lineProj hT α hα_adj hα_nb v) :
    u ∈ Set.range α ∧ v ∈ Set.range α := by
  have hd := dist_eq_of_lineProj_ne hT α hα_adj hα_nb hne
  have hd1 : T.dist u v = 1 := T.dist_eq_one_iff_adj.mpr hadj
  have hu0 : T.dist u (α (lineProj hT α hα_adj hα_nb u)) = 0 := by omega
  have hv0 : T.dist v (α (lineProj hT α hα_adj hα_nb v)) = 0 := by omega
  exact ⟨⟨_, ((hT.connected.dist_eq_zero_iff).mp hu0).symm⟩,
    ⟨_, ((hT.connected.dist_eq_zero_iff).mp hv0).symm⟩⟩

private lemma ray_in_range_is_axis_end {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hT : T.IsTree) {g : G} (A : HypAxis T g) (r : TreeRay T) (k₀ : ℕ)
    (hin : ∀ j : ℕ, r.v (k₀ + j) ∈ Set.range A.α) :
    Quotient.mk (raySetoid T) r = A.endPos ∨ Quotient.mk (raySetoid T) r = A.endNeg := by
  let z : ℕ → ℤ := fun j => lineProj hT A.α A.adj A.no_backtrack (r.v (k₀ + j))
  have hrv : ∀ j : ℕ, r.v (k₀ + j) = A.α (z j) := by
    intro j
    obtain ⟨m, hm⟩ := hin j
    have hz : z j = m := by
      change lineProj hT A.α A.adj A.no_backtrack (r.v (k₀ + j)) = m
      rw [← hm, lineProj_self hT A.α A.adj A.no_backtrack m]
    rw [hz, hm]
  have hz_step : ∀ j : ℕ, z (j + 1) = z j + 1 ∨ z (j + 1) = z j - 1 := by
    intro j
    have hadj : T.Adj (A.α (z j)) (A.α (z (j + 1))) := by
      rw [← hrv j, ← hrv (j + 1), ← add_assoc]
      exact r.adj (k₀ + j)
    have hd : T.dist (A.α (z j)) (A.α (z (j + 1))) = 1 := T.dist_eq_one_iff_adj.mpr hadj
    rw [line_dist hT A.α A.adj A.no_backtrack] at hd
    omega
  have hz_nb : ∀ j : ℕ, z (j + 2) ≠ z j := by
    intro j heq
    apply r.no_backtrack (k₀ + j)
    have h1 : k₀ + j + 2 = k₀ + (j + 2) := by omega
    rw [h1, hrv (j + 2), hrv j, heq]
  rcases hz_step 0 with hpos | hneg
  · left
    have hz_pos : ∀ j : ℕ, z (j + 1) = z j + 1 := by
      intro j
      induction j with
      | zero => exact hpos
      | succ j ih =>
        rcases hz_step (j + 1) with h1 | h2
        · exact h1
        · exfalso
          have hnb := hz_nb j
          have heq : z (j + 2) = z j := by
            change z ((j + 1) + 1) = z j
            omega
          exact hnb heq
    have hz_all : ∀ j : ℕ, z j = z 0 + (j : ℤ) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [hz_pos j, ih]
        push_cast
        ring
    apply Quotient.sound
    let s : ℕ := (-z 0).toNat
    let t : ℕ := (z 0 + (s : ℤ)).toNat
    refine ⟨k₀ + s, t, fun k => ?_⟩
    change r.v ((k₀ + s) + k) = A.α ((t + k : ℕ) : ℤ)
    rw [add_assoc, hrv (s + k), hz_all (s + k)]
    congr 1
    omega
  · right
    have hz_neg : ∀ j : ℕ, z (j + 1) = z j - 1 := by
      intro j
      induction j with
      | zero => exact hneg
      | succ j ih =>
        rcases hz_step (j + 1) with h1 | h2
        · exfalso
          have hnb := hz_nb j
          have heq : z (j + 2) = z j := by
            change z ((j + 1) + 1) = z j
            omega
          exact hnb heq
        · exact h2
    have hz_all : ∀ j : ℕ, z j = z 0 - (j : ℤ) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [hz_neg j, ih]
        push_cast
        ring
    apply Quotient.sound
    let s : ℕ := (z 0).toNat
    let t : ℕ := ((s : ℤ) - z 0).toNat
    refine ⟨k₀ + s, t, fun k => ?_⟩
    change r.v ((k₀ + s) + k) = A.α (-((t + k : ℕ) : ℤ))
    rw [add_assoc, hrv (s + k), hz_all (s + k)]
    congr 1
    omega

private lemma eventual_lineProj_of_not_axis_end {G V : Type*} [Group G] {T : SimpleGraph V}
    [MulAction G V] (hT : T.IsTree) {g : G} (A : HypAxis T g) (r : TreeRay T)
    (hne_pos : Quotient.mk (raySetoid T) r ≠ A.endPos)
    (hne_neg : Quotient.mk (raySetoid T) r ≠ A.endNeg) :
    ∃ K : ℕ, ∀ k ≥ K,
      lineProj hT A.α A.adj A.no_backtrack (r.v k) =
        lineProj hT A.α A.adj A.no_backtrack (r.v K) := by
  by_cases hex_in : ∃ k_in : ℕ, r.v k_in ∈ Set.range A.α
  · obtain ⟨k_in, hk_in⟩ := hex_in
    have hnot_all : ¬ ∀ j : ℕ, r.v (k_in + j) ∈ Set.range A.α := by
      intro hall
      rcases ray_in_range_is_axis_end hT A r k_in hall with hp | hn
      · exact hne_pos hp
      · exact hne_neg hn
    obtain ⟨j_out, hj_out⟩ := Classical.not_forall.mp hnot_all
    obtain ⟨j₁, hj₁_out, hj₁_min⟩ :=
      exists_min_nat (fun j => r.v (k_in + j) ∉ Set.range A.α) hj_out
    have hj₁_pos : 0 < j₁ := by
      by_contra hj0
      have h0 : j₁ = 0 := by omega
      rw [h0, add_zero] at hj₁_out
      exact hj₁_out hk_in
    let j₀ : ℕ := j₁ - 1
    have hj₁_eq : j₁ = j₀ + 1 := by omega
    let K : ℕ := k_in + j₀
    have hK_in : r.v K ∈ Set.range A.α := by
      by_contra hK_out
      exact hj₁_min j₀ (by omega) hK_out
    have hK1_out : r.v (K + 1) ∉ Set.range A.α := by
      have : k_in + j₁ = K + 1 := by omega
      rwa [← this]
    let p : ℤ := lineProj hT A.α A.adj A.no_backtrack (r.v K)
    have hrK_eq : r.v K = A.α p := by
      obtain ⟨m, hm⟩ := hK_in
      have hp_m : p = m := by
        change lineProj hT A.α A.adj A.no_backtrack (r.v K) = m
        rw [← hm, lineProj_self hT A.α A.adj A.no_backtrack m]
      rw [hp_m, hm]
    have hstay : ∀ d : ℕ,
        lineProj hT A.α A.adj A.no_backtrack (r.v (K + d + 1)) = p ∧
          r.v (K + d + 1) ∉ Set.range A.α := by
      intro d
      induction d with
      | zero =>
        refine ⟨?_, hK1_out⟩
        by_contra hne
        have ⟨_, hmem⟩ := eq_alpha_of_adj_of_lineProj_ne hT A.α A.adj A.no_backtrack
          (r.adj K) (Ne.symm hne)
        exact hK1_out hmem
      | succ d ih =>
        have hproj : lineProj hT A.α A.adj A.no_backtrack (r.v (K + (d + 1) + 1)) = p := by
          by_contra hne
          have hne' : lineProj hT A.α A.adj A.no_backtrack (r.v (K + d + 1)) ≠
              lineProj hT A.α A.adj A.no_backtrack (r.v (K + d + 1 + 1)) := by
            rw [ih.1]
            exact Ne.symm hne
          have ⟨hmem, _⟩ := eq_alpha_of_adj_of_lineProj_ne hT A.α A.adj A.no_backtrack
            (r.adj (K + d + 1)) hne'
          exact ih.2 hmem
        refine ⟨hproj, ?_⟩
        rintro ⟨q, hq⟩
        have hqp : q = p := by
          have h1 := lineProj_self hT A.α A.adj A.no_backtrack q
          rw [hq] at h1
          exact h1.symm.trans hproj
        rw [hqp, ← hrK_eq] at hq
        have hidx := r.injective hT hq
        omega
    refine ⟨K, fun k hk => ?_⟩
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · have hk_eq : k = K + (k - K - 1) + 1 := by omega
      rw [hk_eq]
      exact (hstay (k - K - 1)).1
  · refine ⟨0, ?_⟩
    have hconst : ∀ k : ℕ,
        lineProj hT A.α A.adj A.no_backtrack (r.v k) =
          lineProj hT A.α A.adj A.no_backtrack (r.v 0) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have hout : r.v k ∉ Set.range A.α := fun h => hex_in ⟨k, h⟩
        have hsame : lineProj hT A.α A.adj A.no_backtrack (r.v (k + 1)) =
            lineProj hT A.α A.adj A.no_backtrack (r.v k) := by
          by_contra hne
          have ⟨hmem, _⟩ := eq_alpha_of_adj_of_lineProj_ne hT A.α A.adj A.no_backtrack
            (r.adj k) (Ne.symm hne)
          exact hout hmem
        exact hsame.trans ih
    exact fun k _ => hconst k

private lemma pow_endSmul_inj_of_ne_axis_ends {G V : Type*} [Group G] {T : SimpleGraph V}
    [MulAction G V] (hT : T.IsTree)
    (hAdj : ∀ (g : G) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v)
    {h₁ : G} (A₁ : HypAxis T h₁) {ξ η : TreeEnd T}
    (hξ_ne_neg : ξ ≠ A₁.endNeg) (hη_ne_pos : η ≠ A₁.endPos)
    {n₁ n₂ : ℕ} (h₁_eq : endSmul hAdj (h₁ ^ n₁) ξ = η)
    (h₂_eq : endSmul hAdj (h₁ ^ n₂) ξ = η) :
    n₁ = n₂ := by
  have hξ_ne_pos : ξ ≠ A₁.endPos := by
    rintro rfl
    exact hη_ne_pos (h₁_eq.symm.trans (A₁.pow_fixes_endPos hAdj n₁))
  have no_pos_period : ∀ k : ℕ, 0 < k → endSmul hAdj (h₁ ^ k) ξ ≠ ξ := by
    refine Quotient.inductionOn ξ (fun r hr_pos hr_neg k hk heq => ?_) hξ_ne_pos hξ_ne_neg
    obtain ⟨K, hK⟩ := eventual_lineProj_of_not_axis_end hT A₁ r hr_pos hr_neg
    obtain ⟨a, b, hab⟩ := Quotient.exact heq
    have hpt : (h₁ ^ k) • r.v (a + K) = r.v (b + K) := hab K
    have hlhs : lineProj hT A₁.α A₁.adj A₁.no_backtrack ((h₁ ^ k) • r.v (a + K)) =
        lineProj hT A₁.α A₁.adj A₁.no_backtrack (r.v K) + (k : ℤ) * (A₁.L : ℤ) := by
      rw [← zpow_natCast h₁ k, lineProj_zpow_smul hT hAdj A₁ (k : ℤ), hK (a + K) (by omega)]
    have hrhs : lineProj hT A₁.α A₁.adj A₁.no_backtrack (r.v (b + K)) =
        lineProj hT A₁.α A₁.adj A₁.no_backtrack (r.v K) := hK (b + K) (by omega)
    rw [hpt, hrhs] at hlhs
    have hL_pos := A₁.L_pos
    have hprod_pos : 0 < (k : ℤ) * (A₁.L : ℤ) := mul_pos (by omega) (by omega)
    omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsum : n₂ = n₁ + (n₂ - n₁) := by omega
    have hcomb : endSmul hAdj (h₁ ^ n₁) (endSmul hAdj (h₁ ^ (n₂ - n₁)) ξ) =
        endSmul hAdj (h₁ ^ n₁) ξ := by
      rw [← endSmul_mul, ← pow_add, ← hsum, h₂_eq, h₁_eq]
    exact no_pos_period (n₂ - n₁) (by omega) (endSmul_cancel hAdj (h₁ ^ n₁) hcomb)
  · have hsum : n₁ = n₂ + (n₁ - n₂) := by omega
    have hcomb : endSmul hAdj (h₁ ^ n₂) (endSmul hAdj (h₁ ^ (n₁ - n₂)) ξ) =
        endSmul hAdj (h₁ ^ n₂) ξ := by
      rw [← endSmul_mul, ← pow_add, ← hsum, h₁_eq, h₂_eq]
    exact no_pos_period (n₁ - n₂) (by omega) (endSmul_cancel hAdj (h₁ ^ n₂) hcomb)

private lemma avoid_four_subsingletons {B₁ B₂ B₃ B₄ : ℕ → Prop}
    (h₁ : ∀ a b, B₁ a → B₁ b → a = b)
    (h₂ : ∀ a b, B₂ a → B₂ b → a = b)
    (h₃ : ∀ a b, B₃ a → B₃ b → a = b)
    (h₄ : ∀ a b, B₄ a → B₄ b → a = b) :
    ∃ N : ℕ, ¬ B₁ N ∧ ¬ B₂ N ∧ ¬ B₃ N ∧ ¬ B₄ N := by
  classical
  let b₁ : ℕ := if h : ∃ n, B₁ n then h.choose + 1 else 0
  let b₂ : ℕ := if h : ∃ n, B₂ n then h.choose + 1 else 0
  let b₃ : ℕ := if h : ∃ n, B₃ n then h.choose + 1 else 0
  let b₄ : ℕ := if h : ∃ n, B₄ n then h.choose + 1 else 0
  let N : ℕ := max (max b₁ b₂) (max b₃ b₄)
  have avoid : ∀ (B : ℕ → Prop) (hB : ∀ a b, B a → B b → a = b),
      (if h : ∃ n, B n then h.choose + 1 else 0) ≤ N → ¬ B N := by
    intro B hB hle hBN
    have hex : ∃ n, B n := ⟨N, hBN⟩
    simp only [hex, ↓reduceDIte] at hle
    have heq : N = hex.choose := hB N hex.choose hBN hex.choose_spec
    omega
  exact ⟨N,
    avoid B₁ h₁ (le_trans (le_max_left b₁ b₂) (le_max_left _ _)),
    avoid B₂ h₂ (le_trans (le_max_right b₁ b₂) (le_max_left _ _)),
    avoid B₃ h₃ (le_trans (le_max_left b₃ b₄) (le_max_right _ _)),
    avoid B₄ h₄ (le_trans (le_max_right b₃ b₄) (le_max_right _ _))⟩

private lemma lineProj_const_on_halfTree {G V : Type*} [Group G] {T : SimpleGraph V}
    [MulAction G V] (hT : T.IsTree) {g h : G} (A : HypAxis T g) (B : HypAxis T h)
    {P : ℤ} {x : V}
    (hBq : lineProj hT A.α A.adj A.no_backtrack (B.α (lineProj hT B.α B.adj B.no_backtrack x)) = P)
    (hq_ne : lineProj hT B.α B.adj B.no_backtrack x ≠
      lineProj hT B.α B.adj B.no_backtrack (A.α P)) :
    lineProj hT A.α A.adj A.no_backtrack x = P := by
  by_contra hne
  let q : ℤ := lineProj hT B.α B.adj B.no_backtrack x
  let q' : ℤ := lineProj hT B.α B.adj B.no_backtrack (A.α P)
  let p : ℤ := lineProj hT A.α A.adj A.no_backtrack x
  have hq_ne' : q ≠ q' := hq_ne
  have hneA : lineProj hT A.α A.adj A.no_backtrack x ≠
      lineProj hT A.α A.adj A.no_backtrack (B.α q) := by
    rw [hBq]
    exact hne
  have hd1 : T.dist x (B.α q) = T.dist x (A.α p) + (P - p).natAbs + T.dist (B.α q) (A.α P) := by
    have h0 := dist_eq_of_lineProj_ne hT A.α A.adj A.no_backtrack hneA
    rwa [hBq] at h0
  have hxP : T.dist x (A.α P) = T.dist x (A.α p) + (P - p).natAbs :=
    lineProj_spec hT A.α A.adj A.no_backtrack x P
  have hd2 : T.dist x (A.α P) = T.dist x (B.α q) + (q' - q).natAbs + T.dist (A.α P) (B.α q') :=
    dist_eq_of_lineProj_ne hT B.α B.adj B.no_backtrack hq_ne
  omega

private lemma freeSubgroup2_of_disjoint_axis_ends.{u, v} {G : Type u} {V : Type v}
    [Group G] {T : SimpleGraph V} [MulAction G V] (hT : T.IsTree)
    (hAdj : ∀ (g : G) (u v : V), T.Adj (g • u) (g • v) ↔ T.Adj u v)
    {g h : G} (A : HypAxis T g) (B : HypAxis T h)
    (hpos_pos : B.endPos ≠ A.endPos) (hpos_neg : B.endPos ≠ A.endNeg)
    (hneg_pos : B.endNeg ≠ A.endPos) (hneg_neg : B.endNeg ≠ A.endNeg) :
    ContainsFreeSubgroup2 G := by
  obtain ⟨K₁, hK₁⟩ := eventual_lineProj_of_not_axis_end hT A B.posRay hpos_pos hpos_neg
  obtain ⟨K₂, hK₂⟩ := eventual_lineProj_of_not_axis_end hT A B.negRay hneg_pos hneg_neg
  let P₁ : ℤ := lineProj hT A.α A.adj A.no_backtrack (B.α (K₁ : ℤ))
  let P₂ : ℤ := lineProj hT A.α A.adj A.no_backtrack (B.α (-(K₂ : ℤ)))
  let q₁ : ℤ := lineProj hT B.α B.adj B.no_backtrack (A.α P₁)
  let q₂ : ℤ := lineProj hT B.α B.adj B.no_backtrack (A.α P₂)
  let R : ℕ := max (max (max K₁ K₂) (max q₁.natAbs q₂.natAbs)) (max P₁.natAbs P₂.natAbs) + 1
  let m : ℕ := 2 * R + 1
  have hP₁_bound : P₁.natAbs < R := by omega
  have hP₂_bound : P₂.natAbs < R := by omega
  have hm_eq : m = 2 * R + 1 := rfl
  have hX₁_proj : ∀ x : V, (R : ℤ) < lineProj hT B.α B.adj B.no_backtrack x →
      lineProj hT A.α A.adj A.no_backtrack x = P₁ := by
    intro x hx
    let q := lineProj hT B.α B.adj B.no_backtrack x
    have hq_nonneg : 0 ≤ q := by omega
    have hq_ge : K₁ ≤ q.toNat := by omega
    have hq_cast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq_nonneg
    have hBq : lineProj hT A.α A.adj A.no_backtrack (B.α q) = P₁ := by
      rw [← hq_cast]
      exact hK₁ q.toNat hq_ge
    have hq_ne : q ≠ q₁ := by omega
    exact lineProj_const_on_halfTree hT A B hBq hq_ne
  have hY₁_proj : ∀ x : V, lineProj hT B.α B.adj B.no_backtrack x < -(R : ℤ) →
      lineProj hT A.α A.adj A.no_backtrack x = P₂ := by
    intro x hx
    let q := lineProj hT B.α B.adj B.no_backtrack x
    have hnq_nonneg : 0 ≤ -q := by omega
    have hnq_ge : K₂ ≤ (-q).toNat := by omega
    have hnq_cast : -((-q).toNat : ℤ) = q := by
      have h := Int.toNat_of_nonneg hnq_nonneg
      omega
    have hBq : lineProj hT A.α A.adj A.no_backtrack (B.α q) = P₂ := by
      rw [← hnq_cast]
      exact hK₂ (-q).toNat hnq_ge
    have hq_ne : q ≠ q₂ := by omega
    exact lineProj_const_on_halfTree hT A B hBq hq_ne
  let X₀ : Set V := {x : V | (R : ℤ) < lineProj hT A.α A.adj A.no_backtrack x}
  let Y₀ : Set V := {x : V | lineProj hT A.α A.adj A.no_backtrack x < -(R : ℤ)}
  let X₁ : Set V := {x : V | (R : ℤ) < lineProj hT B.α B.adj B.no_backtrack x}
  let Y₁ : Set V := {x : V | lineProj hT B.α B.adj B.no_backtrack x < -(R : ℤ)}
  let a : ULift.{u} (Fin 2) → G := fun i => if i.down = 0 then g ^ m else h ^ m
  let X : ULift.{u} (Fin 2) → Set V := fun i => if i.down = 0 then X₀ else X₁
  let Y : ULift.{u} (Fin 2) → Set V := fun i => if i.down = 0 then Y₀ else Y₁
  have : Nontrivial (ULift.{u} (Fin 2)) :=
    ⟨ULift.up 0, ULift.up 1, fun h => by
      have h01 : (0 : Fin 2) = 1 := congrArg ULift.down h
      exact absurd h01 (by decide)⟩
  have hinj_ulift : Function.Injective (FreeGroup.lift a) := by
    refine FreeGroup.injective_lift_of_ping_pong a X Y ?_ ?_ ?_ ?_ ?_ ?_
    · intro i
      by_cases hi : i.down = 0
      · simp only [X, hi, ↓reduceIte]
        refine ⟨A.α ((R : ℤ) + 1), ?_⟩
        change (R : ℤ) < lineProj hT A.α A.adj A.no_backtrack (A.α ((R : ℤ) + 1))
        rw [lineProj_self hT A.α A.adj A.no_backtrack]
        omega
      · simp only [X, hi, ↓reduceIte]
        refine ⟨B.α ((R : ℤ) + 1), ?_⟩
        change (R : ℤ) < lineProj hT B.α B.adj B.no_backtrack (B.α ((R : ℤ) + 1))
        rw [lineProj_self hT B.α B.adj B.no_backtrack]
        omega
    · intro i j hij
      refine Set.disjoint_left.mpr fun x hxi hxj => ?_
      by_cases hi : i.down = 0 <;> by_cases hj : j.down = 0
      · exact hij (Equiv.ulift.injective (hi.trans hj.symm))
      · simp only [X, hi, hj, ↓reduceIte, X₀, X₁, Set.mem_ofPred_eq] at hxi hxj
        have hp := hX₁_proj x hxj
        rw [hp] at hxi
        omega
      · simp only [X, hi, hj, ↓reduceIte, X₀, X₁, Set.mem_ofPred_eq] at hxi hxj
        have hp := hX₁_proj x hxi
        rw [hp] at hxj
        omega
      · exfalso
        have hi1 : i.down.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
        have hj1 : j.down.1 ≠ 0 := fun h0 => hj (Fin.ext h0)
        have hi_lt : i.down.1 < 2 := i.down.2
        have hj_lt : j.down.1 < 2 := j.down.2
        have heq : i.down.1 = j.down.1 := by omega
        exact hij (Equiv.ulift.injective (Fin.ext heq))
    · intro i j hij
      refine Set.disjoint_left.mpr fun x hxi hxj => ?_
      by_cases hi : i.down = 0 <;> by_cases hj : j.down = 0
      · exact hij (Equiv.ulift.injective (hi.trans hj.symm))
      · simp only [Y, hi, hj, ↓reduceIte, Y₀, Y₁, Set.mem_ofPred_eq] at hxi hxj
        have hp := hY₁_proj x hxj
        rw [hp] at hxi
        omega
      · simp only [Y, hi, hj, ↓reduceIte, Y₀, Y₁, Set.mem_ofPred_eq] at hxi hxj
        have hp := hY₁_proj x hxi
        rw [hp] at hxj
        omega
      · exfalso
        have hi1 : i.down.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
        have hj1 : j.down.1 ≠ 0 := fun h0 => hj (Fin.ext h0)
        have hi_lt : i.down.1 < 2 := i.down.2
        have hj_lt : j.down.1 < 2 := j.down.2
        have heq : i.down.1 = j.down.1 := by omega
        exact hij (Equiv.ulift.injective (Fin.ext heq))
    · intro i j
      refine Set.disjoint_left.mpr fun x hxi hyj => ?_
      by_cases hi : i.down = 0 <;> by_cases hj : j.down = 0
      · simp only [X, Y, hi, hj, ↓reduceIte, X₀, Y₀, Set.mem_ofPred_eq] at hxi hyj
        omega
      · simp only [X, Y, hi, hj, ↓reduceIte, X₀, Y₁, Set.mem_ofPred_eq] at hxi hyj
        have hp := hY₁_proj x hyj
        rw [hp] at hxi
        omega
      · simp only [X, Y, hi, hj, ↓reduceIte, X₁, Y₀, Set.mem_ofPred_eq] at hxi hyj
        have hp := hX₁_proj x hxi
        rw [hp] at hyj
        omega
      · simp only [X, Y, hi, hj, ↓reduceIte, X₁, Y₁, Set.mem_ofPred_eq] at hxi hyj
        omega
    · intro i y hy
      rcases hy with ⟨x, hx, rfl⟩
      by_cases hi : i.down = 0
      · simp only [a, X, Y, hi, ↓reduceIte, Set.mem_compl_iff, Y₀, X₀, Set.mem_ofPred_eq] at hx ⊢
        rw [← zpow_natCast g m, lineProj_zpow_smul hT hAdj A (m : ℤ) x]
        have hLA : 1 ≤ (A.L : ℤ) := by have := A.L_pos; omega
        have hmL : (m : ℤ) ≤ (m : ℤ) * (A.L : ℤ) :=
          le_mul_of_one_le_right (by omega) hLA
        omega
      · simp only [a, X, Y, hi, ↓reduceIte, Set.mem_compl_iff, Y₁, X₁, Set.mem_ofPred_eq] at hx ⊢
        rw [← zpow_natCast h m, lineProj_zpow_smul hT hAdj B (m : ℤ) x]
        have hLB : 1 ≤ (B.L : ℤ) := by have := B.L_pos; omega
        have hmL : (m : ℤ) ≤ (m : ℤ) * (B.L : ℤ) :=
          le_mul_of_one_le_right (by omega) hLB
        omega
    · intro i y hy
      rcases hy with ⟨x, hx, rfl⟩
      by_cases hi : i.down = 0
      · change (a i)⁻¹ • x ∈ Y i
        simp only [a, X, Y, hi, ↓reduceIte, Set.mem_compl_iff, X₀, Y₀, Set.mem_ofPred_eq] at hx ⊢
        have hinv : (g ^ m)⁻¹ = g ^ (-(m : ℤ)) := by rw [zpow_neg, zpow_natCast]
        rw [hinv, lineProj_zpow_smul hT hAdj A (-(m : ℤ)) x]
        have hLA : 1 ≤ (A.L : ℤ) := by have := A.L_pos; omega
        have hmL : (m : ℤ) ≤ (m : ℤ) * (A.L : ℤ) :=
          le_mul_of_one_le_right (by omega) hLA
        have hneg_mul : (-(m : ℤ)) * (A.L : ℤ) = -((m : ℤ) * (A.L : ℤ)) := neg_mul _ _
        omega
      · change (a i)⁻¹ • x ∈ Y i
        simp only [a, X, Y, hi, ↓reduceIte, Set.mem_compl_iff, X₁, Y₁, Set.mem_ofPred_eq] at hx ⊢
        have hinv : (h ^ m)⁻¹ = h ^ (-(m : ℤ)) := by rw [zpow_neg, zpow_natCast]
        rw [hinv, lineProj_zpow_smul hT hAdj B (-(m : ℤ)) x]
        have hLB : 1 ≤ (B.L : ℤ) := by have := B.L_pos; omega
        have hmL : (m : ℤ) ≤ (m : ℤ) * (B.L : ℤ) :=
          le_mul_of_one_le_right (by omega) hLB
        have hneg_mul : (-(m : ℤ)) * (B.L : ℤ) = -((m : ℤ) * (B.L : ℤ)) := neg_mul _ _
        omega
  let e : FreeGroup (Fin 2) ≃* FreeGroup (ULift.{u} (Fin 2)) :=
    FreeGroup.freeGroupCongr Equiv.ulift.symm
  exact ⟨(FreeGroup.lift a).comp e.toMonoidHom, fun _ _ h => e.injective (hinj_ulift h)⟩

private lemma amenable_of_tree_action_no_inversion {H V : Type*} [Group H] {T : SimpleGraph V}
    [MulAction H V] (hT : T.IsTree)
    (hAdj : ∀ (h : H) (u v : V), T.Adj (h • u) (h • v) ↔ T.Adj u v)
    (hNoInv : ∀ (h : H) (u v : V), T.Adj u v → h • u ≠ v)
    (hstab : ∀ v : V, IsAmenableGroup (MulAction.stabilizer H v))
    (hNoF2 : ¬ ContainsFreeSubgroup2 H) :
    IsAmenableGroup H := by
  classical
  by_cases hall_ell : ∀ h : H, ∃ v : V, h • v = v
  · exact amenable_of_all_elliptic hT hAdj hstab hall_ell
  · obtain ⟨g₀, hg₀⟩ := Classical.not_forall.mp hall_ell
    have hg₀_hyp : ∀ v : V, g₀ • v ≠ v := fun v hv => hg₀ ⟨v, hv⟩
    let A₀ : HypAxis T g₀ := buildHypAxis hT hAdj hNoInv g₀ hg₀_hyp
    by_cases hpres : ∀ h : H,
        (endSmul hAdj h A₀.endPos = A₀.endPos ∨ endSmul hAdj h A₀.endPos = A₀.endNeg) ∧
        (endSmul hAdj h A₀.endNeg = A₀.endPos ∨ endSmul hAdj h A₀.endNeg = A₀.endNeg)
    · exact amenable_of_preserves_axis_ends hT hAdj hstab A₀ hpres
    · by_cases hfix_end : ∃ ξ : TreeEnd T, ∀ h : H, endSmul hAdj h ξ = ξ
      · obtain ⟨ξ, hξ⟩ := hfix_end
        exact amenable_of_fixes_end hT hAdj hstab ξ hξ
      · exfalso
        apply hNoF2
        obtain ⟨f₁, hf₁⟩ := Classical.not_forall.mp hpres
        have ⟨g, ⟨A, hf₁_pos⟩⟩ :
            ∃ (g : H) (A : HypAxis T g),
              endSmul hAdj f₁ A.endPos ≠ A.endPos ∧ endSmul hAdj f₁ A.endPos ≠ A.endNeg := by
          by_cases h1 : endSmul hAdj f₁ A₀.endPos = A₀.endPos ∨
              endSmul hAdj f₁ A₀.endPos = A₀.endNeg
          · have h2 : ¬ (endSmul hAdj f₁ A₀.endNeg = A₀.endPos ∨
                endSmul hAdj f₁ A₀.endNeg = A₀.endNeg) :=
              fun h2 => hf₁ ⟨h1, h2⟩
            obtain ⟨hn1, hn2⟩ := not_or.mp h2
            refine ⟨g₀⁻¹, A₀.inv, ?_, ?_⟩
            · rwa [A₀.inv_endPos]
            · rwa [A₀.inv_endPos, A₀.inv_endNeg]
          · obtain ⟨hp1, hp2⟩ := not_or.mp h1
            exact ⟨g₀, A₀, hp1, hp2⟩
        have ⟨f, hf_ends⟩ : ∃ f : H,
            endSmul hAdj f A.endPos ≠ A.endPos ∧
            endSmul hAdj f A.endPos ≠ A.endNeg ∧
            endSmul hAdj f A.endNeg ≠ A.endPos ∧
            endSmul hAdj f A.endNeg ≠ A.endNeg := by
          by_cases hf₁_neg : endSmul hAdj f₁ A.endNeg = A.endPos ∨
              endSmul hAdj f₁ A.endNeg = A.endNeg
          · let q : TreeEnd T := endSmul hAdj f₁ A.endPos
            let p : TreeEnd T := endSmul hAdj f₁ A.endNeg
            let p' : TreeEnd T := if p = A.endPos then A.endNeg else A.endPos
            have hpp'_pair :
                (A.endPos = p ∧ A.endNeg = p') ∨ (A.endPos = p' ∧ A.endNeg = p) := by
              rcases hf₁_neg with hp_pos | hp_neg
              · left
                have hp_pos' : p = A.endPos := hp_pos
                exact ⟨hp_pos'.symm, (ite_eq_left hp_pos').symm⟩
              · right
                have hp_neg' : p = A.endNeg := hp_neg
                have hp_ne : p ≠ A.endPos := hp_neg' ▸ (A.endPos_ne_endNeg hT).symm
                exact ⟨(ite_eq_right hp_ne).symm, hp_neg'.symm⟩
            have hq_ne_p' : q ≠ p' := by
              rcases hpp'_pair with ⟨_, h2⟩ | ⟨h1, _⟩
              · rw [← h2]; exact hf₁_pos.2
              · rw [← h1]; exact hf₁_pos.1
            let h₁ : H := f₁ * g * f₁⁻¹
            let A₁ : HypAxis T h₁ := A.conj hAdj f₁
            have hA₁_pos : A₁.endPos = q := A.conj_endPos hAdj f₁
            have hA₁_neg : A₁.endNeg = p := A.conj_endNeg hAdj f₁
            have hnot_fix_p : ¬ ∀ h : H, endSmul hAdj h p = p :=
              fun hall => hfix_end ⟨p, hall⟩
            obtain ⟨f₂, hf₂⟩ := Classical.not_forall.mp hnot_fix_p
            have ⟨f₃, hf₃_pos, hf₃_neg⟩ : ∃ f₃ : H,
                endSmul hAdj f₃ A.endPos ≠ p ∧ endSmul hAdj f₃ A.endNeg ≠ p := by
              by_cases hf₂p' : endSmul hAdj f₂ p' = p
              · refine ⟨f₂ * f₁, ?_, ?_⟩
                · rw [endSmul_mul]
                  change endSmul hAdj f₂ q ≠ p
                  intro hbad
                  exact hq_ne_p' (endSmul_cancel hAdj f₂ (hbad.trans hf₂p'.symm))
                · rw [endSmul_mul]
                  exact hf₂
              · refine ⟨f₂, ?_, ?_⟩
                · rcases hpp'_pair with ⟨h1, _⟩ | ⟨h1, _⟩
                  · rw [h1]; exact hf₂
                  · rw [h1]; exact hf₂p'
                · rcases hpp'_pair with ⟨_, h2⟩ | ⟨_, h2⟩
                  · rw [h2]; exact hf₂p'
                  · rw [h2]; exact hf₂
            let ξ₁ := endSmul hAdj f₃ A.endPos
            let ξ₂ := endSmul hAdj f₃ A.endNeg
            have hξ₁ : ξ₁ ≠ A₁.endNeg := by rwa [hA₁_neg]
            have hξ₂ : ξ₂ ≠ A₁.endNeg := by rwa [hA₁_neg]
            have hpos_ne_q : A.endPos ≠ A₁.endPos := by rw [hA₁_pos]; exact hf₁_pos.1.symm
            have hneg_ne_q : A.endNeg ≠ A₁.endPos := by rw [hA₁_pos]; exact hf₁_pos.2.symm
            obtain ⟨N, hN₁, hN₂, hN₃, hN₄⟩ := avoid_four_subsingletons
              (B₁ := fun n => endSmul hAdj (h₁ ^ n) ξ₁ = A.endPos)
              (B₂ := fun n => endSmul hAdj (h₁ ^ n) ξ₁ = A.endNeg)
              (B₃ := fun n => endSmul hAdj (h₁ ^ n) ξ₂ = A.endPos)
              (B₄ := fun n => endSmul hAdj (h₁ ^ n) ξ₂ = A.endNeg)
              (fun _ _ => pow_endSmul_inj_of_ne_axis_ends hT hAdj A₁ hξ₁ hpos_ne_q)
              (fun _ _ => pow_endSmul_inj_of_ne_axis_ends hT hAdj A₁ hξ₁ hneg_ne_q)
              (fun _ _ => pow_endSmul_inj_of_ne_axis_ends hT hAdj A₁ hξ₂ hpos_ne_q)
              (fun _ _ => pow_endSmul_inj_of_ne_axis_ends hT hAdj A₁ hξ₂ hneg_ne_q)
            refine ⟨h₁ ^ N * f₃, ?_, ?_, ?_, ?_⟩ <;> rw [endSmul_mul]
            · exact hN₁
            · exact hN₂
            · exact hN₃
            · exact hN₄
          · obtain ⟨hn1, hn2⟩ := not_or.mp hf₁_neg
            exact ⟨f₁, hf₁_pos.1, hf₁_pos.2, hn1, hn2⟩
        let B : HypAxis T (f * g * f⁻¹) := A.conj hAdj f
        have hB_pos : B.endPos = endSmul hAdj f A.endPos := A.conj_endPos hAdj f
        have hB_neg : B.endNeg = endSmul hAdj f A.endNeg := A.conj_endNeg hAdj f
        exact freeSubgroup2_of_disjoint_axis_ends hT hAdj A B
          (by rw [hB_pos]; exact hf_ends.1)
          (by rw [hB_pos]; exact hf_ends.2.1)
          (by rw [hB_neg]; exact hf_ends.2.2.1)
          (by rw [hB_neg]; exact hf_ends.2.2.2)

/-! ### Part 9: Main Theorem (Proposition 4.4) -/

/-- Proposition 4.4 (`prop:tree_closure`, Simplicial tree-action closure):
Let `Γ` act geometrically on a nonempty proper CAT(0) space `X` (assuming `AdamsBallmannCaprace`),
and act by simplicial automorphisms on a simplicial tree `(V, T)` (not assumed locally finite)
such that every vertex stabilizer satisfies `SatisfiesSTA`. Then `SatisfiesSTA Γ`. -/
theorem proposition_4_4_proof {Γ X V : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (hAB : AdamsBallmannCaprace Γ X hact)
    (T : SimpleGraph V) [MulAction Γ V] (hT : IsSimplicialTreeAction Γ V T)
    (hstab : ∀ v : V, SatisfiesSTA (MulAction.stabilizer Γ v)) :
    SatisfiesSTA Γ := by
  let : MulAction Γ (BaryVert T) := baryMulAction T hT.2
  have hT' : (baryGraph T).IsTree := baryGraph_isTree hT.1
  have hAdj' : ∀ (g : Γ) (x y : BaryVert T),
      (baryGraph T).Adj (g • x) (g • y) ↔ (baryGraph T).Adj x y :=
    baryGraph_adj_smul T hT.2
  have hNoInv' : ∀ (g : Γ) (x y : BaryVert T), (baryGraph T).Adj x y → g • x ≠ y :=
    baryGraph_no_inversion T hT.2
  have hstab' : ∀ x : BaryVert T, SatisfiesSTA (MulAction.stabilizer Γ x) :=
    bary_stabilizer_sta T hT.2 hstab
  intro H
  by_cases hF : ContainsFreeSubgroup2 H
  · exact Or.inr hF
  · left
    apply hAB H
    have hH_adj : ∀ (h : H) (x y : BaryVert T),
        (baryGraph T).Adj (h • x) (h • y) ↔ (baryGraph T).Adj x y :=
      fun h x y => hAdj' h.1 x y
    have hH_noInv : ∀ (h : H) (x y : BaryVert T), (baryGraph T).Adj x y → h • x ≠ y :=
      fun h x y hadj => hNoInv' h.1 x y hadj
    have hH_stab : ∀ x : BaryVert T, IsAmenableGroup (MulAction.stabilizer H x) := by
      intro x
      have hNoF2_stab : ¬ ContainsFreeSubgroup2 (MulAction.stabilizer H x) :=
        fun hFs => hF (containsFreeSubgroup2_of_subgroup hFs)
      let φ : MulAction.stabilizer H x →* MulAction.stabilizer Γ x :=
        { toFun := fun s =>
            ⟨s.1.1, MulAction.mem_stabilizer_iff.mpr (MulAction.mem_stabilizer_iff.mp s.2)⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hφ : Function.Injective φ := fun _ _ h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : MulAction.stabilizer Γ x => z.1) h))
      exact isAmenableGroup_of_virtuallyAbelian
        (isVirtuallyAbelian_of_injective_sta φ hφ (hstab' x) hNoF2_stab)
    exact amenable_of_tree_action_no_inversion hT' hH_adj hH_noInv hH_stab hF

end StrongTitsCAT0
