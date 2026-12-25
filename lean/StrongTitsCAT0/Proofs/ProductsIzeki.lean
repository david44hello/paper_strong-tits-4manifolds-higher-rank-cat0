-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Defs
public import StrongTitsCAT0.Proofs.Amenability
public import StrongTitsCAT0.Proofs.CAT0Basics

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Section 3: Products of Flat-Rank-Two and Spherical-Building Factors

Proves Theorem 1.2 / Theorem 3.1 (products of flat-rank-two and spherical-building factors)
from `ProductSplittingData` and `ProductTheoremInputs` using concrete `FactorSubspaceState`
satisfying `(I1)`–`(I2)` and genuine random-walk drift `HasPositiveDrift`:
- Constructs concrete symmetric finite-support generating measures `FinSuppProb H` for f.g. `H`;
- Proves Fekete subadditivity of `walkExpectedDist` and derives `exists_posDrift_factor` from
  Kesten's theorem on `X` plus `d_Y ≤ ∑ d_{W_i}`;
- Proves initial state construction and unbounded-factor existence directly from proper discontinuity;
- Proves Case 2 (parallel-set descent + circumcenter via `exists_fixed_point_of_isBounded_isClosedConvex`),
  Case 3 (Izeki invariant flat + Tits linear alternative + amenable extension), and
  Case 4 (uniform torsion bound + semisimple coordinate-hyperbolic extraction);
- Closes the complexity-minimizing induction `c(st) = ∑_{unb i} (d_i + 1 - r_i) ∈ ℕ`.
-/

@[expose] public section

namespace StrongTitsCAT0

/-! ### Helper Lemmas: `Group.FG`, Concrete Symmetric Measures, and Subadditive Drift -/

/-- Transport `Group.FG` along a group isomorphism. -/
lemma group_fg_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (hfg : Group.FG G₁) : Group.FG G₂ := by
  classical
  obtain ⟨F, hF⟩ := hfg
  refine ⟨F.image e, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hy : e.symm x ∈ Subsemigroup.closure (F : Set G₁) := by rw [hF]; trivial
  have hmap : ∀ z ∈ Subsemigroup.closure (F : Set G₁),
      e z ∈ Subsemigroup.closure ((F.image e : Finset G₂) : Set G₂) := by
    intro z hz
    refine Subsemigroup.closure_induction
      (p := fun w _ => e w ∈ Subsemigroup.closure ((F.image e : Finset G₂) : Set G₂))
      ?_ ?_ hz
    · intro w hw
      exact Subsemigroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem e hw))
    · intro a b _ _ ha hb
      rw [map_mul]; exact Subsemigroup.mul_mem _ ha hb
  simpa using hmap (e.symm x) hy

/-- Transport a `FinSuppProb` along a group isomorphism `e : G₁ ≃* G₂`. -/
noncomputable def FinSuppProb.mapMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (μ : FinSuppProb G₁) : FinSuppProb G₂ := by
  classical
  exact
    { supp := μ.supp.image e
      weight := fun g => μ.weight (e.symm g)
      nonneg := fun g => μ.nonneg (e.symm g)
      support_subset := fun g hg => by
        apply μ.support_subset
        intro hmem
        exact hg (Finset.mem_image.mpr ⟨e.symm g, hmem, e.apply_symm_apply g⟩)
      sum_eq_one := by
        rw [Finset.sum_image (fun a _ b _ h => e.injective h)]
        simpa using μ.sum_eq_one }

lemma FinSuppProb.mem_mapMulEquiv_supp {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (μ : FinSuppProb G₁) (g : G₂) :
    g ∈ (μ.mapMulEquiv e).supp ↔ e.symm g ∈ μ.supp := by
  classical
  dsimp only [FinSuppProb.mapMulEquiv]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro hg
    exact ⟨e.symm g, hg, e.apply_symm_apply g⟩

lemma FinSuppProb.mapMulEquiv_isSymmetric {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {μ : FinSuppProb G₁} (hsym : μ.IsSymmetric) :
    (μ.mapMulEquiv e).IsSymmetric := by
  intro g
  change μ.weight (e.symm g⁻¹) = μ.weight (e.symm g)
  rw [map_inv]
  exact hsym (e.symm g)

lemma FinSuppProb.mapMulEquiv_isGenerating {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {μ : FinSuppProb G₁} (hgen : μ.IsGenerating) :
    (μ.mapMulEquiv e).IsGenerating := by
  rw [FinSuppProb.IsGenerating, eq_top_iff]
  intro x _
  have hx : e.symm x ∈ Subgroup.closure {g : G₁ | 0 < μ.weight g} := by rw [hgen]; trivial
  have hmap : ∀ z ∈ Subgroup.closure {g : G₁ | 0 < μ.weight g},
      e z ∈ Subgroup.closure {g : G₂ | 0 < (μ.mapMulEquiv e).weight g} := by
    intro z hz
    refine Subgroup.closure_induction
      (p := fun w _ => e w ∈ Subgroup.closure {g : G₂ | 0 < (μ.mapMulEquiv e).weight g})
      ?_ ?_ ?_ ?_ hz
    · intro w hw
      apply Subgroup.subset_closure
      show 0 < μ.weight (e.symm (e w))
      simpa using hw
    · rw [map_one]; exact Subgroup.one_mem _
    · intro a b _ _ ha hb; rw [map_mul]; exact Subgroup.mul_mem _ ha hb
    · intro a _ ha; rw [map_inv]; exact Subgroup.inv_mem _ ha
  simpa using hmap (e.symm x) hx

/-- Every finitely generated group admits a concrete symmetric generating `FinSuppProb`. -/
lemma exists_symm_gen_prob {H : Type*} [Group H] (hfg : Group.FG H) :
    ∃ μ : FinSuppProb H, μ.IsSymmetric ∧ μ.IsGenerating := by
  classical
  obtain ⟨F, hF⟩ := hfg
  let S : Finset H := insert 1 (F ∪ F.image (·⁻¹))
  have h1S : (1 : H) ∈ S := Finset.mem_insert_self 1 _
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, h1S⟩)
  have hS_sym : ∀ g : H, g⁻¹ ∈ S ↔ g ∈ S := by
    intro g
    have haux : ∀ x : H, x ∈ S → x⁻¹ ∈ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simpa using h1S
      · rcases Finset.mem_union.mp hx' with hxF | hxInv
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxF))
        · rcases Finset.mem_image.mp hxInv with ⟨y, hyF, rfl⟩
          rw [inv_inv]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hyF)
    exact ⟨fun h => by simpa using haux g⁻¹ h, haux g⟩
  let μ : FinSuppProb H :=
    { supp := S
      weight := fun g => if g ∈ S then (S.card : ℝ)⁻¹ else 0
      nonneg := fun g => by split_ifs <;> positivity
      support_subset := fun g hg => ite_eq_right hg
      sum_eq_one := by
        calc ∑ g ∈ S, (if g ∈ S then (S.card : ℝ)⁻¹ else 0)
            = ∑ _g ∈ S, (S.card : ℝ)⁻¹ := Finset.sum_congr rfl fun g hg => ite_eq_left hg
          _ = (S.card : ℝ) * (S.card : ℝ)⁻¹ := by simp
          _ = 1 := mul_inv_cancel₀ hScard_pos.ne' }
  refine ⟨μ, ?_, ?_⟩
  · intro g
    change (if g⁻¹ ∈ S then (S.card : ℝ)⁻¹ else 0) = (if g ∈ S then (S.card : ℝ)⁻¹ else 0)
    simp only [hS_sym g]
  · rw [FinSuppProb.IsGenerating, eq_top_iff]
    intro x _
    have hx : x ∈ Subsemigroup.closure (F : Set H) := by rw [hF]; trivial
    refine Subsemigroup.closure_induction
      (p := fun w _ => w ∈ Subgroup.closure {g : H | 0 < μ.weight g}) ?_ ?_ hx
    · intro w hw
      apply Subgroup.subset_closure
      have hwS : w ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)
      show 0 < (if w ∈ S then (S.card : ℝ)⁻¹ else 0)
      rw [ite_eq_left_iff.mpr (fun h => absurd hwS h)]
      exact inv_pos.mpr hScard_pos
    · intro a b _ _ ha hb
      exact Subgroup.mul_mem _ ha hb

lemma pathWeight_nonneg {G : Type*} (μ : FinSuppProb G) {n : ℕ} (v : Fin n → μ.supp) :
    0 ≤ pathWeight μ v :=
  Finset.prod_nonneg fun i _ => μ.nonneg (v i).1

lemma sum_pathWeight_eq_one {G : Type*} (μ : FinSuppProb G) (n : ℕ) :
    ∑ v : Fin n → μ.supp, pathWeight μ v = 1 := by
  have h1 : ∑ v : Fin n → μ.supp, ∏ i : Fin n, μ.weight (v i).1 =
      ∏ _i : Fin n, ∑ x : μ.supp, μ.weight x.1 :=
    (Fintype.prod_sum (fun (_ : Fin n) (x : μ.supp) => μ.weight x.1)).symm
  have h2 : ∑ x : μ.supp, μ.weight x.1 = 1 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach μ.supp μ.weight]
    exact μ.sum_eq_one
  change ∑ v : Fin n → μ.supp, ∏ i : Fin n, μ.weight (v i).1 = 1
  rw [h1, Finset.prod_congr rfl fun _ _ => h2, Finset.prod_const_one]

lemma walkExpectedDist_nonneg {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (μ : FinSuppProb G) (o : X) (n : ℕ) :
    0 ≤ walkExpectedDist μ o n :=
  Finset.sum_nonneg fun v _ => mul_nonneg (pathWeight_nonneg μ v) dist_nonneg

lemma walkProd_append {G : Type*} [Group G] {m n : ℕ}
    (v₁ : Fin m → G) (v₂ : Fin n → G) :
    walkProd (Fin.append v₁ v₂) = walkProd v₁ * walkProd v₂ := by
  dsimp only [walkProd]
  rw [List.ofFn_fin_append, List.prod_append]

/-- Fekete subadditivity of `walkExpectedDist μ o` for any isometric action. -/
private lemma walkExpectedDist_subadditive {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) (μ : FinSuppProb G) (o : X) :
    Subadditive (fun n : ℕ => walkExpectedDist μ o n) := by
  intro m n
  let e : (Fin m → μ.supp) × (Fin n → μ.supp) ≃ (Fin (m + n) → μ.supp) :=
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) μ.supp).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl μ.supp))
  have he_app : ∀ (v₁ : Fin m → μ.supp) (v₂ : Fin n → μ.supp),
      e (v₁, v₂) = Fin.append v₁ v₂ := by
    intro v₁ v₂
    ext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp [e, Fin.append_left]
    · simp [e, Fin.append_right]
  have he_pw : ∀ (v₁ : Fin m → μ.supp) (v₂ : Fin n → μ.supp),
      pathWeight μ (e (v₁, v₂)) = pathWeight μ v₁ * pathWeight μ v₂ := by
    intro v₁ v₂
    rw [he_app]
    dsimp only [pathWeight]
    rw [Fin.prod_univ_add]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by simp [Fin.append_left]
    · exact Finset.prod_congr rfl fun j _ => by simp [Fin.append_right]
  have he_wp : ∀ (v₁ : Fin m → μ.supp) (v₂ : Fin n → μ.supp),
      walkProd (fun i => (e (v₁, v₂) i).1) =
        walkProd (fun i => (v₁ i).1) * walkProd (fun j => (v₂ j).1) := by
    intro v₁ v₂
    rw [he_app]
    have hfun : (fun i => (Fin.append v₁ v₂ i).1) =
        Fin.append (fun i => (v₁ i).1) (fun j => (v₂ j).1) := by
      ext i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [Fin.append_left, Fin.append_right]
    rw [hfun, walkProd_append]
  dsimp only [walkExpectedDist]
  rw [← Equiv.sum_comp e]
  calc ∑ p : (Fin m → μ.supp) × (Fin n → μ.supp),
        pathWeight μ (e p) * dist o (walkProd (fun i => (e p i).1) • o)
      ≤ ∑ p : (Fin m → μ.supp) × (Fin n → μ.supp),
          (pathWeight μ p.1 * pathWeight μ p.2 * dist o (walkProd (fun i => (p.1 i).1) • o) +
           pathWeight μ p.1 * pathWeight μ p.2 * dist o (walkProd (fun j => (p.2 j).1) • o)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [he_pw p.1 p.2, he_wp p.1 p.2, mul_smul]
        have htri : dist o (walkProd (fun i => (p.1 i).1) • (walkProd (fun j => (p.2 j).1) • o)) ≤
            dist o (walkProd (fun i => (p.1 i).1) • o) +
            dist o (walkProd (fun j => (p.2 j).1) • o) := by
          have h1 := dist_triangle o (walkProd (fun i => (p.1 i).1) • o)
            (walkProd (fun i => (p.1 i).1) • (walkProd (fun j => (p.2 j).1) • o))
          rw [(hiso (walkProd (fun i => (p.1 i).1))).dist_eq] at h1
          exact h1
        have hnn : 0 ≤ pathWeight μ p.1 * pathWeight μ p.2 :=
          mul_nonneg (pathWeight_nonneg μ p.1) (pathWeight_nonneg μ p.2)
        have hmul := mul_le_mul_of_nonneg_left htri hnn
        linarith
    _ = (∑ p : (Fin m → μ.supp) × (Fin n → μ.supp),
          pathWeight μ p.1 * pathWeight μ p.2 * dist o (walkProd (fun i => (p.1 i).1) • o)) +
        (∑ p : (Fin m → μ.supp) × (Fin n → μ.supp),
          pathWeight μ p.1 * pathWeight μ p.2 * dist o (walkProd (fun j => (p.2 j).1) • o)) :=
        Finset.sum_add_distrib
    _ = (∑ v₁ : Fin m → μ.supp, pathWeight μ v₁ * dist o (walkProd (fun i => (v₁ i).1) • o)) +
        (∑ v₂ : Fin n → μ.supp, pathWeight μ v₂ * dist o (walkProd (fun j => (v₂ j).1) • o)) := by
        congr 1
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun v₁ _ => ?_
          calc ∑ v₂ : Fin n → μ.supp,
                pathWeight μ v₁ * pathWeight μ v₂ * dist o (walkProd (fun i => (v₁ i).1) • o)
              = (∑ v₂ : Fin n → μ.supp, pathWeight μ v₂) *
                (pathWeight μ v₁ * dist o (walkProd (fun i => (v₁ i).1) • o)) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v₂ _ => by ring
            _ = pathWeight μ v₁ * dist o (walkProd (fun i => (v₁ i).1) • o) := by
                rw [sum_pathWeight_eq_one, one_mul]
        · rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun v₂ _ => ?_
          calc ∑ v₁ : Fin m → μ.supp,
                pathWeight μ v₁ * pathWeight μ v₂ * dist o (walkProd (fun j => (v₂ j).1) • o)
              = (∑ v₁ : Fin m → μ.supp, pathWeight μ v₁) *
                (pathWeight μ v₂ * dist o (walkProd (fun j => (v₂ j).1) • o)) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v₁ _ => by ring
            _ = pathWeight μ v₂ * dist o (walkProd (fun j => (v₂ j).1) • o) := by
                rw [sum_pathWeight_eq_one, one_mul]

/-- Every isometric random walk has a well-defined nonnegative linear drift limit `ℓ ≥ 0`. -/
lemma exists_walk_drift_limit {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) (μ : FinSuppProb G) (o : X) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧
      Filter.Tendsto (fun n : ℕ => walkExpectedDist μ o n / (n : ℝ)) Filter.atTop (nhds ℓ) := by
  have hsub := walkExpectedDist_subadditive hiso μ o
  have hbdd : BddBelow (Set.range fun n : ℕ => walkExpectedDist μ o n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (walkExpectedDist_nonneg μ o n) (Nat.cast_nonneg n)
  have htend := hsub.tendsto_lim hbdd
  have hnn : 0 ≤ hsub.lim :=
    ge_of_tendsto htend (Filter.Eventually.of_forall fun n =>
      div_nonneg (walkExpectedDist_nonneg μ o n) (Nat.cast_nonneg n))
  exact ⟨hsub.lim, hnn, htend⟩

lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, (a i) ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hai : 0 ≤ a i := ha i (Finset.mem_insert_self i t)
    have hat : 0 ≤ ∑ j ∈ t, a j :=
      Finset.sum_nonneg fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hih := ih fun j hj => ha j (Finset.mem_insert_of_mem hj)
    nlinarith

/-! ### Proved Induction Infrastructure: Initialization, Properness, Drift, Cases 2–4 -/

/-- The integer complexity `c(st) = ∑_{i : W_i unbounded} (d_i + 1 - r_i)` of a concrete
`FactorSubspaceState` in Section 3 of the preprint. -/
def splittingComplexity {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (S : ProductSplittingData Γ X) (st : FactorSubspaceState S) : ℕ :=
  ∑ i : Fin S.k, if st.unb i = true then S.d_i i + 1 - st.r i else 0

lemma state_r_le {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] {hact : IsGeometricAction Γ X} {S : ProductSplittingData Γ X}
    (hIn : ProductTheoremInputs Γ X hact S) (st : FactorSubspaceState S) (i : Fin S.k)
    (hunb : st.unb i = true) :
    st.r i ≤ S.d_i i :=
  hIn.kleiner_join_bound i (st.r i) (st.W i) (st.W_closedConvex i)
    (by simpa [hunb] using st.unb_spec i) ⟨st.P_embed i, st.P_dist_sq i⟩

/-- Increasing `r_j` by `1` (or turning factor `j` bounded) strictly decreases complexity. -/
lemma splittingComplexity_lt_of_inc {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] {hact : IsGeometricAction Γ X} {S : ProductSplittingData Γ X}
    (hIn : ProductTheoremInputs Γ X hact S) (st st' : FactorSubspaceState S) (j : Fin S.k)
    (hother : ∀ i : Fin S.k, i ≠ j → st'.unb i = st.unb i ∧ st'.r i = st.r i)
    (hunb : st.unb j = true)
    (hstep : (st'.unb j = true ∧ st'.r j = st.r j + 1) ∨
             (st'.unb j = false ∧ st'.r j = 0)) :
    splittingComplexity S st' < splittingComplexity S st := by
  dsimp only [splittingComplexity]
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hij : i = j
    · subst hij
      have hrle := state_r_le hIn st i hunb
      rcases hstep with ⟨hu', hr'⟩ | ⟨hu', _⟩
      · simp only [hunb, hu', ↓reduceIte, hr']; omega
      · simp only [hunb, hu', Bool.false_eq_true, ↓reduceIte]; omega
    · have ho := hother i hij
      simp only [ho.1, ho.2, le_rfl]
  · refine ⟨j, Finset.mem_univ j, ?_⟩
    have hrle := state_r_le hIn st j hunb
    rcases hstep with ⟨hu', hr'⟩ | ⟨hu', _⟩
    · simp only [hunb, hu', ↓reduceIte, hr']; omega
    · simp only [hunb, hu', Bool.false_eq_true, ↓reduceIte]; omega

/-- Construct the initial `FactorSubspaceState` with `r_i = 0`, `W_i = X_i`, `unb i = true`. -/
def initFactorState {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (S : ProductSplittingData Γ X)
    (H₁ : Subgroup S.Γ₀) (hfg : Group.FG H₁) (hnonam : ¬ IsAmenableGroup H₁)
    (o₀ : EuclideanSpace ℝ (Fin S.m)) (ho₀ : ∀ h : H₁, S.act_E.smul h.1 o₀ = o₀) :
    FactorSubspaceState S where
  H := H₁
  hfg := hfg
  hnonam := hnonam
  o₀ := o₀
  ho₀ := ho₀
  r := fun _ => 0
  W := fun _ => Set.univ
  w₀ := S.o_i
  w₀_mem := fun _ => Set.mem_univ _
  W_closedConvex := fun i => by
    let _ := S.instMetric i
    exact ⟨isClosed_univ, fun _ _ _ _ _ _ _ _ => Set.mem_univ _⟩
  W_inv := fun _ _ _ _ => Set.mem_univ _
  P_embed := fun _ _ x => x.1
  P_zero := fun _ _ => rfl
  P_dist_sq := fun i u v x y => by
    have huv : u = v := Subsingleton.elim u v
    subst huv
    simp
  P_equivar := fun _ _ _ _ => rfl
  unb := fun _ => true
  unb_spec := fun i => by simpa using S.unbounded_i i
  unb_zero_eq_univ := fun _ _ _ => rfl

/-- Unbounded-factor existence: if every factor were bounded (`W_i = {w₀ i}`), then `H`
would fix `S.embed o₀ w₀ ∈ X`, contradicting proper discontinuity of the infinite group `H`. -/
lemma exists_unbounded_factor {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (hact : IsGeometricAction Γ X) (S : ProductSplittingData Γ X)
    (st : FactorSubspaceState S) :
    ∃ i : Fin S.k, st.unb i = true := by
  by_contra hnone
  push Not at hnone
  let p : X := S.embed st.o₀ st.w₀
  have hfix_p : ∀ h : st.H, h.1.1 • p = p := by
    intro h
    dsimp only [p]
    rw [S.embed_equivar h.1 st.o₀ st.w₀, st.ho₀ h]
    congr 1
    funext i
    have hfi : st.unb i = false := Bool.eq_false_iff.mpr (hnone i)
    have hWi : st.W i = {st.w₀ i} := by simpa [hfi] using st.unb_spec i
    have hmem : (S.act_i i).smul h.1 (st.w₀ i) ∈ st.W i := st.W_inv i h (st.w₀ i) (st.w₀_mem i)
    rw [hWi, Set.mem_singleton_iff] at hmem
    exact hmem
  have hfinΓ := hact.2.2.1 {p} isCompact_singleton
  have hsub : (fun h : st.H => h.1.1) '' Set.univ ⊆
      {g : Γ | ((fun x : X => g • x) '' {p} ∩ {p}).Nonempty} := by
    rintro _ ⟨h, _, rfl⟩
    exact ⟨p, ⟨p, Set.mem_singleton p, hfix_p h⟩, Set.mem_singleton p⟩
  have hinj : Function.Injective (fun h : st.H => h.1.1) := fun a b hab =>
    Subtype.ext (Subtype.ext hab)
  have hfinH : (Set.univ : Set st.H).Finite :=
    Set.Finite.of_finite_image (hfinΓ.subset hsub) hinj.injOn
  have : Finite st.H := Set.finite_univ_iff.mp hfinH
  exact st.hnonam (isAmenableGroup_of_finite st.H)

/-- Positive-drift factor extraction: by Kesten's theorem on `X`, `d_Y ≤ ∑ d_{W_i}`, and
Fekete subadditivity on each factor `X_i`, at least one unbounded factor has positive drift. -/
lemma exists_posDrift_factor {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] {hact : IsGeometricAction Γ X} {S : ProductSplittingData Γ X}
    (hIn : ProductTheoremInputs Γ X hact S) (st : FactorSubspaceState S)
    (μ : FinSuppProb st.H) (hsym : μ.IsSymmetric) (hgen : μ.IsGenerating) :
    ∃ i : Fin S.k, st.unb i = true ∧
      (letI := S.instMetric i
       letI : MulAction st.H (S.X_i i) :=
         { smul := fun h x => (S.act_i i).smul h.1 x
           one_smul := fun x => (S.act_i i).one_smul x
           mul_smul := fun a b x => (S.act_i i).mul_smul a.1 b.1 x }
       HasPositiveDrift st.H (S.X_i i) μ (st.w₀ i)) := by
  let HΓ : Subgroup Γ := st.H.map S.Γ₀.subtype
  let eH : st.H ≃* HΓ := Subgroup.equivMapOfInjective st.H S.Γ₀.subtype Subtype.val_injective
  let μΓ : FinSuppProb HΓ := μ.mapMulEquiv eH
  let o : X := S.embed st.o₀ st.w₀
  have hKesten : HasPositiveDrift HΓ X μΓ o :=
    hIn.kesten_pos_drift HΓ o μΓ (group_fg_of_mulEquiv eH st.hfg)
      (fun ham => st.hnonam (isAmenableGroup_of_mulEquiv eH.symm ham))
      (FinSuppProb.mapMulEquiv_isSymmetric eH hsym)
      (FinSuppProb.mapMulEquiv_isGenerating eH hgen)
  rcases hKesten with ⟨ℓX, hℓX_pos, hℓX_lim⟩
  have hex_lim : ∀ i : Fin S.k, ∃ ℓ : ℝ, 0 ≤ ℓ ∧
      (letI := S.instMetric i
       letI : MulAction st.H (S.X_i i) :=
         { smul := fun h x => (S.act_i i).smul h.1 x
           one_smul := fun x => (S.act_i i).one_smul x
           mul_smul := fun a b x => (S.act_i i).mul_smul a.1 b.1 x }
       Filter.Tendsto (fun n : ℕ => walkExpectedDist μ (st.w₀ i) n / (n : ℝ))
         Filter.atTop (nhds ℓ)) := by
    intro i
    let _ := S.instMetric i
    let _ : MulAction st.H (S.X_i i) :=
      { smul := fun h x => (S.act_i i).smul h.1 x
        one_smul := fun x => (S.act_i i).one_smul x
        mul_smul := fun a b x => (S.act_i i).mul_smul a.1 b.1 x }
    exact exists_walk_drift_limit (fun h => S.act_i_isom i h.1) μ (st.w₀ i)
  choose ℓ hℓ_nn hℓ_lim using hex_lim
  have hdist_le_sum : ∀ h : st.H,
      dist o (h.1.1 • o) ≤
        ∑ i : Fin S.k, @dist (S.X_i i) (S.instMetric i).toDist (st.w₀ i) ((S.act_i i).smul h.1 (st.w₀ i)) := by
    intro h
    have hsq : dist o (h.1.1 • o) ^ 2 =
        ∑ i : Fin S.k, (@dist (S.X_i i) (S.instMetric i).toDist (st.w₀ i) ((S.act_i i).smul h.1 (st.w₀ i))) ^ 2 := by
      dsimp only [o]
      rw [S.embed_equivar h.1 st.o₀ st.w₀, S.embed_dist_sq, st.ho₀ h, dist_self, zero_pow (by norm_num), zero_add]
    have hle_sq := sum_sq_le_sq_sum Finset.univ
      (fun i : Fin S.k => @dist (S.X_i i) (S.instMetric i).toDist (st.w₀ i) ((S.act_i i).smul h.1 (st.w₀ i)))
      (fun i _ => @dist_nonneg (S.X_i i) (S.instMetric i).toPseudoMetricSpace _ _)
    have hsum_nn : 0 ≤ ∑ i : Fin S.k,
        @dist (S.X_i i) (S.instMetric i).toDist (st.w₀ i) ((S.act_i i).smul h.1 (st.w₀ i)) :=
      Finset.sum_nonneg fun i _ => @dist_nonneg (S.X_i i) (S.instMetric i).toPseudoMetricSpace _ _
    nlinarith [dist_nonneg (x := o) (y := h.1.1 • o)]
  have hexp_le : ∀ n : ℕ, walkExpectedDist μΓ o n ≤
      ∑ i : Fin S.k,
        (letI := S.instMetric i
         letI : MulAction st.H (S.X_i i) :=
           { smul := fun h x => (S.act_i i).smul h.1 x
             one_smul := fun x => (S.act_i i).one_smul x
             mul_smul := fun a b x => (S.act_i i).mul_smul a.1 b.1 x }
         walkExpectedDist μ (st.w₀ i) n) := by
    intro n
    let es : μ.supp ≃ μΓ.supp :=
      { toFun := fun x => ⟨eH x.1, (FinSuppProb.mem_mapMulEquiv_supp eH μ (eH x.1)).mpr (by simp [x.2])⟩
        invFun := fun y => ⟨eH.symm y.1, (FinSuppProb.mem_mapMulEquiv_supp eH μ y.1).mp y.2⟩
        left_inv := fun x => Subtype.ext (eH.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (eH.apply_symm_apply y.1) }
    let ev : (Fin n → μ.supp) ≃ (Fin n → μΓ.supp) := Equiv.arrowCongr (Equiv.refl (Fin n)) es
    have hpw : ∀ v : Fin n → μ.supp, pathWeight μΓ (ev v) = pathWeight μ v := by
      intro v
      dsimp only [pathWeight, ev, es, μΓ, FinSuppProb.mapMulEquiv]
      refine Finset.prod_congr rfl fun j _ => ?_
      exact congrArg μ.weight (eH.symm_apply_apply (v j).1)
    have hwp : ∀ v : Fin n → μ.supp,
        (walkProd (fun j => (ev v j).1)).1 = (walkProd (fun j => (v j).1)).1.1 := by
      intro v
      have hlist : (List.ofFn fun j => (ev v j).1) = (List.ofFn fun j => (v j).1).map eH := by
        rw [List.map_ofFn]; rfl
      dsimp only [walkProd]
      rw [hlist, ← map_list_prod eH]
      rfl
    dsimp only [walkExpectedDist]
    rw [← Equiv.sum_comp ev]
    calc ∑ v : Fin n → μ.supp,
          pathWeight μΓ (ev v) * dist o ((walkProd fun j => (ev v j).1) • o)
        = ∑ v : Fin n → μ.supp,
          pathWeight μ v * dist o ((walkProd fun j => (v j).1).1.1 • o) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [hpw v]
          congr 2
          exact congrArg (· • o) (hwp v)
      _ ≤ ∑ v : Fin n → μ.supp,
          pathWeight μ v * ∑ i : Fin S.k,
            @dist (S.X_i i) (S.instMetric i).toDist (st.w₀ i)
              ((S.act_i i).smul (walkProd fun j => (v j).1).1 (st.w₀ i)) := by
          refine Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (hdist_le_sum (walkProd fun j => (v j).1)) (pathWeight_nonneg μ v)
      _ = ∑ i : Fin S.k, ∑ v : Fin n → μ.supp,
          pathWeight μ v * @dist (S.X_i i) (S.instMetric i).toDist (st.w₀ i)
            ((S.act_i i).smul (walkProd fun j => (v j).1).1 (st.w₀ i)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
  have hsum_tendsto : Filter.Tendsto
      (fun n : ℕ => ∑ i : Fin S.k,
        (letI := S.instMetric i
         letI : MulAction st.H (S.X_i i) :=
           { smul := fun h x => (S.act_i i).smul h.1 x
             one_smul := fun x => (S.act_i i).one_smul x
             mul_smul := fun a b x => (S.act_i i).mul_smul a.1 b.1 x }
         walkExpectedDist μ (st.w₀ i) n / (n : ℝ)))
      Filter.atTop (nhds (∑ i : Fin S.k, ℓ i)) :=
    tendsto_finsetSum Finset.univ fun i _ => hℓ_lim i
  have hℓ_sum_ge : ℓX ≤ ∑ i : Fin S.k, ℓ i := by
    refine le_of_tendsto_of_tendsto hℓX_lim hsum_tendsto (Filter.Eventually.of_forall fun n => ?_)
    dsimp only
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hexp_le n) (Nat.cast_nonneg n)
  have hex_pos : ∃ i : Fin S.k, 0 < ℓ i := by
    by_contra hnone
    push Not at hnone
    have hsum0 : ∑ i : Fin S.k, ℓ i ≤ 0 :=
      Finset.sum_nonpos fun i _ => hnone i
    linarith
  obtain ⟨i, hℓi_pos⟩ := hex_pos
  have hunb_i : st.unb i = true := by
    by_contra hfalse
    have hfi : st.unb i = false := Bool.eq_false_iff.mpr hfalse
    have hWi : st.W i = {st.w₀ i} := by simpa [hfi] using st.unb_spec i
    have hfix : ∀ h : st.H, (S.act_i i).smul h.1 (st.w₀ i) = st.w₀ i := by
      intro h
      have hmem := st.W_inv i h (st.w₀ i) (st.w₀_mem i)
      rwa [hWi, Set.mem_singleton_iff] at hmem
    have hzero : ∀ n : ℕ,
        (letI := S.instMetric i
         letI : MulAction st.H (S.X_i i) :=
           { smul := fun h x => (S.act_i i).smul h.1 x
             one_smul := fun x => (S.act_i i).one_smul x
             mul_smul := fun a b x => (S.act_i i).mul_smul a.1 b.1 x }
         walkExpectedDist μ (st.w₀ i) n / (n : ℝ)) = 0 := by
      intro n
      let _ := S.instMetric i
      let _ : MulAction st.H (S.X_i i) :=
        { smul := fun h x => (S.act_i i).smul h.1 x
          one_smul := fun x => (S.act_i i).one_smul x
          mul_smul := fun a b x => (S.act_i i).mul_smul a.1 b.1 x }
      dsimp only [walkExpectedDist]
      have hs : ∑ v : Fin n → μ.supp,
          pathWeight μ v * dist (st.w₀ i) ((walkProd fun j => (v j).1) • st.w₀ i) = 0 :=
        Finset.sum_eq_zero fun v _ => by
          have hfx : (walkProd fun j => (v j).1) • st.w₀ i = st.w₀ i := hfix _
          rw [hfx, dist_self, mul_zero]
      rw [hs, zero_div]
    have hlim0 : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds (ℓ i)) := by
      have h := hℓ_lim i
      simpa only [hzero] using h
    have hℓ0 : ℓ i = 0 := tendsto_nhds_unique hlim0 tendsto_const_nhds
    linarith
  exact ⟨i, hunb_i, ⟨ℓ i, hℓi_pos, hℓ_lim i⟩⟩

/-- Per-factor bundle used to update a single coordinate `j` of a `FactorSubspaceState`
cleanly without dependent `if`-casts across fields. -/
private structure SingleFactorData {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] (S : ProductSplittingData Γ X) (H : Subgroup S.Γ₀) (i : Fin S.k) where
  r : ℕ
  W : Set (S.X_i i)
  w₀ : S.X_i i
  w₀_mem : w₀ ∈ W
  W_closedConvex : @IsClosedConvex (S.X_i i) (S.instMetric i) W
  W_inv : ∀ (h : H) (x : S.X_i i), x ∈ W → (S.act_i i).smul h.1 x ∈ W
  P_embed : EuclideanSpace ℝ (Fin r) → W → S.X_i i
  P_zero : ∀ x : W, P_embed 0 x = x.1
  P_dist_sq : ∀ (u v : EuclideanSpace ℝ (Fin r)) (x y : W),
    (@dist (S.X_i i) (S.instMetric i).toDist (P_embed u x) (P_embed v y)) ^ 2 =
      dist u v ^ 2 + (@dist (S.X_i i) (S.instMetric i).toDist x.1 y.1) ^ 2
  P_equivar : ∀ (h : H) (u : EuclideanSpace ℝ (Fin r)) (x : W),
    (S.act_i i).smul h.1 (P_embed u x) = P_embed u ⟨(S.act_i i).smul h.1 x.1, W_inv h x.1 x.2⟩
  unb : Bool
  unb_spec : if unb = true then
      ¬ @Bornology.IsBounded (S.X_i i) (S.instMetric i).toPseudoMetricSpace.toBornology W
    else W = {w₀}
  unb_zero_eq_univ : unb = true → r = 0 → W = Set.univ

private def mkFactorSubspaceState {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] (S : ProductSplittingData Γ X)
    (H : Subgroup S.Γ₀) (hfg : Group.FG H) (hnonam : ¬ IsAmenableGroup H)
    (o₀ : EuclideanSpace ℝ (Fin S.m)) (ho₀ : ∀ h : H, S.act_E.smul h.1 o₀ = o₀)
    (D : ∀ i : Fin S.k, SingleFactorData S H i) : FactorSubspaceState S where
  H := H
  hfg := hfg
  hnonam := hnonam
  o₀ := o₀
  ho₀ := ho₀
  r := fun i => (D i).r
  W := fun i => (D i).W
  w₀ := fun i => (D i).w₀
  w₀_mem := fun i => (D i).w₀_mem
  W_closedConvex := fun i => (D i).W_closedConvex
  W_inv := fun i => (D i).W_inv
  P_embed := fun i => (D i).P_embed
  P_zero := fun i => (D i).P_zero
  P_dist_sq := fun i => (D i).P_dist_sq
  P_equivar := fun i => (D i).P_equivar
  unb := fun i => (D i).unb
  unb_spec := fun i => (D i).unb_spec
  unb_zero_eq_univ := fun i => (D i).unb_zero_eq_univ

private def singlePointFactorData {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] (S : ProductSplittingData Γ X)
    (H : Subgroup S.Γ₀) (i : Fin S.k) (c : S.X_i i)
    (hfix : ∀ h : H, (S.act_i i).smul h.1 c = c) : SingleFactorData S H i where
  r := 0
  W := {c}
  w₀ := c
  w₀_mem := Set.mem_singleton c
  W_closedConvex := by
    let _ := S.instMetric i
    refine ⟨isClosed_singleton, fun x hx y hy δ hδ t ht => ?_⟩
    rw [Set.mem_singleton_iff] at hx hy ⊢
    subst hx hy
    have hd := hδ.2.2 t ht 0 ⟨le_rfl, zero_le_one⟩
    rw [dist_self, mul_zero, hδ.1] at hd
    exact dist_eq_zero.mp hd
  W_inv := fun h x hx => by rw [Set.mem_singleton_iff] at hx ⊢; rw [hx, hfix h]
  P_embed := fun _ x => x.1
  P_zero := fun _ => rfl
  P_dist_sq := fun u v x y => by
    have huv : u = v := Subsingleton.elim u v
    subst huv; simp
  P_equivar := fun _ _ _ => rfl
  unb := false
  unb_spec := by simp
  unb_zero_eq_univ := fun h => by simp at h

/-- A finite-index subgroup of a geometric CAT(0) group acts geometrically on the same space. -/
private lemma isGeometricAction_of_finiteIndex {Γ X : Type*} [Group Γ] [MetricSpace X]
    [MulAction Γ X] (hact : IsGeometricAction Γ X) (Γ₀ : Subgroup Γ) [Γ₀.FiniteIndex] :
    IsGeometricAction Γ₀ X := by
  classical
  rcases hact with ⟨hcat, hiso, hprop, ⟨K, hK_comp, hK_cov⟩⟩
  refine ⟨hcat, fun g => hiso g.1, fun L hL => ?_, ?_⟩
  · have hsub : Subtype.val '' {g : Γ₀ | ((fun x : X => g • x) '' L ∩ L).Nonempty} ⊆
        {g : Γ | ((fun x : X => g • x) '' L ∩ L).Nonempty} := by
      rintro _ ⟨g, hg, rfl⟩; exact hg
    exact Set.Finite.of_finite_image ((hprop L hL).subset hsub) Subtype.val_injective.injOn
  · have : Finite (Γ ⧸ Γ₀) := Subgroup.finite_quotient_of_finiteIndex
    let R : Set Γ := Set.range (fun q : Γ ⧸ Γ₀ => q.out⁻¹)
    have hR_fin : R.Finite := Set.finite_range _
    let K₀ : Set X := ⋃ r ∈ R, (fun x : X => r • x) '' K
    refine ⟨K₀, hR_fin.isCompact_biUnion fun r _ => hK_comp.image (hiso r).continuous, fun x => ?_⟩
    obtain ⟨g, k, hkK, hgx⟩ := hK_cov x
    let q : Γ ⧸ Γ₀ := QuotientGroup.mk g⁻¹
    have hrel : q.out⁻¹ * g⁻¹ ∈ Γ₀ := QuotientGroup.eq.mp (Quotient.out_eq' q)
    have hg0_mem : g * q.out ∈ Γ₀ := by
      have hinv := Γ₀.inv_mem hrel
      simpa [mul_inv_rev] using hinv
    refine ⟨⟨g * q.out, hg0_mem⟩, q.out⁻¹ • k,
      Set.mem_biUnion ⟨q, rfl⟩ ⟨k, hkK, rfl⟩, ?_⟩
    change (g * q.out) • (q.out⁻¹ • k) = x
    rw [← mul_smul, mul_inv_cancel_right, hgx]

/-- Diagonal Arzelà–Ascoli extraction for `1`-Lipschitz maps from `EuclideanSpace ℝ (Fin m)` into
a proper metric space `Z` that stay bounded at `0`. -/
private lemma extract_1lip_limit_eucl {Z : Type*} [MetricSpace Z] [ProperSpace Z] {m : ℕ}
    (o : Z) (Φ : ℕ → EuclideanSpace ℝ (Fin m) → Z)
    (h_lip : ∀ (n : ℕ) (v₁ v₂ : EuclideanSpace ℝ (Fin m)), dist (Φ n v₁) (Φ n v₂) ≤ dist v₁ v₂)
    (D : ℝ) (h_bdd : ∀ n : ℕ, dist (Φ n 0) o ≤ D) :
    ∃ (ψ : ℕ → ℕ) (F : EuclideanSpace ℝ (Fin m) → Z),
      StrictMono ψ ∧
      ∀ v : EuclideanSpace ℝ (Fin m), Filter.Tendsto (fun n => Φ (ψ n) v) Filter.atTop (nhds (F v)) := by
  classical
  let qToE : (Fin m → ℚ) → EuclideanSpace ℝ (Fin m) :=
    fun q => (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i => (q i : ℝ))
  let B_pi : Set ((Fin m → ℚ) → Z) := Set.univ.pi fun q => Metric.closedBall o (dist (qToE q) 0 + D)
  have hB_comp : IsCompact B_pi := isCompact_univ_pi fun q => isCompact_closedBall o _
  let x_seq : ℕ → ((Fin m → ℚ) → Z) := fun n q => Φ n (qToE q)
  have hx_mem : ∀ n : ℕ, x_seq n ∈ B_pi := fun n q _ => by
    rw [Metric.mem_closedBall]
    calc dist (Φ n (qToE q)) o
        ≤ dist (Φ n (qToE q)) (Φ n 0) + dist (Φ n 0) o := dist_triangle _ _ _
      _ ≤ dist (qToE q) 0 + D := add_le_add (h_lip n (qToE q) 0) (h_bdd n)
  obtain ⟨F_Q, _, ψ, hψ_mono, hψ_tend⟩ := hB_comp.tendsto_subseq hx_mem
  have hQ_lim : ∀ q : Fin m → ℚ, Filter.Tendsto (fun n => Φ (ψ n) (qToE q)) Filter.atTop (nhds (F_Q q)) :=
    tendsto_pi_nhds.mp hψ_tend
  have h_cauchy : ∀ v : EuclideanSpace ℝ (Fin m), CauchySeq (fun n => Φ (ψ n) v) := by
    intro v
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < ε / (3 * ((m : ℝ) + 1)) := by positivity
    have hex_q : ∀ i : Fin m, ∃ q : ℚ, v i - ε / (3 * ((m : ℝ) + 1)) < (q : ℝ) ∧
        (q : ℝ) < v i + ε / (3 * ((m : ℝ) + 1)) := fun i =>
      exists_rat_btwn (by linarith)
    choose q hq_lo hq_hi using hex_q
    have hvq : dist v (qToE q) < ε / 3 := by
      have hsq : dist v (qToE q) ^ 2 ≤ (m : ℝ) * (ε / (3 * ((m : ℝ) + 1))) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
        have hterm : ∀ i : Fin m, ‖(v - qToE q) i‖ ^ 2 ≤ (ε / (3 * ((m : ℝ) + 1))) ^ 2 := fun i => by
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          have hqi : (qToE q) i = (q i : ℝ) := rfl
          rw [hqi]
          have habs : |v i - (q i : ℝ)| < ε / (3 * ((m : ℝ) + 1)) := by
            rw [abs_lt]; constructor <;> linarith [hq_lo i, hq_hi i]
          nlinarith [abs_nonneg (v i - (q i : ℝ)), sq_abs (v i - (q i : ℝ))]
        calc ∑ i : Fin m, ‖(v - qToE q) i‖ ^ 2
            ≤ ∑ _i : Fin m, (ε / (3 * ((m : ℝ) + 1))) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
          _ = (m : ℝ) * (ε / (3 * ((m : ℝ) + 1))) ^ 2 := by simp
      have hsq_lt : dist v (qToE q) ^ 2 < (ε / 3) ^ 2 := by
        have hm1 : (m : ℝ) < ((m : ℝ) + 1) ^ 2 := by
          have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
        have h1 : (m : ℝ) * (ε / (3 * ((m : ℝ) + 1))) ^ 2 =
            ((m : ℝ) / ((m : ℝ) + 1) ^ 2) * (ε / 3) ^ 2 := by
          have hne : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]
        have h2 : (m : ℝ) / ((m : ℝ) + 1) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hm1
        have h3 : 0 < (ε / 3) ^ 2 := by positivity
        nlinarith
      nlinarith [dist_nonneg (x := v) (y := qToE q)]
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hQ_lim q).cauchySeq (ε / 3) (by linarith)
    refine ⟨N, fun n₁ hn₁ n₂ hn₂ => ?_⟩
    have h1 : dist (Φ (ψ n₁) v) (Φ (ψ n₁) (qToE q)) ≤ dist v (qToE q) := h_lip (ψ n₁) v (qToE q)
    have h2 : dist (Φ (ψ n₁) (qToE q)) (Φ (ψ n₂) (qToE q)) < ε / 3 := hN n₁ hn₁ n₂ hn₂
    have h3 : dist (Φ (ψ n₂) (qToE q)) (Φ (ψ n₂) v) ≤ dist v (qToE q) := by
      rw [dist_comm v (qToE q)]; exact h_lip (ψ n₂) (qToE q) v
    have ht1 := dist_triangle (Φ (ψ n₁) v) (Φ (ψ n₁) (qToE q)) (Φ (ψ n₂) v)
    have ht2 := dist_triangle (Φ (ψ n₁) (qToE q)) (Φ (ψ n₂) (qToE q)) (Φ (ψ n₂) v)
    linarith
  have hex_lim : ∀ v, ∃ y : Z, Filter.Tendsto (fun n => Φ (ψ n) v) Filter.atTop (nhds y) :=
    fun v => cauchySeq_tendsto_of_complete (h_cauchy v)
  exact ⟨ψ, fun v => Classical.choose (hex_lim v), hψ_mono, fun v => Classical.choose_spec (hex_lim v)⟩

/-- Proved Case 2 stabilization and half-flat limit (Theorem 3.1 Case 2): given a boundary ray
`ξ ⊆ st.W j` fixed by `st.H`, embeds `ξ` into `X`, applies `parallel_set_stabilization` on
`S.Γ₀ ↷ X`, and extracts a locally uniform `(r_j + 1)`-flat `F : ℝ^{r_j+1} → X_j` whose rays
are fixed by `H' = γ H γ⁻¹`. -/
private lemma case2_stabilize_and_flat_limit {Γ X : Type*} [Group Γ] [MetricSpace X]
    [ProperSpace X] [Nonempty X] [MulAction Γ X] {hact : IsGeometricAction Γ X}
    {S : ProductSplittingData Γ X} (st : FactorSubspaceState S) (j : Fin S.k)
    (hfix : letI := S.instMetric j
      ∃ ξ : GeodesicRay (st.w₀ j), (∀ t : NNReal, ξ t ∈ st.W j) ∧
        ∀ h : st.H, ∃ C : ℝ, ∀ t : NNReal, dist (ξ t) ((S.act_i j).smul h.1 (ξ t)) ≤ C) :
    ∃ (γ : S.Γ₀) (F : EuclideanSpace ℝ (Fin (st.r j + 1)) → S.X_i j),
      letI := S.instMetric j
      IsFlat (st.r j + 1) F ∧
      ∀ (h' : st.H.map (MulAut.conj γ).toMonoidHom) (u : EuclideanSpace ℝ (Fin (st.r j + 1))),
        ∃ C : ℝ, ∀ s : ℝ, dist (F (s • u)) ((S.act_i j).smul h'.1 (F (s • u))) ≤ C := by
  classical
  let _ : MetricSpace (S.X_i j) := S.instMetric j
  let _ : ProperSpace (S.X_i j) := S.instProper j
  let _ : S.Γ₀.FiniteIndex := S.Γ₀_finIdx
  obtain ⟨ξ, hξW, hξ_fix⟩ := hfix
  let oX : X := S.embed st.o₀ st.w₀
  let R₀_fn : NNReal → X := fun t => S.embed st.o₀ (Function.update st.w₀ j (ξ t))
  have hR₀_zero : R₀_fn 0 = oX := by
    dsimp only [R₀_fn, oX]
    congr 1; ext i
    by_cases hij : i = j
    · subst hij; simp [ξ.map_zero']
    · simp [hij]
  have hR₀_dist : ∀ s t : NNReal, dist (R₀_fn s) (R₀_fn t) = |(s : ℝ) - (t : ℝ)| := by
    intro s t
    have hsq := S.embed_dist_sq st.o₀ st.o₀
      (Function.update st.w₀ j (ξ s)) (Function.update st.w₀ j (ξ t))
    rw [dist_self, zero_pow (by norm_num), zero_add] at hsq
    have hterm : ∀ i : Fin S.k,
        (@dist (S.X_i i) (S.instMetric i).toDist
          (Function.update st.w₀ j (ξ s) i) (Function.update st.w₀ j (ξ t) i)) ^ 2 =
        if i = j then dist (ξ s) (ξ t) ^ 2 else 0 := fun i => by
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ξ.dist_eq, sq_abs] at hsq
    have hsq' : dist (R₀_fn s) (R₀_fn t) ^ 2 = |(s : ℝ) - (t : ℝ)| ^ 2 := by
      rw [sq_abs]; exact hsq
    nlinarith [dist_nonneg (x := R₀_fn s) (y := R₀_fn t), abs_nonneg ((s : ℝ) - (t : ℝ))]
  let R₀ : GeodesicRay oX := ⟨R₀_fn, hR₀_zero, hR₀_dist⟩
  have hR₀_fix : ∀ h : st.H, BoundaryFixes h.1 R₀ := by
    intro h
    obtain ⟨Cj, hCj⟩ := hξ_fix h
    let Csum : ℝ := ∑ i : Fin S.k,
      (@dist (S.X_i i) (S.instMetric i).toDist (st.w₀ i) ((S.act_i i).smul h.1 (st.w₀ i))) ^ 2
    refine ⟨Real.sqrt (max Cj 0 ^ 2 + Csum), fun t => ?_⟩
    have hact_eq : h.1 • R₀ t =
        S.embed st.o₀ (fun i => (S.act_i i).smul h.1 (Function.update st.w₀ j (ξ t) i)) := by
      change h.1.1 • S.embed st.o₀ _ = _
      rw [S.embed_equivar h.1, st.ho₀ h]
    rw [hact_eq]
    have hsq := S.embed_dist_sq st.o₀ st.o₀
      (Function.update st.w₀ j (ξ t))
      (fun i => (S.act_i i).smul h.1 (Function.update st.w₀ j (ξ t) i))
    rw [dist_self, zero_pow (by norm_num), zero_add] at hsq
    have hsum_le : ∑ i : Fin S.k,
        (@dist (S.X_i i) (S.instMetric i).toDist
          (Function.update st.w₀ j (ξ t) i)
          ((S.act_i i).smul h.1 (Function.update st.w₀ j (ξ t) i))) ^ 2 ≤
        max Cj 0 ^ 2 + Csum := by
      have hterm : ∀ i : Fin S.k,
          (@dist (S.X_i i) (S.instMetric i).toDist
            (Function.update st.w₀ j (ξ t) i)
            ((S.act_i i).smul h.1 (Function.update st.w₀ j (ξ t) i))) ^ 2 ≤
          (if i = j then max Cj 0 ^ 2 else 0) +
          (@dist (S.X_i i) (S.instMetric i).toDist (st.w₀ i) ((S.act_i i).smul h.1 (st.w₀ i))) ^ 2 := by
        intro i
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, ↓reduceIte]
          have h1 : dist (ξ t) ((S.act_i i).smul h.1 (ξ t)) ≤ max Cj 0 :=
            le_trans (hCj t) (le_max_left _ _)
          have h2 : dist (ξ t) ((S.act_i i).smul h.1 (ξ t)) ^ 2 ≤ max Cj 0 ^ 2 := by
            nlinarith [dist_nonneg (x := ξ t) (y := (S.act_i i).smul h.1 (ξ t))]
          linarith [sq_nonneg (@dist (S.X_i i) (S.instMetric i).toDist (st.w₀ i) ((S.act_i i).smul h.1 (st.w₀ i)))]
        · simp [hij]
      calc ∑ i : Fin S.k, _
          ≤ ∑ i : Fin S.k, ((if i = j then max Cj 0 ^ 2 else 0) +
              (@dist (S.X_i i) (S.instMetric i).toDist (st.w₀ i) ((S.act_i i).smul h.1 (st.w₀ i))) ^ 2) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = max Cj 0 ^ 2 + Csum := by rw [Finset.sum_add_distrib]; simp [Csum]
    have hnn : 0 ≤ max Cj 0 ^ 2 + Csum := by
      have : 0 ≤ Csum := Finset.sum_nonneg fun _ _ => sq_nonneg _
      positivity
    have hsq_le : dist (R₀ t) (S.embed st.o₀ (fun i => (S.act_i i).smul h.1 (Function.update st.w₀ j (ξ t) i))) ^ 2 ≤
        Real.sqrt (max Cj 0 ^ 2 + Csum) ^ 2 := by
      rw [Real.sq_sqrt hnn]; exact hsq.trans_le hsum_le
    nlinarith [dist_nonneg (x := R₀ t) (y := S.embed st.o₀ (fun i => (S.act_i i).smul h.1 (Function.update st.w₀ j (ξ t) i))),
      Real.sqrt_nonneg (max Cj 0 ^ 2 + Csum)]
  have hact0 : IsGeometricAction S.Γ₀ X := isGeometricAction_of_finiteIndex hact S.Γ₀
  obtain ⟨γ, g, t, σ, ht_nn, ht_top, hconj, _, hσ_unif⟩ :=
    parallel_set_stabilization hact0 st.H st.hfg R₀ hR₀_fix
  -- Extract a bound on `dist ((S.act_i j).smul (g n) (ξ ⟨t n, ht_nn n⟩)) (o_j')` from `hσ_unif`!
  obtain ⟨N₀, hN₀⟩ := hσ_unif 1 1 zero_lt_one
  let oj' : S.X_i j := (S.act_i j).smul (g 0) (ξ ⟨t 0, ht_nn 0⟩)
  let base_dist : ℕ → ℝ := fun n => dist (g n • R₀ ⟨t n, ht_nn n⟩) (g 0 • R₀ ⟨t 0, ht_nn 0⟩)
  let D₀ : ℝ := max (2 + dist (σ 0) (g 0 • R₀ ⟨t 0, ht_nn 0⟩))
    ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩ base_dist)
  have hbase_bdd : ∀ n : ℕ, base_dist n ≤ D₀ := fun n => by
    by_cases hn : n ≤ N₀
    · exact le_trans (Finset.le_sup' base_dist (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) (le_max_right _ _)
    · push Not at hn
      have hconv := hN₀ n (le_of_lt hn) 0 ⟨by norm_num, by norm_num⟩
      have h1 : dist (g n • R₀ ⟨t n, ht_nn n⟩) (σ 0) < 1 := by
        have h := hconv.2 hconv.1
        have heq : (⟨t n + 0, hconv.1⟩ : NNReal) = ⟨t n, ht_nn n⟩ := Subtype.ext (add_zero _)
        rwa [heq] at h
      have htri := dist_triangle (g n • R₀ ⟨t n, ht_nn n⟩) (σ 0) (g 0 • R₀ ⟨t 0, ht_nn 0⟩)
      exact le_trans (by linarith) (le_max_left _ _)
  have hj_bdd : ∀ n : ℕ, dist ((S.act_i j).smul (g n) (ξ ⟨t n, ht_nn n⟩)) oj' ≤ D₀ := fun n => by
    have hsq := S.embed_dist_sq (S.act_E.smul (g n) st.o₀) (S.act_E.smul (g 0) st.o₀)
      (fun i => (S.act_i i).smul (g n) (Function.update st.w₀ j (ξ ⟨t n, ht_nn n⟩) i))
      (fun i => (S.act_i i).smul (g 0) (Function.update st.w₀ j (ξ ⟨t 0, ht_nn 0⟩) i))
    have hge : dist ((S.act_i j).smul (g n) (ξ ⟨t n, ht_nn n⟩)) oj' ^ 2 ≤ base_dist n ^ 2 := by
      have h1 : g n • R₀ ⟨t n, ht_nn n⟩ = S.embed (S.act_E.smul (g n) st.o₀)
          (fun i => (S.act_i i).smul (g n) (Function.update st.w₀ j (ξ ⟨t n, ht_nn n⟩) i)) :=
        S.embed_equivar (g n) _ _
      have h2 : g 0 • R₀ ⟨t 0, ht_nn 0⟩ = S.embed (S.act_E.smul (g 0) st.o₀)
          (fun i => (S.act_i i).smul (g 0) (Function.update st.w₀ j (ξ ⟨t 0, ht_nn 0⟩) i)) :=
        S.embed_equivar (g 0) _ _
      dsimp only [base_dist]
      rw [h1, h2, hsq]
      have hterm := Finset.single_le_sum (f := fun i : Fin S.k =>
          (@dist (S.X_i i) (S.instMetric i).toDist
            ((S.act_i i).smul (g n) (Function.update st.w₀ j (ξ ⟨t n, ht_nn n⟩) i))
            ((S.act_i i).smul (g 0) (Function.update st.w₀ j (ξ ⟨t 0, ht_nn 0⟩) i))) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      simp only [Function.update_self] at hterm
      linarith [sq_nonneg (dist (S.act_E.smul (g n) st.o₀) (S.act_E.smul (g 0) st.o₀))]
    have hD0_nn : 0 ≤ D₀ := le_trans dist_nonneg (hbase_bdd n)
    have hbd := hbase_bdd n
    nlinarith [dist_nonneg (x := (S.act_i j).smul (g n) (ξ ⟨t n, ht_nn n⟩)) (y := oj'),
      dist_nonneg (x := g n • R₀ ⟨t n, ht_nn n⟩) (y := g 0 • R₀ ⟨t 0, ht_nn 0⟩)]
  -- Define half-`(r_j + 1)`-flats `Φ n : ℝ^{r_j+1} → X_j`
  let splitU : EuclideanSpace ℝ (Fin (st.r j + 1)) → EuclideanSpace ℝ (Fin (st.r j)) :=
    fun v => (EuclideanSpace.equiv (Fin (st.r j)) ℝ).symm (fun i => v i.castSucc)
  let splitS : EuclideanSpace ℝ (Fin (st.r j + 1)) → ℝ := fun v => v (Fin.last (st.r j))
  have hdist_split : ∀ v₁ v₂ : EuclideanSpace ℝ (Fin (st.r j + 1)),
      dist v₁ v₂ ^ 2 = dist (splitU v₁) (splitU v₂) ^ 2 + |splitS v₁ - splitS v₂| ^ 2 := by
    intro v₁ v₂
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_castSucc]
    simp [splitU, splitS, PiLp.sub_apply, Real.norm_eq_abs]
  let Φ : ℕ → EuclideanSpace ℝ (Fin (st.r j + 1)) → S.X_i j := fun n v =>
    (S.act_i j).smul (g n)
      (st.P_embed j (splitU v) ⟨ξ (⟨max 0 (t n + splitS v), le_max_left 0 _⟩ : NNReal), hξW _⟩)
  have hΦ_dist_sq : ∀ (n : ℕ) (v₁ v₂ : EuclideanSpace ℝ (Fin (st.r j + 1))),
      dist (Φ n v₁) (Φ n v₂) ^ 2 =
        dist (splitU v₁) (splitU v₂) ^ 2 + |max 0 (t n + splitS v₁) - max 0 (t n + splitS v₂)| ^ 2 := by
    intro n v₁ v₂
    dsimp only [Φ]
    rw [(S.act_i_isom j (g n)).dist_eq, st.P_dist_sq j]
    congr 1
    exact congrArg (· ^ 2) (ξ.dist_eq (⟨max 0 (t n + splitS v₁), le_max_left 0 _⟩ : NNReal)
      (⟨max 0 (t n + splitS v₂), le_max_left 0 _⟩ : NNReal))
  have hΦ_lip : ∀ (n : ℕ) (v₁ v₂ : EuclideanSpace ℝ (Fin (st.r j + 1))),
      dist (Φ n v₁) (Φ n v₂) ≤ dist v₁ v₂ := by
    intro n v₁ v₂
    have habs : |max 0 (t n + splitS v₁) - max 0 (t n + splitS v₂)| ≤ |splitS v₁ - splitS v₂| := by
      have h1 : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
        rw [abs_le]
        rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
        · rw [max_eq_right ha, max_eq_right hb]; exact ⟨neg_abs_le _, le_abs_self _⟩
        · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith)]; constructor <;> linarith
        · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith)]; constructor <;> linarith
        · rw [max_eq_left ha, max_eq_left hb, sub_self]
          exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
      have hsub : (t n + splitS v₁) - (t n + splitS v₂) = splitS v₁ - splitS v₂ := by ring
      simpa only [hsub] using h1 (t n + splitS v₁) (t n + splitS v₂)
    have hsq : dist (Φ n v₁) (Φ n v₂) ^ 2 ≤ dist v₁ v₂ ^ 2 := by
      rw [hΦ_dist_sq, hdist_split]
      nlinarith [abs_nonneg (max 0 (t n + splitS v₁) - max 0 (t n + splitS v₂)),
        abs_nonneg (splitS v₁ - splitS v₂)]
    nlinarith [dist_nonneg (x := Φ n v₁) (y := Φ n v₂), dist_nonneg (x := v₁) (y := v₂)]
  have hΦ_bdd : ∀ n : ℕ, dist (Φ n 0) oj' ≤ D₀ := fun n => by
    have h0U : splitU 0 = 0 := by ext i; rfl
    have h0S : splitS 0 = 0 := rfl
    have hpt : Φ n 0 = (S.act_i j).smul (g n) (ξ ⟨t n, ht_nn n⟩) := by
      dsimp only [Φ]
      rw [h0U, st.P_zero j]
      have harg : (⟨max 0 (t n + splitS 0), le_max_left 0 _⟩ : NNReal) = ⟨t n, ht_nn n⟩ :=
        Subtype.ext (by simp [h0S, max_eq_right (ht_nn n)])
      exact congrArg (fun r => (S.act_i j).smul (g n) (ξ r)) harg
    rw [hpt]
    exact hj_bdd n
  obtain ⟨ψ, F, hψ_mono, hF_lim⟩ := extract_1lip_limit_eucl oj' Φ hΦ_lip D₀ hΦ_bdd
  have hF_flat : IsFlat (st.r j + 1) F := by
    refine Isometry.of_dist_eq fun v₁ v₂ => ?_
    have hd := (hF_lim v₁).dist (hF_lim v₂)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp (ht_top.comp hψ_mono.tendsto_atTop) (max (-splitS v₁) (-splitS v₂)))
    have hev : (fun n => dist (Φ (ψ n) v₁) (Φ (ψ n) v₂)) =ᶠ[Filter.atTop] fun _ => dist v₁ v₂ := by
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      have htn : max (-splitS v₁) (-splitS v₂) ≤ t (ψ n) := hN n hn
      have h1 : 0 ≤ t (ψ n) + splitS v₁ := by linarith [le_max_left (-splitS v₁) (-splitS v₂)]
      have h2 : 0 ≤ t (ψ n) + splitS v₂ := by linarith [le_max_right (-splitS v₁) (-splitS v₂)]
      have hsq : dist (Φ (ψ n) v₁) (Φ (ψ n) v₂) ^ 2 = dist v₁ v₂ ^ 2 := by
        rw [hΦ_dist_sq, hdist_split, max_eq_right h1, max_eq_right h2]
        have hsub : (t (ψ n) + splitS v₁) - (t (ψ n) + splitS v₂) = splitS v₁ - splitS v₂ := by ring
        rw [hsub]
      nlinarith [dist_nonneg (x := Φ (ψ n) v₁) (y := Φ (ψ n) v₂), dist_nonneg (x := v₁) (y := v₂)]
    exact tendsto_nhds_unique (hd.congr' hev) tendsto_const_nhds
  refine ⟨γ, F, hF_flat, fun h' u => ?_⟩
  rcases h'.2 with ⟨h, hhH, hh'eq⟩
  obtain ⟨C, hC⟩ := hξ_fix ⟨h, hhH⟩
  refine ⟨C, fun s => ?_⟩
  have hlim_smul : Filter.Tendsto (fun n => (S.act_i j).smul h'.1 (Φ (ψ n) (s • u)))
      Filter.atTop (nhds ((S.act_i j).smul h'.1 (F (s • u)))) :=
    (S.act_i_isom j h'.1).continuous.continuousAt.tendsto.comp (hF_lim (s • u))
  have hd := (hF_lim (s • u)).dist hlim_smul
  refine isClosed_Iic.mem_of_tendsto hd (Filter.Eventually.of_forall fun n => ?_)
  have hconj_n : h'.1 * g (ψ n) = g (ψ n) * h := by
    have h1 : g (ψ n) * h * (g (ψ n))⁻¹ = γ * h * γ⁻¹ := hconj (ψ n) ⟨h, hhH⟩
    have h2 : γ * h * γ⁻¹ = h'.1 := hh'eq
    rw [← h2, ← h1]; group
  let tnn : NNReal := ⟨max 0 (t (ψ n) + splitS (s • u)), le_max_left 0 _⟩
  have hsmul_eq : (S.act_i j).smul h'.1 (Φ (ψ n) (s • u)) =
      (S.act_i j).smul (g (ψ n))
        (st.P_embed j (splitU (s • u)) ⟨(S.act_i j).smul h (ξ tnn), st.W_inv j ⟨h, hhH⟩ _ (hξW tnn)⟩) := by
    dsimp only [Φ]
    calc (S.act_i j).smul h'.1 ((S.act_i j).smul (g (ψ n))
            (st.P_embed j (splitU (s • u)) ⟨ξ tnn, hξW tnn⟩))
        = (S.act_i j).smul (h'.1 * g (ψ n))
            (st.P_embed j (splitU (s • u)) ⟨ξ tnn, hξW tnn⟩) :=
          ((S.act_i j).mul_smul h'.1 (g (ψ n)) _).symm
      _ = (S.act_i j).smul (g (ψ n) * h)
            (st.P_embed j (splitU (s • u)) ⟨ξ tnn, hξW tnn⟩) := by rw [hconj_n]
      _ = (S.act_i j).smul (g (ψ n)) ((S.act_i j).smul h
            (st.P_embed j (splitU (s • u)) ⟨ξ tnn, hξW tnn⟩)) :=
          (S.act_i j).mul_smul (g (ψ n)) h _
      _ = (S.act_i j).smul (g (ψ n))
            (st.P_embed j (splitU (s • u)) ⟨(S.act_i j).smul h (ξ tnn), st.W_inv j ⟨h, hhH⟩ _ (hξW tnn)⟩) := by
          congr 1; exact st.P_equivar j ⟨h, hhH⟩ (splitU (s • u)) ⟨ξ tnn, hξW tnn⟩
  rw [hsmul_eq]
  dsimp only [Φ]
  rw [(S.act_i_isom j (g (ψ n))).dist_eq]
  have hsq := st.P_dist_sq j (splitU (s • u)) (splitU (s • u))
    ⟨ξ tnn, hξW tnn⟩ ⟨(S.act_i j).smul h (ξ tnn), st.W_inv j ⟨h, hhH⟩ _ (hξW tnn)⟩
  rw [dist_self, zero_pow (by norm_num), zero_add] at hsq
  have hdeq : dist (st.P_embed j (splitU (s • u)) ⟨ξ tnn, hξW tnn⟩)
      (st.P_embed j (splitU (s • u)) ⟨(S.act_i j).smul h (ξ tnn), st.W_inv j ⟨h, hhH⟩ _ (hξW tnn)⟩) =
      dist (ξ tnn) ((S.act_i j).smul h (ξ tnn)) := by
    nlinarith [dist_nonneg (x := st.P_embed j (splitU (s • u)) ⟨ξ tnn, hξW tnn⟩)
      (y := st.P_embed j (splitU (s • u)) ⟨(S.act_i j).smul h (ξ tnn), st.W_inv j ⟨h, hhH⟩ _ (hξW tnn)⟩),
      dist_nonneg (x := ξ tnn) (y := (S.act_i j).smul h (ξ tnn))]
  rw [hdeq]
  exact hC tnn

/-- Proved Case 2 transition (Theorem 3.1 Case 2): given a boundary fixed point on unbounded
`st.W j`, proves stabilization and the `(r_j + 1)`-flat limit via `case2_stabilize_and_flat_limit`,
applies cited `[BH99, Thm. II.2.14]` (`bh99_flat_parallel_split`), `isAmenableGroup_of_extension`
on `β.ker`, and `exists_fixed_point_of_isBounded_isClosedConvex` (when `W'` is bounded) to
construct a strictly lower-complexity `FactorSubspaceState`. -/
lemma case2_parallel_descent {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] {hact : IsGeometricAction Γ X} {S : ProductSplittingData Γ X}
    (hIn : ProductTheoremInputs Γ X hact S) (st : FactorSubspaceState S) (j : Fin S.k)
    (hunb : st.unb j = true)
    (hfix : letI := S.instMetric j
      ∃ ξ : GeodesicRay (st.w₀ j), (∀ t : NNReal, ξ t ∈ st.W j) ∧
        ∀ h : st.H, ∃ C : ℝ, ∀ t : NNReal, dist (ξ t) ((S.act_i j).smul h.1 (ξ t)) ≤ C) :
    ∃ st' : FactorSubspaceState S,
      (ContainsFreeSubgroup2 st'.H → ContainsFreeSubgroup2 st.H) ∧
      splittingComplexity S st' < splittingComplexity S st := by
  classical
  obtain ⟨γ, F, hF_flat, hF_fix⟩ := case2_stabilize_and_flat_limit (hact := hact) st j hfix
  let conjγ : S.Γ₀ ≃* S.Γ₀ := MulAut.conj γ
  let H' : Subgroup S.Γ₀ := st.H.map conjγ.toMonoidHom
  obtain ⟨W', w', P', β, actW', hw', hW'_conv, hP'0, hP'sq, hP'eq⟩ :=
    hIn.bh99_flat_parallel_split j (st.r j + 1) H' F hF_flat hF_fix
  let eH : st.H ≃* H' := Subgroup.equivMapOfInjective st.H conjγ.toMonoidHom conjγ.injective
  have hH'nonam : ¬ IsAmenableGroup H' := fun ham =>
    st.hnonam (isAmenableGroup_of_mulEquiv eH.symm ham)
  have hQ_comm : ∀ x y : H' ⧸ β.ker, x * y = y * x := by
    intro x y
    apply QuotientGroup.kerLift_injective β
    rw [map_mul, map_mul]
    exact mul_comm _ _
  have hQ_am : IsAmenableGroup (H' ⧸ β.ker) := isAmenableGroup_of_comm hQ_comm
  have hker_nonam : ¬ IsAmenableGroup β.ker := fun hkam =>
    hH'nonam (isAmenableGroup_of_extension β.ker hkam hQ_am)
  obtain ⟨H₁_sub, hH₁fg, hH₁nonam⟩ := exists_fg_not_amenable hker_nonam
  let H₁ : Subgroup S.Γ₀ := (H₁_sub.map β.ker.subtype).map H'.subtype
  let eH₁ : H₁_sub ≃* H₁ :=
    (Subgroup.equivMapOfInjective H₁_sub β.ker.subtype Subtype.val_injective).trans
      (Subgroup.equivMapOfInjective (H₁_sub.map β.ker.subtype) H'.subtype Subtype.val_injective)
  have hH₁_le_H' : H₁ ≤ H' := Subgroup.map_subtype_le _
  have hH₁_β0 : ∀ h : H₁, β ⟨h.1, hH₁_le_H' h.2⟩ = 1 := by
    intro h
    rcases h.2 with ⟨x, ⟨k, _, hkx⟩, hxh⟩
    have hx : x = ⟨h.1, hH₁_le_H' h.2⟩ := Subtype.ext hxh
    have hk : k.1 = x := hkx
    rw [← hx, ← hk]
    exact k.2
  have hH₁_conj : ∀ h : H₁, γ⁻¹ * h.1 * γ ∈ st.H := by
    intro h
    rcases hH₁_le_H' h.2 with ⟨a, ha, haeq⟩
    have heq : γ * a * γ⁻¹ = h.1 := haeq
    have : γ⁻¹ * h.1 * γ = a := by rw [← heq]; group
    rwa [this]
  have hH₁_fg : Group.FG H₁ := group_fg_of_mulEquiv eH₁ hH₁fg
  have hH₁_nonam : ¬ IsAmenableGroup H₁ := fun ham =>
    hH₁nonam (isAmenableGroup_of_mulEquiv eH₁.symm ham)
  have hlift : ContainsFreeSubgroup2 H₁ → ContainsFreeSubgroup2 st.H := fun hF =>
    containsFreeSubgroup2_of_injective eH.symm.toMonoidHom eH.symm.injective
      (containsFreeSubgroup2_of_le hH₁_le_H' hF)
  have hH₁_o₀ : ∀ h : H₁, S.act_E.smul h.1 (S.act_E.smul γ st.o₀) = S.act_E.smul γ st.o₀ := by
    intro h
    let a : st.H := ⟨γ⁻¹ * h.1 * γ, hH₁_conj h⟩
    have hmul : h.1 * γ = γ * a.1 := by dsimp only [a]; group
    calc S.act_E.smul h.1 (S.act_E.smul γ st.o₀)
        = S.act_E.smul (h.1 * γ) st.o₀ := (S.act_E.mul_smul h.1 γ st.o₀).symm
      _ = S.act_E.smul (γ * a.1) st.o₀ := by rw [hmul]
      _ = S.act_E.smul γ (S.act_E.smul a.1 st.o₀) := S.act_E.mul_smul γ a.1 st.o₀
      _ = S.act_E.smul γ st.o₀ := by rw [st.ho₀ a]
  have hsmul_inv_cancel : ∀ (i : Fin S.k) (g : S.Γ₀) (x : S.X_i i),
      (S.act_i i).smul g⁻¹ ((S.act_i i).smul g x) = x := fun i g x => by
    have h1 := ((S.act_i i).mul_smul g⁻¹ g x).symm
    rw [inv_mul_cancel] at h1
    exact h1.trans ((S.act_i i).one_smul x)
  have hsmul_cancel_inv : ∀ (i : Fin S.k) (g : S.Γ₀) (x : S.X_i i),
      (S.act_i i).smul g ((S.act_i i).smul g⁻¹ x) = x := fun i g x => by
    have h1 := ((S.act_i i).mul_smul g g⁻¹ x).symm
    rw [mul_inv_cancel] at h1
    exact h1.trans ((S.act_i i).one_smul x)
  have hH₁_W' : ∀ (h : H₁) (x : S.X_i j), x ∈ W' → (S.act_i j).smul h.1 x ∈ W' := by
    intro h x hx
    have h1 := hP'eq ⟨h.1, hH₁_le_H' h.2⟩ 0 ⟨x, hx⟩
    rw [hP'0 ⟨x, hx⟩, hH₁_β0 h, toAdd_one, add_zero, hP'0] at h1
    rw [h1]
    exact (actW'.smul ⟨h.1, hH₁_le_H' h.2⟩ ⟨x, hx⟩).2
  have hH₁_P'eq : ∀ (h : H₁) (u : EuclideanSpace ℝ (Fin (st.r j + 1))) (y : W'),
      (S.act_i j).smul h.1 (P' u y) = P' u ⟨(S.act_i j).smul h.1 y.1, hH₁_W' h y.1 y.2⟩ := by
    intro h u y
    have h1 := hP'eq ⟨h.1, hH₁_le_H' h.2⟩ u y
    have h0 := hP'eq ⟨h.1, hH₁_le_H' h.2⟩ 0 y
    rw [hH₁_β0 h, toAdd_one, add_zero] at h1 h0
    rw [hP'0 y, hP'0] at h0
    have hy_eq : actW'.smul ⟨h.1, hH₁_le_H' h.2⟩ y =
        ⟨(S.act_i j).smul h.1 y.1, hH₁_W' h y.1 y.2⟩ := Subtype.ext h0.symm
    rw [hy_eq] at h1
    exact h1
  -- Build translated `SingleFactorData` for every factor `i`
  let D_tr : ∀ i : Fin S.k, SingleFactorData S H₁ i := fun i =>
    let W_i : Set (S.X_i i) := (fun x => (S.act_i i).smul γ x) '' st.W i
    have hmem : ∀ x, x ∈ W_i ↔ (S.act_i i).smul γ⁻¹ x ∈ st.W i := fun x =>
      ⟨fun ⟨w, hw, hw_eq⟩ => by rw [← hw_eq, hsmul_inv_cancel i γ w]; exact hw,
       fun hx => ⟨(S.act_i i).smul γ⁻¹ x, hx, hsmul_cancel_inv i γ x⟩⟩
    have hinv : ∀ (h : H₁) (x : S.X_i i), x ∈ W_i → (S.act_i i).smul h.1 x ∈ W_i := by
      intro h x hx
      rw [hmem] at hx ⊢
      let a : st.H := ⟨γ⁻¹ * h.1 * γ, hH₁_conj h⟩
      have hmul : γ⁻¹ * h.1 = a.1 * γ⁻¹ := by dsimp only [a]; group
      have heq : (S.act_i i).smul γ⁻¹ ((S.act_i i).smul h.1 x) =
          (S.act_i i).smul a.1 ((S.act_i i).smul γ⁻¹ x) := by
        calc (S.act_i i).smul γ⁻¹ ((S.act_i i).smul h.1 x)
            = (S.act_i i).smul (γ⁻¹ * h.1) x := ((S.act_i i).mul_smul γ⁻¹ h.1 x).symm
          _ = (S.act_i i).smul (a.1 * γ⁻¹) x := by rw [hmul]
          _ = (S.act_i i).smul a.1 ((S.act_i i).smul γ⁻¹ x) := (S.act_i i).mul_smul a.1 γ⁻¹ x
      rw [heq]; exact st.W_inv i a _ hx
    { r := st.r i
      W := W_i
      w₀ := (S.act_i i).smul γ (st.w₀ i)
      w₀_mem := ⟨st.w₀ i, st.w₀_mem i, rfl⟩
      W_closedConvex := by
        let _ := S.instMetric i
        refine ⟨?_, ?_⟩
        · have heq : W_i = (fun x => (S.act_i i).smul γ⁻¹ x) ⁻¹' st.W i := by ext x; exact hmem x
          rw [heq]; exact (st.W_closedConvex i).1.preimage (S.act_i_isom i γ⁻¹).continuous
        · intro x hx y hy δ hδ t ht
          rw [hmem] at hx hy ⊢
          have hδ' : IsGeodesicSegment ((S.act_i i).smul γ⁻¹ x) ((S.act_i i).smul γ⁻¹ y)
              (fun s => (S.act_i i).smul γ⁻¹ (δ s)) := by
            refine ⟨by dsimp only; rw [hδ.1], by dsimp only; rw [hδ.2.1], fun s₁ hs₁ s₂ hs₂ => ?_⟩
            dsimp only
            rw [(S.act_i_isom i γ⁻¹).dist_eq, (S.act_i_isom i γ⁻¹).dist_eq, hδ.2.2 s₁ hs₁ s₂ hs₂]
          exact (st.W_closedConvex i).2 _ hx _ hy _ hδ' t ht
      W_inv := hinv
      P_embed := fun u x =>
        (S.act_i i).smul γ (st.P_embed i u ⟨(S.act_i i).smul γ⁻¹ x.1, (hmem x.1).mp x.2⟩)
      P_zero := fun x => by rw [st.P_zero]; exact hsmul_cancel_inv i γ x.1
      P_dist_sq := fun u v x y => by
        let _ := S.instMetric i
        have h1 := (S.act_i_isom i γ).dist_eq
          (st.P_embed i u ⟨(S.act_i i).smul γ⁻¹ x.1, (hmem x.1).mp x.2⟩)
          (st.P_embed i v ⟨(S.act_i i).smul γ⁻¹ y.1, (hmem y.1).mp y.2⟩)
        have h2 := st.P_dist_sq i u v
          ⟨(S.act_i i).smul γ⁻¹ x.1, (hmem x.1).mp x.2⟩
          ⟨(S.act_i i).smul γ⁻¹ y.1, (hmem y.1).mp y.2⟩
        have h3 := (S.act_i_isom i γ⁻¹).dist_eq x.1 y.1
        rw [h1, h2, h3]
      P_equivar := fun h u x => by
        let a : st.H := ⟨γ⁻¹ * h.1 * γ, hH₁_conj h⟩
        have hmul1 : h.1 * γ = γ * a.1 := by dsimp only [a]; group
        have hmul2 : γ⁻¹ * h.1 = a.1 * γ⁻¹ := by dsimp only [a]; group
        calc (S.act_i i).smul h.1 ((S.act_i i).smul γ (st.P_embed i u ⟨(S.act_i i).smul γ⁻¹ x.1, (hmem x.1).mp x.2⟩))
            = (S.act_i i).smul (h.1 * γ) (st.P_embed i u ⟨(S.act_i i).smul γ⁻¹ x.1, (hmem x.1).mp x.2⟩) :=
              ((S.act_i i).mul_smul h.1 γ _).symm
          _ = (S.act_i i).smul (γ * a.1) (st.P_embed i u ⟨(S.act_i i).smul γ⁻¹ x.1, (hmem x.1).mp x.2⟩) := by rw [hmul1]
          _ = (S.act_i i).smul γ ((S.act_i i).smul a.1 (st.P_embed i u ⟨(S.act_i i).smul γ⁻¹ x.1, (hmem x.1).mp x.2⟩)) :=
              (S.act_i i).mul_smul γ a.1 _
          _ = (S.act_i i).smul γ (st.P_embed i u ⟨(S.act_i i).smul a.1 ((S.act_i i).smul γ⁻¹ x.1), _⟩) := by
              rw [st.P_equivar i a u]
          _ = (S.act_i i).smul γ (st.P_embed i u ⟨(S.act_i i).smul γ⁻¹ ((S.act_i i).smul h.1 x.1), _⟩) := by
              congr 2; ext
              calc (S.act_i i).smul a.1 ((S.act_i i).smul γ⁻¹ x.1)
                  = (S.act_i i).smul (a.1 * γ⁻¹) x.1 := ((S.act_i i).mul_smul a.1 γ⁻¹ x.1).symm
                _ = (S.act_i i).smul (γ⁻¹ * h.1) x.1 := by rw [hmul2]
                _ = (S.act_i i).smul γ⁻¹ ((S.act_i i).smul h.1 x.1) := (S.act_i i).mul_smul γ⁻¹ h.1 x.1
      unb := st.unb i
      unb_spec := by
        cases hst : st.unb i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hWi : st.W i = {st.w₀ i} := by simpa [hst] using st.unb_spec i
          ext x; simp [W_i, hWi]
        · simp only [↓reduceIte]
          intro hbdd
          let _ := S.instMetric i
          have hunb_orig : ¬ Bornology.IsBounded (st.W i) := by simpa [hst] using st.unb_spec i
          apply hunb_orig
          have hsub : st.W i ⊆ (fun x => (S.act_i i).smul γ⁻¹ x) '' W_i := fun w hw =>
            ⟨(S.act_i i).smul γ w, ⟨w, hw, rfl⟩, hsmul_inv_cancel i γ w⟩
          exact ((S.act_i_isom i γ⁻¹).lipschitzWith.isBounded_image hbdd).subset hsub
      unb_zero_eq_univ := fun hi hr0 => by
        have hWi : st.W i = Set.univ := st.unb_zero_eq_univ i hi hr0
        ext x; simp only [hmem, hWi, Set.mem_univ] }
  by_cases hW'_bdd :
      @Bornology.IsBounded (S.X_i j) (S.instMetric j).toPseudoMetricSpace.toBornology W'
  · -- Subcase 2a: `W'` is bounded -> circumcenter `c ∈ W'` fixed by `H₁`!
    have hex_c : ∃ c ∈ W', ∀ h : H₁, (S.act_i j).smul h.1 c = c := by
      let _ := S.instMetric j
      let _ := S.instProper j
      let _ : MulAction H₁ (S.X_i j) :=
        { smul := fun h x => (S.act_i j).smul h.1 x
          one_smul := fun x => (S.act_i j).one_smul x
          mul_smul := fun a b x => (S.act_i j).mul_smul a.1 b.1 x }
      exact exists_fixed_point_of_isBounded_isClosedConvex (S.cat0_i j)
        (fun h => S.act_i_isom j h.1) W' hW'_conv ⟨w', hw'⟩ hW'_bdd hH₁_W'
    obtain ⟨c, _, hc_fix⟩ := hex_c
    let Dj : SingleFactorData S H₁ j := singlePointFactorData S H₁ j c hc_fix
    let st' := mkFactorSubspaceState S H₁ hH₁_fg hH₁_nonam (S.act_E.smul γ st.o₀) hH₁_o₀
      (fun i => if h : i = j then h ▸ Dj else D_tr i)
    refine ⟨st', hlift, splittingComplexity_lt_of_inc hIn st st' j ?_ hunb (Or.inr ?_)⟩
    · intro i hij; simp [st', mkFactorSubspaceState, hij, D_tr]
    · simp [st', mkFactorSubspaceState, Dj, singlePointFactorData]
  · -- Subcase 2b: `W'` is unbounded -> `r' j = st.r j + 1`, `W' j = W'`, `unb' j = true`!
    let Dj : SingleFactorData S H₁ j :=
      { r := st.r j + 1
        W := W'
        w₀ := w'
        w₀_mem := hw'
        W_closedConvex := hW'_conv
        W_inv := hH₁_W'
        P_embed := P'
        P_zero := hP'0
        P_dist_sq := hP'sq
        P_equivar := hH₁_P'eq
        unb := true
        unb_spec := by simpa using hW'_bdd
        unb_zero_eq_univ := fun _ hr0 => by simp at hr0 }
    let st' := mkFactorSubspaceState S H₁ hH₁_fg hH₁_nonam (S.act_E.smul γ st.o₀) hH₁_o₀
      (fun i => if h : i = j then h ▸ Dj else D_tr i)
    refine ⟨st', hlift, splittingComplexity_lt_of_inc hIn st st' j ?_ hunb (Or.inl ?_)⟩
    · intro i hij; simp [st', mkFactorSubspaceState, hij, D_tr]
    · simp [st', mkFactorSubspaceState, Dj]

/-- Proved Case 3 transition (T330–331): zero drift + no boundary fixed point on unbounded
`st.W j` invokes `izeki_zero_drift` (`[Ize23, Thm. A]`) + `tits_linear_eucl` (`[Tit72, Thm. 1]`)
+ `isAmenableGroup_of_extension` to pass to a f.g. nonamenable subgroup fixing a point `x_j ∈ W_j`. -/
lemma case3_izeki_descent {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] {hact : IsGeometricAction Γ X} {S : ProductSplittingData Γ X}
    (hIn : ProductTheoremInputs Γ X hact S) (st : FactorSubspaceState S)
    (μ : FinSuppProb st.H) (hsym : μ.IsSymmetric) (hgen : μ.IsGenerating)
    (j : Fin S.k) (hunb : st.unb j = true)
    (hnpos : ¬ (letI := S.instMetric j
      letI : MulAction st.H (S.X_i j) :=
        { smul := fun h x => (S.act_i j).smul h.1 x
          one_smul := fun x => (S.act_i j).one_smul x
          mul_smul := fun a b x => (S.act_i j).mul_smul a.1 b.1 x }
      HasPositiveDrift st.H (S.X_i j) μ (st.w₀ j)))
    (hnfix : ¬ (letI := S.instMetric j
      ∃ ξ : GeodesicRay (st.w₀ j), (∀ t : NNReal, ξ t ∈ st.W j) ∧
        ∀ h : st.H, ∃ C : ℝ, ∀ t : NNReal, dist (ξ t) ((S.act_i j).smul h.1 (ξ t)) ≤ C))
    (hnoF : ¬ ContainsFreeSubgroup2 st.H) :
    ∃ st' : FactorSubspaceState S,
      (ContainsFreeSubgroup2 st'.H → ContainsFreeSubgroup2 st.H) ∧
      splittingComplexity S st' < splittingComplexity S st := by
  classical
  obtain ⟨rF, fF, actF, _, _, hactF_isom, hactF_eq⟩ :=
    hIn.izeki_zero_drift j st.H μ (st.W j) (st.w₀ j) st.hfg hsym hgen (st.W_closedConvex j)
      (st.w₀_mem j) (st.W_inv j) hnpos hnfix
  have hQ_am : IsAmenableGroup (st.H ⧸ actionKernel st.H actF) :=
    hIn.tits_linear_eucl rF st.H actF hactF_isom hnoF
  have hker_nonam : ¬ IsAmenableGroup (actionKernel st.H actF) := fun hkam =>
    st.hnonam (isAmenableGroup_of_extension (actionKernel st.H actF) hkam hQ_am)
  obtain ⟨H₁_sub, hH₁fg, hH₁nonam⟩ := exists_fg_not_amenable hker_nonam
  let H₁ : Subgroup S.Γ₀ := (H₁_sub.map (actionKernel st.H actF).subtype).map st.H.subtype
  let eH₁ : H₁_sub ≃* H₁ :=
    (Subgroup.equivMapOfInjective H₁_sub (actionKernel st.H actF).subtype Subtype.val_injective).trans
      (Subgroup.equivMapOfInjective (H₁_sub.map (actionKernel st.H actF).subtype)
        st.H.subtype Subtype.val_injective)
  have hH₁_le : H₁ ≤ st.H := Subgroup.map_subtype_le _
  let xj : S.X_i j := fF 0
  have hxj_fix : ∀ h : H₁, (S.act_i j).smul h.1 xj = xj := by
    intro h
    rcases h.2 with ⟨x, ⟨k, _, hkx⟩, hxh⟩
    have hx_eq : x.1 = h.1 := hxh
    have hk_eq : k.1 = x := hkx
    have h1 : (S.act_i j).smul h.1 (fF 0) = fF (actF.smul k.1 0) := by
      rw [hk_eq, ← hx_eq]
      exact hactF_eq x 0
    rw [h1, k.2 0]
  let D_orig : ∀ i : Fin S.k, SingleFactorData S H₁ i := fun i =>
    { r := st.r i
      W := st.W i
      w₀ := st.w₀ i
      w₀_mem := st.w₀_mem i
      W_closedConvex := st.W_closedConvex i
      W_inv := fun h x hx => st.W_inv i ⟨h.1, hH₁_le h.2⟩ x hx
      P_embed := st.P_embed i
      P_zero := st.P_zero i
      P_dist_sq := st.P_dist_sq i
      P_equivar := fun h u x => st.P_equivar i ⟨h.1, hH₁_le h.2⟩ u x
      unb := st.unb i
      unb_spec := st.unb_spec i
      unb_zero_eq_univ := st.unb_zero_eq_univ i }
  let Dj : SingleFactorData S H₁ j := singlePointFactorData S H₁ j xj hxj_fix
  let st' := mkFactorSubspaceState S H₁ (group_fg_of_mulEquiv eH₁ hH₁fg)
    (fun ham => hH₁nonam (isAmenableGroup_of_mulEquiv eH₁.symm ham))
    st.o₀ (fun h => st.ho₀ ⟨h.1, hH₁_le h.2⟩)
    (fun i => if h : i = j then h ▸ Dj else D_orig i)
  refine ⟨st', fun hF => containsFreeSubgroup2_of_le hH₁_le hF,
    splittingComplexity_lt_of_inc hIn st st' j ?_ hunb (Or.inr ?_)⟩
  · intro i hij; simp [st', mkFactorSubspaceState, hij, D_orig]
  · simp [st', mkFactorSubspaceState, Dj, singlePointFactorData]

/-- Coordinate-hyperbolic extraction (Case 4 of Theorem 3.1): if `g` acts semisimply on each
unbounded factor `X_i` and has no common fixed point across the unbounded factors, then `g`
acts hyperbolically on at least one unbounded factor `X_{i₀}`. -/
lemma exists_hyperbolic_coord {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] (S : ProductSplittingData Γ X)
    (st : FactorSubspaceState S) (g : st.H)
    (hss : ∀ i : Fin S.k, st.unb i = true →
      @IsSemisimpleIsometry (S.X_i i) (S.instMetric i) (fun x => (S.act_i i).smul g.1 x))
    (hnofix : ¬ (∀ i : Fin S.k, st.unb i = true →
      ∃ x : S.X_i i, (S.act_i i).smul g.1 x = x)) :
    ∃ i₀ : Fin S.k, st.unb i₀ = true ∧
      @IsHyperbolicIsometry (S.X_i i₀) (S.instMetric i₀) (fun x => (S.act_i i₀).smul g.1 x) := by
  by_contra hnone
  push Not at hnone
  apply hnofix
  intro i hi
  rcases hss i hi with ⟨_, x, hx⟩ | hhyp
  · exact ⟨x, hx⟩
  · exact absurd hhyp (hnone i hi)

/-- Complexity-minimizing induction core of Theorem 1.2 / 3.1: every concrete
`FactorSubspaceState` yields `ContainsFreeSubgroup2 st.H`. -/
theorem product_state_contains_free {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] {hact : IsGeometricAction Γ X} {S : ProductSplittingData Γ X}
    (hIn : ProductTheoremInputs Γ X hact S) :
    ∀ (c : ℕ) (st : FactorSubspaceState S), splittingComplexity S st = c →
      ContainsFreeSubgroup2 st.H := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro st hcomp
    by_contra hnoF
    obtain ⟨μ, hsym, hgen⟩ := exists_symm_gen_prob st.hfg
    -- Case 1: exists unbounded `i` with positive drift and (`flat_rank ≤ 1` or building or `r_i = d_i`)
    by_cases hC1 : ∃ i : Fin S.k, st.unb i = true ∧
        (letI := S.instMetric i
         letI : MulAction st.H (S.X_i i) :=
           { smul := fun h x => (S.act_i i).smul h.1 x
             one_smul := fun x => (S.act_i i).one_smul x
             mul_smul := fun a b x => (S.act_i i).mul_smul a.1 b.1 x }
         HasPositiveDrift st.H (S.X_i i) μ (st.w₀ i)) ∧
        (@HasFlatRankLE (S.X_i i) (S.instMetric i) 1 ∨
         @IsThickSphericalBuilding (@GeodesicRay (S.X_i i) (S.instMetric i) (S.o_i i))
           (@titsAngle (S.X_i i) (S.instMetric i) (S.o_i i)) ∨
         st.r i = S.d_i i)
    · rcases hC1 with ⟨i, hunb, hpos, htype⟩
      exact hnoF (hIn.sta26_case1 st μ i hsym hgen hunb hpos htype)
    -- Case 2: exists unbounded `j` where `st.H` fixes a boundary ray in `st.W j`
    by_cases hC2 : ∃ j : Fin S.k, st.unb j = true ∧
        (letI := S.instMetric j
         ∃ ξ : GeodesicRay (st.w₀ j), (∀ t : NNReal, ξ t ∈ st.W j) ∧
           ∀ h : st.H, ∃ C : ℝ, ∀ t : NNReal, dist (ξ t) ((S.act_i j).smul h.1 (ξ t)) ≤ C)
    · rcases hC2 with ⟨j, hunb, hfix⟩
      obtain ⟨st', hlift, hlt⟩ := case2_parallel_descent hIn st j hunb hfix
      rw [hcomp] at hlt
      exact hnoF (hlift (ih (splittingComplexity S st') hlt st' rfl))
    -- Case 3: exists unbounded `j` with zero drift (and no boundary fixed point since Case 2 failed)
    by_cases hC3 : ∃ j : Fin S.k, st.unb j = true ∧
        ¬ (letI := S.instMetric j
           letI : MulAction st.H (S.X_i j) :=
             { smul := fun h x => (S.act_i j).smul h.1 x
               one_smul := fun x => (S.act_i j).one_smul x
               mul_smul := fun a b x => (S.act_i j).mul_smul a.1 b.1 x }
           HasPositiveDrift st.H (S.X_i j) μ (st.w₀ j))
    · rcases hC3 with ⟨j, hunb, hnpos⟩
      have hnfix : ¬ (letI := S.instMetric j
          ∃ ξ : GeodesicRay (st.w₀ j), (∀ t : NNReal, ξ t ∈ st.W j) ∧
            ∀ h : st.H, ∃ C : ℝ, ∀ t : NNReal, dist (ξ t) ((S.act_i j).smul h.1 (ξ t)) ≤ C) :=
        fun hf => hC2 ⟨j, hunb, hf⟩
      obtain ⟨st', hlift, hlt⟩ := case3_izeki_descent hIn st μ hsym hgen j hunb hnpos hnfix hnoF
      rw [hcomp] at hlt
      exact hnoF (hlift (ih (splittingComplexity S st') hlt st' rfl))
    -- Case 4: every unbounded factor has positive drift, no boundary fixed point, `d_i = 1`, `r_i = 0`, `W_i = univ`
    have hall4 : ∀ i : Fin S.k, st.unb i = true →
        (letI := S.instMetric i
         letI : MulAction st.H (S.X_i i) :=
           { smul := fun h x => (S.act_i i).smul h.1 x
             one_smul := fun x => (S.act_i i).one_smul x
             mul_smul := fun a b x => (S.act_i i).mul_smul a.1 b.1 x }
         HasPositiveDrift st.H (S.X_i i) μ (st.w₀ i)) ∧
        ¬ (letI := S.instMetric i
           ∃ ξ : GeodesicRay (st.w₀ i), (∀ t : NNReal, ξ t ∈ st.W i) ∧
             ∀ h : st.H, ∃ C : ℝ, ∀ t : NNReal, dist (ξ t) ((S.act_i i).smul h.1 (ξ t)) ≤ C) ∧
        @HasFlatRankLE (S.X_i i) (S.instMetric i) 2 ∧ S.d_i i = 1 ∧ st.r i = 0 ∧ st.W i = Set.univ := by
      intro i hunb
      have hpos : letI := S.instMetric i
          letI : MulAction st.H (S.X_i i) :=
            { smul := fun h x => (S.act_i i).smul h.1 x
              one_smul := fun x => (S.act_i i).one_smul x
              mul_smul := fun a b x => (S.act_i i).mul_smul a.1 b.1 x }
          HasPositiveDrift st.H (S.X_i i) μ (st.w₀ i) := by
        by_contra hnpos; exact hC3 ⟨i, hunb, hnpos⟩
      have hnfix : ¬ (letI := S.instMetric i
          ∃ ξ : GeodesicRay (st.w₀ i), (∀ t : NNReal, ξ t ∈ st.W i) ∧
            ∀ h : st.H, ∃ C : ℝ, ∀ t : NNReal, dist (ξ t) ((S.act_i i).smul h.1 (ξ t)) ≤ C) :=
        fun hf => hC2 ⟨i, hunb, hf⟩
      have hne_rd : st.r i ≠ S.d_i i := fun heq => hC1 ⟨i, hunb, hpos, Or.inr (Or.inr heq)⟩
      have hnot_bldg : ¬ @IsThickSphericalBuilding (@GeodesicRay (S.X_i i) (S.instMetric i) (S.o_i i))
          (@titsAngle (S.X_i i) (S.instMetric i) (S.o_i i)) := fun hb =>
        hC1 ⟨i, hunb, hpos, Or.inr (Or.inl hb)⟩
      have hfr2_di : @HasFlatRankLE (S.X_i i) (S.instMetric i) 2 ∧ S.d_i i ≤ 1 := by
        rcases S.factor_type i with h1 | hb
        · exact h1
        · exact absurd hb hnot_bldg
      have hr_le : st.r i ≤ S.d_i i := state_r_le hIn st i hunb
      have hdi_eq : S.d_i i = 1 := by omega
      have hr_eq : st.r i = 0 := by omega
      exact ⟨hpos, hnfix, hfr2_di.1, hdi_eq, hr_eq, st.unb_zero_eq_univ i hunb hr_eq⟩
    obtain ⟨k₀, hk₀_pos, hk₀_bound⟩ := hIn.hBH.1
    have htor : ∀ h : st.H,
        (∀ i : Fin S.k, st.unb i = true → ∃ x : S.X_i i, (S.act_i i).smul h.1 x = x) →
        ∃ m : ℕ, 0 < m ∧ m ≤ k₀ ∧ h ^ m = 1 := by
      intro h hfix_act
      have hex_pt : ∀ i : Fin S.k, ∃ x : S.X_i i, (S.act_i i).smul h.1 x = x := by
        intro i
        cases hui : st.unb i
        · have hWi : st.W i = {st.w₀ i} := by simpa [hui] using st.unb_spec i
          have hmem := st.W_inv i h (st.w₀ i) (st.w₀_mem i)
          rw [hWi, Set.mem_singleton_iff] at hmem
          exact ⟨st.w₀ i, hmem⟩
        · exact hfix_act i hui
      choose x hx using hex_pt
      let p : X := S.embed st.o₀ x
      have hfix_p : h.1.1 • p = p := by
        dsimp only [p]
        rw [S.embed_equivar h.1 st.o₀ x, st.ho₀ h]
        congr 1; funext i; exact hx i
      have hfix_pow : ∀ n : ℕ, (h.1.1 ^ n) • p = p := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn => rw [pow_succ', mul_smul, ihn, hfix_p]
      have hfin := hact.2.2.1 {p} isCompact_singleton
      have hrange_sub : Set.range (fun n : ℕ => h.1.1 ^ n) ⊆
          {g : Γ | ((fun z : X => g • z) '' {p} ∩ {p}).Nonempty} := by
        rintro _ ⟨n, rfl⟩
        exact ⟨p, ⟨p, Set.mem_singleton p, hfix_pow n⟩, Set.mem_singleton p⟩
      have hfin_range : (Set.range (fun n : ℕ => h.1.1 ^ n)).Finite := hfin.subset hrange_sub
      have hnot_inj : ¬ Function.Injective (fun n : ℕ => h.1.1 ^ n) := fun hinj =>
        Set.infinite_univ (by simpa [Set.preimage_range] using hfin_range.preimage hinj.injOn)
      simp only [Function.Injective, not_forall] at hnot_inj
      rcases hnot_inj with ⟨a, b, hab_eq, hab_ne⟩
      have hex_pos : ∃ m : ℕ, 0 < m ∧ h.1.1 ^ m = 1 := by
        rcases lt_or_gt_of_ne hab_ne with hlt | hgt
        · refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
          have h1 : h.1.1 ^ a * h.1.1 ^ (b - a) = h.1.1 ^ a * 1 := by
            rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, hab_eq]
          exact mul_left_cancel h1
        · refine ⟨a - b, Nat.sub_pos_of_lt hgt, ?_⟩
          have h1 : h.1.1 ^ b * h.1.1 ^ (a - b) = h.1.1 ^ b * 1 := by
            rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one, hab_eq]
          exact mul_left_cancel h1
      obtain ⟨m, hm_pos, hm_le, hm_eq⟩ := hk₀_bound h.1.1 hex_pos
      refine ⟨m, hm_pos, hm_le, ?_⟩
      ext
      simpa using hm_eq
    obtain ⟨g, hnofix⟩ := hIn.sta26_lem_2_14_prod st μ k₀ hsym hgen hk₀_pos
      (fun i hi => ⟨(hall4 i hi).2.2.2.2.2, (hall4 i hi).1⟩) htor
    have hss : ∀ i : Fin S.k, st.unb i = true →
        @IsSemisimpleIsometry (S.X_i i) (S.instMetric i) (fun x => (S.act_i i).smul g.1 x) :=
      fun i _ => hIn.bh99_prod_semisimple g.1 i (hIn.hBH.2 g.1.1)
    obtain ⟨i₀, hunb₀, hhyp₀⟩ := exists_hyperbolic_coord S st g hss hnofix
    obtain ⟨hpos₀, hnfix₀, hfr2₀, _, _, hW₀_univ⟩ := hall4 i₀ hunb₀
    have hnfix_full : ¬ (letI := S.instMetric i₀
        letI : MulAction st.H (S.X_i i₀) :=
          { smul := fun h x => (S.act_i i₀).smul h.1 x
            one_smul := fun x => (S.act_i i₀).one_smul x
            mul_smul := fun a b x => (S.act_i i₀).mul_smul a.1 b.1 x }
        FixesBoundaryPoint st.H (st.w₀ i₀)) := by
      rintro ⟨ξ, hξ⟩
      exact hnfix₀ ⟨ξ, fun _ => by rw [hW₀_univ]; trivial, hξ⟩
    exact hnoF (hIn.sta26_lem_3_3_rank2_factor i₀ st.H μ (st.w₀ i₀) st.hfg hsym hgen hfr2₀
      hpos₀ hnfix_full (fun h => hIn.bh99_prod_semisimple h.1 i₀ (hIn.hBH.2 h.1.1)) ⟨g, hhyp₀⟩)

/-- Theorem 1.2 / Theorem 3.1 (products of flat-rank-two and spherical-building factors):
Every subgroup `H ≤ Γ` of a CAT(0) group with a minimal splitting into Euclidean,
flat-rank-≤2, and thick spherical building factors satisfies the strong Tits alternative. -/
theorem theorem_1_2_proof {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (S : ProductSplittingData Γ X)
    (hIn : ProductTheoremInputs Γ X hact S) :
    SatisfiesSTA Γ := by
  classical
  intro H
  by_cases ham : IsAmenableGroup H
  · exact Or.inl (hIn.hAB H ham)
  · right
    by_contra hnoF
    obtain ⟨H', hH'fg, hH'nonam⟩ := exists_fg_not_amenable ham
    have : S.Γ₀.FiniteIndex := S.Γ₀_finIdx
    let H'Γ : Subgroup Γ := H'.map H.subtype
    let H₀ : Subgroup S.Γ₀ := H'Γ.subgroupOf S.Γ₀
    have hH₀_le_H : ∀ x : H₀, x.1.1 ∈ H := by
      intro x
      rcases x.2 with ⟨a, _, haeq⟩
      change (a : Γ) = x.1.1 at haeq
      rw [← haeq]; exact a.2
    have hH₀_noF : ¬ ContainsFreeSubgroup2 H₀ := by
      intro hF
      let incl : H₀ →* H :=
        { toFun := fun x => ⟨x.1.1, hH₀_le_H x⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hinj : Function.Injective incl := fun a b hab =>
        Subtype.ext (Subtype.ext (congrArg (fun z : H => z.1) hab))
      exact hnoF (containsFreeSubgroup2_of_injective incl hinj hF)
    have hH₀_nonam : ¬ IsAmenableGroup H₀ := by
      intro hH₀am
      let K_in_H' : Subgroup H' := (S.Γ₀.subgroupOf H).subgroupOf H'
      have hK_fin : K_in_H'.FiniteIndex := by
        have h1 : (S.Γ₀.subgroupOf H).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
        exact Subgroup.finiteIndex_of_finite_quotient
      let eK : K_in_H' ≃* H₀ :=
        { toFun := fun x => ⟨⟨x.1.1.1, x.2⟩, ⟨x.1, x.1.2, rfl⟩⟩
          invFun := fun y =>
            ⟨⟨⟨y.1.1, hH₀_le_H y⟩, by
              rcases y.2 with ⟨a, ha', haeq⟩
              have : (⟨y.1.1, hH₀_le_H y⟩ : H) = a := by ext; exact haeq.symm
              rwa [this]⟩, y.1.2⟩
          left_inv := fun x => by ext; rfl
          right_inv := fun y => by ext; rfl
          map_mul' := fun _ _ => rfl }
      have hKam : IsAmenableGroup K_in_H' := isAmenableGroup_of_mulEquiv eK.symm hH₀am
      exact hH'nonam (isAmenableGroup_of_finiteIndex K_in_H' hKam)
    let actH₀ : MulAction H₀ (EuclideanSpace ℝ (Fin S.m)) :=
      { smul := fun h v => S.act_E.smul h.1 v
        one_smul := fun v => S.act_E.one_smul v
        mul_smul := fun a b v => S.act_E.mul_smul a.1 b.1 v }
    have hactH₀_isom : ∀ h : H₀, Isometry (fun v : EuclideanSpace ℝ (Fin S.m) => actH₀.smul h v) :=
      fun h => S.act_E_isom h.1
    have hQ_am : IsAmenableGroup (H₀ ⧸ actionKernel H₀ actH₀) :=
      hIn.tits_linear_eucl S.m H₀ actH₀ hactH₀_isom hH₀_noF
    have hKna : ¬ IsAmenableGroup (actionKernel H₀ actH₀) := fun hkam =>
      hH₀_nonam (isAmenableGroup_of_extension (actionKernel H₀ actH₀) hkam hQ_am)
    obtain ⟨H₁_sub, hH₁fg, hH₁nonam⟩ := exists_fg_not_amenable hKna
    let H₁ : Subgroup S.Γ₀ := (H₁_sub.map (actionKernel H₀ actH₀).subtype).map H₀.subtype
    let eH₁ : H₁_sub ≃* H₁ :=
      (Subgroup.equivMapOfInjective H₁_sub (actionKernel H₀ actH₀).subtype Subtype.val_injective).trans
        (Subgroup.equivMapOfInjective (H₁_sub.map (actionKernel H₀ actH₀).subtype)
          H₀.subtype Subtype.val_injective)
    have hH₁_fg' : Group.FG H₁ := group_fg_of_mulEquiv eH₁ hH₁fg
    have hH₁_nonam' : ¬ IsAmenableGroup H₁ := fun ham' =>
      hH₁nonam (isAmenableGroup_of_mulEquiv eH₁.symm ham')
    have hH₁_fix : ∀ h : H₁, S.act_E.smul h.1 0 = 0 := by
      intro h
      rcases h.2 with ⟨x, ⟨k, _, hkx⟩, hxh⟩
      have heq : h.1 = k.1.1 := by
        have h1 : x.1 = h.1 := hxh
        have h2 : k.1 = x := hkx
        rw [← h1, ← h2]
      rw [heq]
      exact k.2 0
    let st₀ : FactorSubspaceState S := initFactorState S H₁ hH₁_fg' hH₁_nonam' 0 hH₁_fix
    have hF_st₀ : ContainsFreeSubgroup2 H₁ :=
      product_state_contains_free hIn (splittingComplexity S st₀) st₀ rfl
    have hF_H₀ : ContainsFreeSubgroup2 H₀ :=
      containsFreeSubgroup2_of_le (Subgroup.map_subtype_le _) hF_st₀
    exact hH₀_noF hF_H₀

end StrongTitsCAT0
