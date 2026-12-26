-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Proofs.Amenability
import Mathlib.Analysis.Subadditive
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From Kesten's spectral estimate to positive drift

The only random-walk input here is the bound on individual transition probabilities.
The geometric action bounds the number of possible group elements at small displacement,
including multiplicities from stabilizers. At times `m * n`, the probability of displacement
at most `n` then tends to zero for a suitable fixed `m`.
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

open Filter
open scoped Classical

section Geometry

variable {Γ X : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]

/-- Split off a piece of length at most one from the end of a geodesic. -/
private lemma geodesic_unit_step (hcat : IsCAT0 X) {x y : X} {r : ℝ}
    (hr : 0 ≤ r) (hd : dist x y ≤ r + 1) :
    ∃ z : X, dist x z ≤ r ∧ dist z y ≤ 1 := by
  obtain ⟨γ, h₀, h₁, hdist⟩ := hcat.1 x y
  let t := r / (r + 1)
  have hp : 0 < r + 1 := by positivity
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hr hp.le, (div_le_iff₀ hp).2 (by linarith)⟩
  have he : t * (r + 1) = r := div_mul_cancel₀ _ hp.ne'
  refine ⟨γ t, ?_, ?_⟩
  · have h := hdist t ht 0 ⟨le_rfl, zero_le_one⟩
    rw [h₀, sub_zero, abs_of_nonneg ht.1] at h
    rw [dist_comm, h]
    exact (mul_le_mul_of_nonneg_left hd ht.1).trans_eq he
  · have h := hdist 1 ⟨zero_le_one, le_rfl⟩ t ht
    rw [h₁, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
    rw [dist_comm, h]
    refine (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ht.2)).trans ?_
    rw [sub_mul, one_mul, he]
    linarith

open scoped Pointwise in
/-- Chain along unit pieces in the ambient orbit. Each step changes the group element
by a member of a single finite set. The extra factor accounts for the stabilizer at
radius zero and allows the final group element to be prescribed. -/
private lemma displacement_words [ProperSpace X] (hact : IsGeometricAction Γ X) (o : X) :
    ∃ S : Finset Γ, ∀ (n : ℕ) (g : Γ), dist o (g • o) ≤ n → g ∈ S ^ (n + 1) := by
  obtain ⟨hcat, hiso, hprop, K, hK, hcov⟩ := hact
  obtain ⟨D, hD, hsub⟩ := hK.isBounded.subset_closedBall_lt 0 o
  have hnet (x : X) : ∃ g : Γ, dist x (g • o) ≤ D := by
    obtain ⟨g, k, hk, rfl⟩ := hcov x
    refine ⟨g, ?_⟩
    rw [(hiso g).dist_eq]
    exact Metric.mem_closedBall.mp (hsub hk)
  let B := Metric.closedBall o (2 * D + 1)
  have hfin := hprop B (isCompact_closedBall _ _)
  let S := hfin.toFinset
  have hstep (g : Γ) (hg : dist o (g • o) ≤ 2 * D + 1) : g ∈ S := by
    apply hfin.mem_toFinset.mpr
    have ho : o ∈ B := Metric.mem_closedBall_self (by positivity)
    exact ⟨g • o, ⟨o, ho, rfl⟩, Metric.mem_closedBall.mpr ((dist_comm _ _).trans_le hg)⟩
  have chain (n : ℕ) (x : X) (hx : dist o x ≤ n) (g : Γ) (hg : dist x (g • o) ≤ D) :
      g ∈ S ^ (n + 1) := by
    induction n generalizing x g with
    | zero =>
      rw [zero_add, pow_one]
      apply hstep
      rw [Nat.cast_zero] at hx
      linarith [dist_triangle o x (g • o)]
    | succ n ih =>
      rw [Nat.cast_succ] at hx
      obtain ⟨y, hy, hyx⟩ := geodesic_unit_step hcat (Nat.cast_nonneg n) hx
      obtain ⟨k, hk⟩ := hnet y
      rw [pow_succ]
      refine Finset.mem_mul.mpr ⟨k, ih y hy k hk, k⁻¹ * g, hstep _ ?_, mul_inv_cancel_left _ _⟩
      rw [← (hiso k).dist_eq, ← mul_smul, mul_inv_cancel_left]
      linarith [dist_triangle (k • o) y (g • o), dist_triangle y x (g • o),
        dist_comm (k • o) y]
  exact ⟨S, fun n g hg => chain n (g • o) hg g (by simpa using hD.le)⟩

open scoped Pointwise in
/-- Exponential displacement growth, uniform over subgroups. The count is of elements,
so the estimate applies directly to the point masses of a walk on any subgroup. -/
theorem IsGeometricAction.subgroup_displacement_growth [ProperSpace X]
    (hact : IsGeometricAction Γ X) (o : X) :
    ∃ C : ℕ, ∀ (H : Subgroup Γ) (t : ℝ), ∃ B : Finset H,
      (∀ h : H, h ∈ B ↔ dist o (h • o) ≤ t) ∧ B.card ≤ C ^ (⌈t⌉₊ + 1) := by
  obtain ⟨S, hS⟩ := displacement_words hact o
  refine ⟨S.card, ?_⟩
  intro H t
  let T := (S ^ (⌈t⌉₊ + 1)).preimage (fun h : H => h.1) Subtype.val_injective.injOn
  refine ⟨T.filter (fun h => dist o (h • o) ≤ t), ?_, ?_⟩
  · intro h
    rw [Finset.mem_filter]
    exact ⟨And.right, fun hh =>
      ⟨Finset.mem_preimage.mpr (hS _ h.1 (hh.trans (Nat.le_ceil t))), hh⟩⟩
  · refine (Finset.card_filter_le _ _).trans ?_
    dsimp only [T]
    rw [Finset.card_preimage]
    exact (Finset.card_filter_le _ _).trans Finset.card_pow_le

end Geometry

/-- Sum the endpoint bounds over a finite set containing the small-displacement
elements. Every path outside this set contributes at least its weight times `r`. -/
private lemma walkExpectedDist_ge_of_endpoint_bound {G X : Type*} [Group G] [DecidableEq G]
    [MetricSpace X] [MulAction G X] (μ : FinSuppProb G) (o : X) (n : ℕ)
    {r b : ℝ} (hr : 0 ≤ r) (B : Finset G) (hB : ∀ g : G, dist o (g • o) ≤ r → g ∈ B)
    (hmass : ∀ g : G,
      (∑ v : Fin n → μ.supp with walkProd (fun i => (v i).1) = g, pathWeight μ v) ≤ b) :
    r * (1 - B.card * b) ≤ walkExpectedDist μ o n := by
  let endpoint (v : Fin n → μ.supp) := walkProd (fun i => (v i).1)
  have hsmall : (∑ v with endpoint v ∈ B, pathWeight μ v) ≤ B.card * b := by
    rw [← Finset.sum_fiberwise_eq_sum_filter]
    calc
      _ ≤ ∑ _g ∈ B, b := Finset.sum_le_sum fun g _ => hmass g
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hlarge : 1 - B.card * b ≤ ∑ v with endpoint v ∉ B, pathWeight μ v := by
    have hsum := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v => endpoint v ∈ B) (pathWeight μ)
    rw [sum_pathWeight_eq_one] at hsum
    linarith
  refine (mul_le_mul_of_nonneg_left hlarge hr).trans ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun v _ => ?_
  split
  · next hv =>
      have hd : r < dist o (endpoint v • o) := lt_of_not_ge (fun h => hv (hB _ h))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hd.le (pathWeight_nonneg μ v)
  · exact mul_nonneg (pathWeight_nonneg μ v) dist_nonneg

/-- Choose a time scale on which exponential decay of the mass at one endpoint
dominates exponential growth in the number of endpoints. -/
private lemma exists_block_length {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    ∃ m : ℕ, 0 < m ∧
      Tendsto (fun n : ℕ => 1 - C ^ (n + 1) * ρ ^ (m * n)) atTop (nhds 1) := by
  have hlim : Tendsto (fun m : ℕ => C * ρ ^ m) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ').const_mul C
  obtain ⟨m, hm, hq⟩ := ((eventually_gt_atTop 0).and (hlim.eventually
    (gt_mem_nhds zero_lt_one))).exists
  have hq₀ : 0 ≤ C * ρ ^ m := by positivity
  have hzero := tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq
  refine ⟨m, hm, ?_⟩
  simpa only [mul_pow, ← pow_mul, pow_succ', ← mul_assoc, mul_zero, sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (hzero.const_mul C)

/-- Positive drift on the ambient proper CAT(0) space, in the form required by
`ProductTheoremInputs`. The drift limit exists by subadditivity, so it suffices to
bound it along the multiples of a single positive integer `m`. -/
theorem kesten_pos_drift_of_spectral_estimate {Γ X : Type*} [Group Γ] [MetricSpace X]
    [ProperSpace X] [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (hKes : KestenSpectralEstimate Γ) :
    ∀ (H : Subgroup Γ) (o : X) (μ : FinSuppProb H),
      Group.FG H → ¬ IsAmenableGroup H → μ.IsSymmetric → μ.IsGenerating →
      HasPositiveDrift H X μ o := by
  intro H o μ hfg hnonam hsym hgen
  obtain ⟨ρ, hρ, hρ', hmass⟩ := hKes H μ hfg hnonam hsym hgen
  obtain ⟨C, hgrowth⟩ := hact.subgroup_displacement_growth o
  obtain ⟨m, hm, hblock⟩ := exists_block_length (Nat.cast_nonneg C) hρ.le hρ'
  obtain ⟨ℓ, _, hlim⟩ := exists_walk_drift_limit (fun g : H => hact.2.1 g.1) μ o
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsub : Tendsto (fun n : ℕ => m * n) atTop atTop :=
    tendsto_atTop_mono (fun n => le_mul_of_one_le_left (Nat.zero_le n) hm) tendsto_id
  have hone : 1 ≤ m * ℓ := by
    apply le_of_tendsto_of_tendsto hblock ((hlim.comp hsub).const_mul (m : ℝ))
    filter_upwards [eventually_gt_atTop 0] with n hn
    change 1 - (C : ℝ) ^ (n + 1) * ρ ^ (m * n) ≤
      (m : ℝ) * (walkExpectedDist μ o (m * n) / ((m * n : ℕ) : ℝ))
    rw [Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ hm'.ne',
      le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm _ (n : ℝ)]
    obtain ⟨B, hB, hcard⟩ := hgrowth H n
    rw [Nat.ceil_natCast] at hcard
    have hc : (B.card : ℝ) ≤ (C : ℝ) ^ (n + 1) := by exact_mod_cast hcard
    refine le_trans ?_ (walkExpectedDist_ge_of_endpoint_bound μ o (m * n) (b := ρ ^ (m * n))
      (Nat.cast_nonneg n) B (fun g => (hB g).mpr) (hmass (m * n)))
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hc (pow_nonneg hρ.le _)) _)
      (Nat.cast_nonneg _)
  exact ⟨ℓ, pos_of_mul_pos_right (zero_lt_one.trans_le hone) hm'.le, hlim⟩

end StrongTitsCAT0
