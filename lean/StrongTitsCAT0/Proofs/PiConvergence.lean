-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import StrongTitsCAT0.Proofs.MetricGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace StrongTitsCAT0.RankTwo


variable {Y H : Type*} [MetricSpace Y] [ProperSpace Y] [Group H] [MulAction H Y] {o : Y}

/-- Extract cone convergence using the same locally uniform limit used for lines. -/
theorem cone_subseq (x : ℕ → GeodesicRay o) :
    ∃ (ψ : ℕ → ℕ) (y : GeodesicRay o), StrictMono ψ ∧
      Filter.Tendsto (fun n => x (ψ n)) Filter.atTop (nhds y) := by
  let F := fun n : ℕ => fun t : ℝ => x n t.toNNReal
  have hlip (n : ℕ) (s t : ℝ) : dist (F n s) (F n t) ≤ |s - t| := by
    simpa only [F, (x n).dist_eq, ← NNReal.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using
      Real.lipschitzWith_toNNReal.dist_le_mul s t
  have hb (n : ℕ) : dist (F n 0) o ≤ 0 := by simp [F, (x n).map_zero']
  obtain ⟨ψ, f, hψ, hf, _⟩ := extract_1lip_limit o F hlip 0 hb
  have ht (t : NNReal) : Filter.Tendsto (fun n => x (ψ n) t) Filter.atTop (nhds (f t)) :=
    by simpa [F] using hf t
  have h0 : f 0 = o := by
    have h := hf 0
    simpa [F, GeodesicRay.map_zero'] using
      tendsto_nhds_unique h (show Filter.Tendsto (fun n => F (ψ n) 0) Filter.atTop (nhds o)
        by simp [F, GeodesicRay.map_zero'])
  have he (s t : NNReal) : dist (f s) (f t) = |(s : ℝ) - (t : ℝ)| := by
    have h := (ht s).dist (ht t)
    simp only [GeodesicRay.dist_eq] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  exact ⟨ψ, ⟨fun t => f t, h0, he⟩, hψ, tendsto_geodesicRay_of_pointwise ht⟩

/-- A forward limit of the orbit of each support point remains in the
support and satisfies the π-convergence inequality. -/
theorem forward_limit (pc : PowerPiConvergence H Y) (hY : IsCAT0 Y)
    (hi : ∀ g : H, Isometry (fun y : Y => g • y))
    (B : BoundaryLaws (H := H) o) (g : H) (c : ℝ → Y)
    (hg : Translates (fun y : Y => g • y) c) {p q : GeodesicRay o} (he : Ends c p q) :
    ∀ x ∈ B.S, ∃ y ∈ B.S, titsAngle p y + titsAngle q x ≤ Real.pi := by
  intro x hx
  choose v hv using (fun n : ℕ => B.S_inv (g ^ n) x hx)
  obtain ⟨ψ, y, hψ, ht⟩ := cone_subseq v
  exact ⟨y, B.S_compact.isClosed.mem_of_tendsto ht (Filter.Eventually.of_forall
    fun n => (hv (ψ n)).1), pc hY hi g c hg o p q he ψ hψ x y _
      (fun n => (hv (ψ n)).2) ht⟩

omit [ProperSpace Y] in
theorem reverse_axis (g : H) (c : ℝ → Y) (hg : Translates (fun y : Y => g • y) c)
    {p q : GeodesicRay o} (he : Ends c p q) :
    Translates (fun y : Y => g⁻¹ • y) (fun s => c (-s)) ∧ Ends (fun s => c (-s)) q p := by
  obtain ⟨hline, τ, hτ, hmove⟩ := hg
  change ∀ t : ℝ, g • c t = c (t + τ) at hmove
  refine ⟨⟨fun s t => ?_, τ, hτ, fun t => ?_⟩, he.2, ?_⟩
  · rw [hline, neg_sub_neg, abs_sub_comm]
  · change g⁻¹ • c (-t) = c (-(t + τ))
    rw [inv_smul_eq_iff, hmove, show -(t + τ) + τ = -t by ring]
  · simpa only [neg_neg] using he.1

end StrongTitsCAT0.RankTwo
