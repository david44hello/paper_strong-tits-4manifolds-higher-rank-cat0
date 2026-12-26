-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTitsCAT0.Proofs.RankTwo
public import StrongTitsCAT0.Proofs.CarrierPeriod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

namespace StrongTitsCAT0.RankTwo

open CarrierPeriod Filter Topology

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y]

/-- If the distances between parallel planes were unbounded, center
increasing Euclidean balls in a common compact set and take a single
ultralimit in the proper space Y. This produces an actual three-flat. -/
theorem parallel_bound (hcat : IsCAT0 Y) (hc : CocompactIsometries Y)
    (rank : HasFlatRankLE Y 2) (geo : FactorGeometry Y) (o : Y) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ParallelBound Y Λ := by
  classical
  by_contra hn
  obtain ⟨K, hK, hmove⟩ := hc
  obtain ⟨B, _, hb⟩ := hK.isBounded.subset_closedBall_lt 0 o
  have balls : ∀ n : ℕ, ∃ f : EuclideanSpace ℝ (Fin 3) → Y, f 0 ∈ K ∧
      ∀ v w, ‖v‖ ≤ (n : ℝ) + 1 → ‖w‖ ≤ (n : ℝ) + 1 → dist (f v) (f w) = dist v w := by
    intro n
    let R := (n : ℝ) + 1
    have hR : 0 < R := by unfold R; positivity
    have h : ¬ ParallelBound Y (2 * R) := fun hh => hn ⟨2 * R, by positivity, hh⟩
    unfold ParallelBound at h
    push Not at h
    obtain ⟨F, G, hF, hG, hpar, hfar⟩ := h
    obtain ⟨e, he⟩ := geo.strip hcat F G hF hG hpar R hR hfar.le
    obtain ⟨φ, y, hy, hφ⟩ := hmove (e 0)
    refine ⟨fun v => φ.symm (e v), by simpa [← hφ] using hy, fun v w hv hw => ?_⟩
    exact (φ.symm.dist_eq _ _).trans (he v w hv hw)
  choose f hf using balls
  let ω : Ultrafilter ℕ := Ultrafilter.of atTop
  have hω : (ω : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have big (v : EuclideanSpace ℝ (Fin 3)) : ∀ᶠ n : ℕ in (ω : Filter ℕ), ‖v‖ ≤ (n : ℝ) + 1 := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖v‖
    refine (eventually_atTop.2 ⟨N, fun n hn => ?_⟩).filter_mono hω
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have limits (v : EuclideanSpace ℝ (Fin 3)) :
      ∃ z : Y, Tendsto (fun n => f n v) (ω : Filter ℕ) (𝓝 z) := by
    have hev : ∀ᶠ n in (ω : Filter ℕ), f n v ∈ Metric.closedBall o (‖v‖ + B) := by
      filter_upwards [big v, big 0] with n hv hz
      have h0 : dist (f n 0) o ≤ B := hb (hf n).1
      rw [Metric.mem_closedBall]
      apply (dist_triangle _ (f n 0) _).trans
      rw [(hf n).2 v 0 hv hz, dist_zero_right]
      exact add_le_add_right h0 _
    obtain ⟨z, _, hz⟩ := (isCompact_closedBall o (‖v‖ + B)).ultrafilter_le_nhds
      (ω.map (fun n => f n v)) (le_principal_iff.mpr (mem_map.mpr hev))
    exact ⟨z, hz⟩
  choose F hF using limits
  have hflat : IsFlat 3 F := by
    rw [IsFlat, isometry_iff_dist_eq]
    intro v w
    have hev : (fun n => dist (f n v) (f n w)) =ᶠ[(ω : Filter ℕ)] fun _ => dist v w := by
      filter_upwards [big v, big w] with n hv hw
      exact (hf n).2 v w hv hw
    exact tendsto_nhds_unique (((hF v).dist (hF w)).congr' hev) tendsto_const_nhds
  exact (by decide : ¬ 3 ≤ 2) (rank 3 F hflat)

/-- Lemma 3.3 for a finitely generated group acting by isometries. Cocompactness
belongs to the full isometry group. Only one translating element of H is needed. -/
theorem lemma_3_3 {H : Type*} [Group H] [MulAction H Y] (o : Y)
    (hcat : IsCAT0 Y) (hc : CocompactIsometries Y) (rank : HasFlatRankLE Y 2)
    (geo : FactorGeometry Y) (dyn : SupportInput H Y)
    (hfg : Group.FG H)
    (iso : ∀ h : H, Isometry (fun x : Y => h • x))
    (μ : FinSuppProb H) (hs : μ.IsSymmetric) (hg : μ.IsGenerating)
    (hp : HasPositiveDrift H Y μ o) (hn : ¬ FixesBoundaryPoint H o)
    (hyp : ∃ g : H, IsHyperbolicIsometry (fun y : Y => g • y)) :
    ContainsFreeSubgroup2 H := by
  have bound := parallel_bound hcat hc rank geo o
  have dim := geo.kleiner hcat hc rank o
  obtain ⟨K, hK, hmove⟩ := hc
  have hreturn : ∃ K : Set Y, IsCompact K ∧ ∀ x : Y, ∃ φ : Y ≃ᵢ Y, φ x ∈ K := by
    refine ⟨K, hK, fun x => ?_⟩
    obtain ⟨φ, y, hy, hφ⟩ := hmove x
    exact ⟨φ.symm, by simpa [← hφ] using hy⟩
  obtain ⟨Λ, hΛ, hsep⟩ := bound
  exact free_of_axis geo.boundary dyn dim ⟨Λ, hΛ, hsep⟩
    (lemma_5_2_period_cocompact hcat (carrierPeriodInputs Y) hreturn hΛ hsep) hfg iso μ hs hg hp hn hyp

end StrongTitsCAT0.RankTwo
