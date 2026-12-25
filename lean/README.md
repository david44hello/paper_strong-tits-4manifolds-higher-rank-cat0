<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Two main theorems (Theorem 2.4 and Theorem 1.3 / 4.3, with Part (2) for `d ≥ n - 2`) are compared and proved using zero open steps of this paper's own proof (given only cited external theorems passed as explicit theorem parameters; no custom Lean axioms). Proposition 4.4 is also proved completely in the library from `AdamsBallmannCaprace` alone and kept outside the comparison as a supporting tree-action closure proposition. Theorems 1.1, 1.2 / 3.1, 1.3 (general product-splitting branch), 1.4, and Corollary 5.4 remain proved in the library given cited external theorems and four open substeps of this paper's own proof, and are openly left outside the comparison, with scope details listed below.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's own kernel checked every proof | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_strong-tits-4manifolds-higher-rank-cat0/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Lean 4 formalization: The strong Tits alternative for real-analytic 4-manifolds of nonpositive curvature and higher-rank CAT(0) groups

Lean 4 source: https://github.com/david44hello/paper_strong-tits-4manifolds-higher-rank-cat0/tree/main/lean

This folder formalizes results of version 1 of Dave Goel, *The strong Tits alternative for real-analytic 4-manifolds of nonpositive curvature and higher-rank CAT(0) groups* (December 22, 2026; [DOI: 10.5281/zenodo.25545946](https://doi.org/10.5281/zenodo.25545946)). **Two main theorems** that depend on no open step of this paper's own proof are stated in `RegistryChallenge.lean` and compared by `lake comparator`:

- **Theorem 2.4 (`StrongTitsCAT0.theorem_2_4`, compared).** Proved conditional on the supplied boundary-data package `MetricGraphBoundaryInput` (motivated by `[STA26, Sec. 3.1, Lem. 3.4, Prop. 3.5, Lem. 2.2]`) and the metric-graph structure `CompleteCAT1MetricGraph C` (whose `no_short_cycle` field encodes the CAT(1) no-short-cycle property `[BH99, Prop. II.1.4]` / `[STA26, Lem. 2.4]`). Let `H` be a countable group acting by isometries on a proper CAT(0) space `Y` with basepoint `o`, equipped with a finitely supported symmetric generating probability measure `μ : FinSuppProb H` having positive linear drift on `Y` (the printed Theorem 2.4 allows any finite-first-moment generating probability measure; finitely supported uniform measures are the case applied in Section 2.3), a connected Tits component `C` satisfying `CompleteCAT1MetricGraph C` (a complete length space with unique `< π` geodesics, no short simple cycles of perimeter `< 2π`, a supplied marked vertex set `vertices : Set C` whose distinct points are separated by at least `alphaMin > 0`, and the open-arc condition `open_edge` that every vertex-free geodesic subarc `p((0, len))` of length `0 < len < π/2` is open in `C`; note that `vertices_sep` constrains only the supplied marked set `vertices`, and `open_edge` does not force degree-one endpoints to lie in `vertices`), and a supplied boundary-data package `MetricGraphBoundaryInput o μ` providing nonempty cone-compact `H`-invariant subsets `M ⊆ S ⊆ ∂Y` with `S` meeting `C`, generic antipodality on `S × S`, constancy angle `θ_M ∈ [π/2, π]` on `M` (no dynamical minimality of `M` is assumed in the record), and cone-dense realized angles on `S × S`. Then either `H` fixes a point in `C` or `H` contains `F₂`. Note that `MetricGraphBoundaryInput` leaves its `_μ` parameter unused and contains no field identifying `S` as the support of a hitting measure of `μ`; applying `theorem_2_4` to an actual random walk's hitting measure `ν` therefore requires showing externally (as in `[STA26]`) that `supp ν` and a chosen nonempty compact `H`-invariant subset `M ⊆ supp ν` satisfy the fields of `MetricGraphBoundaryInput`. Single-component containment `S ⊆ C`, `diam_T(S) = π` (Lemma 2.1), the metric tripod distance identity and circumcenter fixed point of Lemma 2.2 (using `< π` isometry derived from `hiso` and `embed_equivar`), all five steps of Proposition 2.3 (including closedness and empty interior of compact-ball line loci `A_k` and unified Busemann sublevel midpoint extraction in arbitrary flat rank in `Busemann.lean`), the length-space boundary-entry distance formula, and the 3-point tent-function contradiction of Theorem 2.4 are all proved directly in Lean.
- **Theorem 1.3 / Theorem 4.3 (`StrongTitsCAT0.theorem_1_3`, compared).** Proved given only cited external hypotheses (`AdamsBallmannCaprace`, `BridsonHaefligerGeometricBounds`, `FlatTorusTheoremExists`, `FlatTorusSplitting`, and `STA26FlatRankTwo`). Let `Γ` act geometrically on a nonempty proper CAT(0) space `X` of flat rank at most `n`: (1) if `n ≤ 3`, then every subgroup `H ≤ Γ` with infinite centralizer or a finite visual boundary orbit is virtually abelian or contains `F₂`; (2) in arbitrary flat rank `n`, for every free abelian subgroup `A ≅ ℤ^d ≤ Γ` (`d ≥ 1`) with Flat Torus splitting `Min(A) = ℝ^d × Y` and `n ≤ d + 2` (i.e. `d ≥ n - 2`), every subgroup of the normalizer `N_Γ(A)` is virtually abelian or contains `F₂`. Parallel-set stabilization (`[STA26, Lem. 3.9]` parts (1)–(3)), Lemma 4.1 (CAT(0) convexity doubling and quantitative near-geodesic infinite-order bound), and all three parts of Proposition 4.2 are proved directly in Lean.

**Main theorems and supporting results proved in the library and openly not compared in this entry.** All of the following compile in `StrongTitsCAT0.lean` with zero `sorry`s and only Lean's three standard axioms, and are openly kept outside `RegistryChallenge.lean` and `comparator.json`:

- **Proposition 4.4 (`StrongTitsCAT0.proposition_4_4`, library only, not compared).** Proved in full in `StrongTitsCAT0/Proofs/TreeClosure.lean` from `AdamsBallmannCaprace` alone (zero own steps assumed); omitted from the comparison as a supporting Bass–Serre closure proposition.
- **Theorem 1.2 / Theorem 3.1 (`StrongTitsCAT0.theorem_1_2`, library only, not compared).** Proves Fekete subadditivity, positive-drift factor extraction, Case 2 stabilization and locally uniform `(r_j + 1)`-flat limit (`case2_stabilize_and_flat_limit`), Case 3 Izeki descent, and Case 4 coordinate hyperbolic extraction; kept outside the comparison because Lemma 3.3 (`ProductTheoremInputs.sta26_lem_3_3_rank2_factor`, non-discrete applicability of `[STA26, Sec. 2]`) remains a typed hypothesis.
- **Theorem 1.3, general splitting branch (`StrongTitsCAT0.theorem_1_3_general_splitting`, library only, not compared).** Extends Part (2) to transverse factors `Y` satisfying `ProductSplittingData` and `ProductTheoremInputs` (kept outside the comparison because `ProductTheoremInputs` includes Lemma 3.3).
- **Theorem 1.1 (`StrongTitsCAT0.theorem_1_1`, library only, not compared).** Proved in `StrongTitsCAT0/Proofs/FourManifolds.lean` from `RealAnalytic4ManifoldData`, which bundles the closed real-analytic 4-manifold rank dichotomy and Section 2.3 manifold deductions (`[Bal85, BS87, HS98, Sch89, Xie04]`) and invokes Theorem 1.2.
- **Theorem 1.4 (`StrongTitsCAT0.theorem_1_4`) and Corollary 5.4 (`StrongTitsCAT0.corollary_5_4`, library only, not compared).** Proved in `StrongTitsCAT0/Proofs/Carriers.lean`, which proves Lemma 5.1 parts (1), (4) and covering-dimension versions of (2)–(3), Lemma 5.2's 2-separated closed-ball packing bound, and Lemma 5.3's relative parallel-set splitting `P_{W_∞}(σ) = ℝ × W₂ ⊆ W_∞` (from ambient `[BH99, Thm. II.2.14]` and convexity of `infDist`) and transverse dimension drop `HasAsymptoticConeCompactDimLE W₂ 1`; kept outside the comparison because `CarrierExternalInputs` includes `sta26_sec2_carrier_engine` (Lemma 5.2 ideal-semicircle branch points and Theorem 1.4 non-cocompact `[STA26, Thm. 2.1]` / `[KL20]` current machinery) and `sta26_transverse_dim0_free` (Lemma 5.3 SLLN drift preservation and `dim ∂_T W₂ ≤ 0` engine).

## What Is Assumed

There are no custom Lean `axiom` declarations anywhere in this repository; every external mathematical input is passed as an explicit theorem parameter in `StrongTitsCAT0/Defs.lean`. The two compared theorems (`theorem_2_4` and `theorem_1_3`) depend **only** on cited external results (items 1–5 below; **zero** open steps of this paper's own proof):

1. `MetricGraphBoundaryInput` (boundary-data package motivated by cited companion paper `[STA26]`, [DOI: 10.5281/zenodo.25542041](https://doi.org/10.5281/zenodo.25542041), Section 3.1, Lemma 3.4, Proposition 3.5, Lemma 2.2; hypothesis of `theorem_2_4`): supplies nonempty cone-compact `H`-invariant subsets `M ⊆ S ⊆ ∂Y` (without assuming dynamical minimality of `M` among nonempty compact invariant subsets), a connected Tits component `C ↪ ∂Y` meeting `S`, generic antipodality (R1), constancy angle `θ_M ∈ [π/2, π]` on `M`, and cone-dense realized angles on `S × S`. Because the `_μ` parameter of `MetricGraphBoundaryInput` is unused and no field identifies `S` as the support of a hitting measure of `μ`, applying `theorem_2_4` to a random walk's hitting measure requires verifying externally that its support satisfies these boundary-data conditions.
   Together with `CompleteCAT1MetricGraph C`, which supplies a complete length space with unique `< π` geodesics, no short simple cycles of perimeter `< 2π`, a marked vertex set `vertices : Set C` separated by at least `alphaMin > 0` (`vertices_sep`), and the open-arc hypothesis `open_edge` (every geodesic subarc `p((0, len))` with `0 < len < π/2` disjoint from `vertices` is open in `C`; degree-one endpoints are not required to lie in `vertices`).
2. `AdamsBallmannCaprace` (cited literature: Adams–Ballmann 1998, Corollary B; Caprace 2009, Corollary 1.4 / arXiv Corollary 1.3; hypothesis of `theorem_1_3` and library theorems): every amenable subgroup of a group acting geometrically on a nonempty proper CAT(0) space is virtually abelian.
3. `BridsonHaefligerGeometricBounds` (cited literature: Bridson–Haefliger 1999, Corollary II.2.8 and Proposition II.6.10(2); hypothesis of `theorem_1_3` and library theorems): uniform bound on orders of finite-order elements and semisimplicity of every element of a geometric CAT(0) group action.
4. `FlatTorusTheoremExists` and `FlatTorusSplitting` (cited literature: Bridson–Haefliger 1999, Theorem II.7.1; hypothesis of `theorem_1_3`): Flat Torus Theorem splitting `Min(A) = ℝ^d × Y` for free abelian subgroups `A ≅ ℤ^d ≤ Γ` (and for cyclic hyperbolic subgroups `⟨c⟩ ≅ ℤ`).
5. `STA26FlatRankTwo` (cited companion paper `[STA26]`, [DOI: 10.5281/zenodo.25542041](https://doi.org/10.5281/zenodo.25542041), Theorem 1.1; hypothesis of `theorem_1_3`): every group acting geometrically on a nonempty proper CAT(0) space of flat rank at most two satisfies the strong Tits alternative.

The library-only theorems additionally use cited external inputs (`[CM09]`, `[Tit72]`, `[Kes59]`, `[Kle99]`, `[Ize23]`, `[KL20]`, `[BH99, Thm. II.2.13–14, Prop. II.6.9]`, `[STA26, Thm. 3.1(1), Lem. 2.14]`, Hurewicz/Brouwer dimension, Bieberbach) plus the four open own-paper substeps listed above (`ProductTheoremInputs.sta26_lem_3_3_rank2_factor`, `RealAnalytic4ManifoldData`, `CarrierExternalInputs.sta26_sec2_carrier_engine`, and `CarrierExternalInputs.sta26_transverse_dim0_free`).

## Directory Layout and Non-Vacuity

- `RegistryChallenge.lean` (478 lines) — standalone Mathlib-only specification of `theorem_2_4` and `theorem_1_3` (with deliberate `sorry` bodies for `comparator`).
- `RegistrySolution.lean` — re-exports `StrongTitsCAT0` for `comparator`.
- `comparator.json` — `comparator` configuration comparing `StrongTitsCAT0.theorem_2_4` and `StrongTitsCAT0.theorem_1_3` with NanoDa enabled and permitted axioms `[propext, Classical.choice, Quot.sound]`.
- `StrongTitsCAT0/NonVacuity.lean` — concrete consistency witnesses (`ℝ`, `ℤ ↷ ℝ`, `ℤ` on the bi-infinite line graph, `[0, π/4]`, `(Fin 3, d_π)`, `{0} ⊂ ℝ`).
- `CLAIM_MAP.tsv` — item-by-item mapping from version 1 of the paper to Lean declarations.
- `PrintAxioms.lean` — axiom probe checking all exported theorems.

## Build and Verification Commands

```bash
# Build the entire library (including NonVacuity), challenge, and solution
lake build StrongTitsCAT0 RegistryChallenge RegistrySolution

# Verify standard axioms only across all exported theorems
lake env lean PrintAxioms.lean

# Run comparator (with NanoDa kernel verification)
lake --no-cache comparator --config=comparator.json
```
