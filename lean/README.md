<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Five statements are compared.** They cover Theorems 1.2, 1.3, 1.4 and 2.4 and Corollary 5.4. Theorem 1.1 remains unformalized in its manifold formulation. Lean proves its geometric reduction and Proposition 4.4. External results and three short geometric steps of this paper's own proof are passed as theorem inputs. Their proofs are not formalized here.

| Check | Scope | Result |
| --- | --- | --- |
| Lean 4 | Full proof library and examples | passed |
| nanoda | Independent kernel check of the compared solution | passed |
| Comparator | Agreement with the five standalone statements | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_strong-tits-4manifolds-higher-rank-cat0/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Lean 4 formalization: The strong Tits alternative for real-analytic 4-manifolds of nonpositive curvature and higher-rank CAT(0) groups

Lean 4 source: https://github.com/david44hello/paper_strong-tits-4manifolds-higher-rank-cat0/tree/main/lean

Dave Goel, [version 1 of the paper](https://doi.org/10.5281/zenodo.25545946), December 22, 2026.

Results of Kesten, Izeki, Kleiner, Bridson–Haefliger and the companion papers, together with three short geometric steps of this paper's own proof (iterated parallel-set splitting `ProductTheoremInputs.bh99_flat_parallel_split`, existence of three-dimensional balls when parallel planes are sufficiently separated `RankTwo.FactorGeometry.strip`, and the Euclidean cube embedding `CarrierExternalInputs.bh99_flat_strip_2`), are passed as theorem inputs. Their proofs are not formalized here.

The product, centralizer and carrier results start with a geometric action on a nonempty proper CAT(0) space. A geometric action is isometric, properly discontinuous and cocompact. The strong Tits alternative says that every subgroup is virtually abelian or contains a free subgroup on two generators. The declarations below are in the `StrongTitsCAT0` namespace. The [reading guide](WHAT_TO_READ.md) traces each argument to the files that prove it.

## Compared statements

| Result | Lean declaration | What it establishes |
| --- | --- | --- |
| Theorem 2.4 | `theorem_2_4` | For a countable group acting isometrically on a proper CAT(0) space, a symmetric generating walk with finite first moment and positive drift whose support at infinity lies in the specified metric graph component gives a fixed point there or a free subgroup. |
| Theorem 1.2 / 3.1 | `theorem_1_2` | The strong alternative for a geometric action with the specified Euclidean, flat-rank-at-most-two and spherical-building factors. Projections to individual factors need not be discrete. |
| Theorem 1.3 / 4.3 | `theorem_1_3_general_splitting` | Under a geometric action on a nonempty proper CAT(0) space of flat rank at most n and the common group, flat-torus and rank-two inputs, the alternative holds for subgroups with infinite centralizer or a finite visual boundary orbit if n ≤ 3. For a free abelian lattice A of rank d ≥ 1 with a supplied minset splitting, it holds for subgroups normalizing A when n ≤ d + 2 or the transverse quotient action has the specified product data and external inputs. |
| Theorem 1.4 | `theorem_1_4` | The alternative for subgroups preserving a nonempty closed convex carrier whose asymptotic cones, allowing moving basepoints, have compact-subset covering dimension at most two. The carrier need not be cocompact. |
| Corollary 5.4 | `corollary_5_4` | In rank at most n with n ≥ 2, the alternative for subgroups preserving the specified embedded product with an (n − 2)-dimensional Euclidean factor and amenable Euclidean image. The zero slice identifies the given nonempty closed convex carrier. |

## Scope and mathematical inputs

Lean checks deductions from the hypotheses in [Defs.lean](StrongTitsCAT0/Defs.lean). There are no custom axiom declarations. Printing the axioms reports only `propext`, `Classical.choice` and `Quot.sound`. **This check does not discharge theorem parameters.** The list below explains these inputs.

### Walks and metric graphs

- A `WalkLaw` can have infinite support. Its admissibility records symmetry, generation, a summable first moment and convergence of normalized expected displacements to a positive limit. The set `WalkLaw.hittingSupport` is defined by eventual positive lower mass in every cone neighborhood, using finite sums over paths to witness lower bounds. For the finite walks used elsewhere, `RankTwo.HittingSupport` sums over the finite path space.
- `WalkBoundaryTheorems` provides a Borel probability measure with this support and the properties in `RawLaws` for every basepoint and admissible walk law in the absence of a free subgroup. The existence, support identification, invariance, generic antipodality, almost-everywhere constancy and almost-everywhere realization results are external, from [STA26](https://doi.org/10.5281/zenodo.25542041), §3.1 and the proof of Lemma 2.2, especially Lemma 3.4(1) and Proposition 3.5. The auxiliary set M is a nonempty compact invariant subset satisfying the indicated laws. The proof uses no dynamical minimality assumption. Lean derives compactness of the support, the simultaneous angle witnesses, the equatorial case, the density statements and the almost-everywhere Tits distance in the component.
- `TitsBoundaryComponent` supplies a connected metric space, its boundary embedding, closure under adjoining rays at angle below π and the short-distance and angle conditions. Lean constructs the component action from invariance of the support. `CompleteCAT1MetricGraph` requires completeness, almost-shortest paths, unique short geodesics, positive separation of the supplied marked vertices and openness of vertex-free geodesic subarcs of length less than π/2. It need not mark degree-one endpoints. Lean derives the no-short-cycle property, the tripod and fixed-point lemmas, the Busemann argument for coherent arcs and the final three-point contradiction.

### Products, centralizers and carriers

- `ProductSplittingData` supplies unbounded proper CAT(0) factors and a closed convex isometric product embedding equivariant under a finite-index normal subgroup. This is the part of the canonical splitting of Caprace–Monod [CM09, Proposition 1.5 and Theorem 1.9] used in the proof. It records integers dᵢ with flat rank at most dᵢ + 1. It does not require proofs of minimality or irreducibility. Lean derives cocompactness of the full isometry group of each factor from the closed equivariant embedding and finite index. It also constructs higher-dimensional flats to prove both bounds used in the dimension descent. The building hypothesis is an atlas in the angular metric with a finite reflection group and no nonzero common fixed vector.
- The general group and geometry inputs are Adams–Ballmann [AB98, Corollary B] and Caprace [Cap09, Corollary 1.4] on amenable subgroups, Tits [Tit72] on linear groups, Bridson–Haefliger [BH99, II.1–2, II.6–7 and II.9] on CAT geometry, bounded torsion, semisimplicity, product actions and flat-torus and parallel-set splittings, Kleiner [Kle99, Theorems A and C] on dimension, including the short-triangle tripod property in dimension at most one [STA26, Lemma 2.4], and Izeki [Ize23, Theorem A] on zero drift. `STA26FlatRankTwo` is the geometric-action theorem [STA26, Theorem 1.1] used on a quotient in Theorem 1.3.
- The Kesten input bounds the probability of each individual endpoint by a geometric sequence. The proof derives orbit growth and positive drift. `WalkDuality` is the two-step displacement estimate in [STA26, proof of Lemma 2.14, p. 8]. The full angle range used in dimensions zero and one comes from the positive-drift argument in [STA26, §3.1 and proof of Lemma 2.2]. The carrier argument also uses the asymptotic subset results of Kleiner–Lang [KL20, Remark 4.3], Hurewicz's product dimension theorem and the covering dimension of the three-cube. The supplementary double-dimension estimate also takes the finite closed sum theorem.
- **Alternative proof route.** The Lean proof uses results from a later companion, [MCF26, version 2](https://doi.org/10.5281/zenodo.25564781). The two geometric results used in place of the metric-current construction are Lemmas 2.2 and 2.3 on pp. 8–10. `RankTwo.BoundaryGeometry` includes the Busemann half-plane extraction and small-angle non-accumulation lemmas [MCF26, Lemmas 2.2–2.3]. `ProductCaseOneInputs` uses [MCF26, Theorem 3.4] on a whole building boundary. These are substantive external results. The later paper's product and carrier theorems are not inputs.
- The only dynamical inputs in `RankTwo.SupportInput` are the walk laws and π-convergence along powers of a translation [STA26, §3.1, Lemma 3.3]. In the case of Tits dimension at most one, with neither a boundary fixed point nor a free subgroup, Lean constructs the supported arcs, shows that M is the whole support with angle π, and proves that the axis endpoints belong to the support, that distinct equatorial directions are antipodal, that periodic half-planes have only finitely many interior branch directions, and that the extracted configurations contradict non-accumulation. The product proof obtains a uniform parallel-plane bound using cocompactness of the full isometry group. The carrier proof establishes the bound for translated limits as well. In the boundary-fixed case the proof passes to a finitely generated nonamenable subgroup in the kernel of the real translation character, where the transverse displacement is the entire displacement.

### Results outside the comparison

- **Theorem 1.1**, `theorem_1_1`, uses the geometric model of the universal cover and deck action in [ManifoldReduction.lean](StrongTitsCAT0/Proofs/ManifoldReduction.lean). The input `ManifoldInputs` includes the Euclidean chart, invariance of domain, rank rigidity [Bal85, BS87], Cartan's dimension bound, de Rham splitting, Tits component and parallel-set geometry, the wall and component description [Sch89, HS98, Xie04, §5.2] including the pointwise neighborhood at each non-pole in `Meridian.chart`, Bieberbach's theorem, the walk facts and the relevant product and group inputs above. The walk laws are required for every qualifying countable subgroup, including those containing F₂, and the product inputs for every de Rham decomposition. Lean derives the required flat-rank upper bounds, finite angle set, countability of the marked poles, uniform separation and openness of vertex-free subarcs, invariant component and bounded transverse factor. The passage from a closed real-analytic nonpositively curved manifold to these geometric inputs is external. This long geometric model is kept in the library.
- **Proposition 4.4**, `proposition_4_4`, is the supporting simplicial-tree closure result given the vertex stabilizer alternatives and the amenable-subgroup theorem. The declaration `theorem_1_3` is the rank-bound specialization of the compared normalizer result.
- **Lemma 5.1 is partly formalized.** The cone-dimension transfer and uniform bound for parallel flats cover limits of translates by the acting group Γ. The boundary argument bounds the dimension of compact angular families on the original carrier. Lean bounds the dimension of a compact metric space covered by two closed asymptotic subsets of W. The general isometry and boundary statements and the full asymptotic-rank equality for the double remain outside the library. The proof of Theorem 1.4 uses the alternative route above.

## Verification

Use Lean and Mathlib v4.35.0. From this directory run

```bash
lake build StrongTitsCAT0 RegistryChallenge RegistrySolution
lake env lean PrintAxioms.lean
lake --no-cache comparator --config=comparator.json
```

The five intentional `sorry` bodies occur only in the standalone specification [RegistryChallenge.lean](RegistryChallenge.lean). [RegistrySolution.lean](RegistrySolution.lean) imports the proved statements. [NonVacuity.lean](StrongTitsCAT0/NonVacuity.lean) checks examples of individual definitions. It does not claim simultaneous witnesses for every external result.
