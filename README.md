# The Strong Tits Alternative for Real-Analytic 4-Manifolds of Nonpositive Curvature and Higher-Rank CAT(0) Groups

Machine-checked Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization of Dave Goel, *The strong Tits alternative for real-analytic 4-manifolds of nonpositive curvature and higher-rank CAT(0) groups* (December 22, 2026; [DOI: 10.5281/zenodo.25545946](https://doi.org/10.5281/zenodo.25545946), [mathpreprints.org/TBRBP.SXVCL](https://mathpreprints.org/TBRBP.SXVCL)).

See [`lean/README.md`](lean/README.md) for the full verification summary, module layout, explicit cited hypotheses, and build/verification commands.

## Summary of Compared Theorems

Two main theorems of version 1 of the paper are proved with zero open steps of this paper's own proof (using zero `sorry`s, no custom Lean axioms, and only cited external theorems passed as explicit parameters) and are compared in `lean/comparator.json` against `lean/RegistryChallenge.lean`:

| Paper Result | Lean Declaration (`StrongTitsCAT0`) | Content |
| --- | --- | --- |
| Theorem 2.4 | `theorem_2_4` | Conditional fixed-point or free-subgroup alternative for countable isometric actions on a proper CAT(0) space equipped with a symmetric finite-support generating random walk of positive drift, a complete CAT(1) metric-graph Tits component `C` with uniformly separated marked vertex set `vertices` and open vertex-free geodesic subarcs (`CompleteCAT1MetricGraph`), and a supplied boundary-data package `MetricGraphBoundaryInput` (`M ⊆ S ⊆ ∂Y` nonempty cone-compact `H`-invariant subsets meeting `C` with the stated angle-density properties; applying it to an actual random walk's hitting measure requires showing externally that its support satisfies these boundary-data conditions). |
| Theorem 1.3 / 4.3 | `theorem_1_3` | For a geometric action on a nonempty proper CAT(0) space of flat rank at most `n`: (1) when `n ≤ 3`, every subgroup with infinite centralizer or finite visual boundary orbit is virtually abelian or contains `F₂`; (2) in arbitrary flat rank `n`, every subgroup of the normalizer of a free abelian subgroup `A ≅ ℤ^d` with `n ≤ d + 2` (`d ≥ n - 2`) is virtually abelian or contains `F₂`. |

Additional results proved in `lean/StrongTitsCAT0.lean` (zero `sorry`s, standard axioms only) and openly kept outside `lean/comparator.json` are **Proposition 4.4** (`proposition_4_4`, proved from `AdamsBallmannCaprace` alone as a supporting tree-action closure proposition), **Theorem 1.2 / 3.1** (`theorem_1_2`), **Theorem 1.3 general splitting branch** (`theorem_1_3_general_splitting`), **Theorem 1.1** (`theorem_1_1`), **Theorem 1.4** (`theorem_1_4`), and **Corollary 5.4** (`corollary_5_4`). Concrete consistency witnesses live in `lean/StrongTitsCAT0/NonVacuity.lean`.

## Quick Verification

From `lean/`:

```bash
lake build StrongTitsCAT0 RegistryChallenge RegistrySolution
lake env lean PrintAxioms.lean
lake --no-cache comparator --config=comparator.json
```

## License

Licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
