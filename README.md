# The Strong Tits Alternative for Real-Analytic 4-Manifolds of Nonpositive Curvature and Higher-Rank CAT(0) Groups

Machine-checked Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization of Dave Goel, *The strong Tits alternative for real-analytic 4-manifolds of nonpositive curvature and higher-rank CAT(0) groups* (December 22, 2026; [DOI: 10.5281/zenodo.25545946](https://doi.org/10.5281/zenodo.25545946), [mathpreprints.org/TBRBP.SXVCL](https://mathpreprints.org/TBRBP.SXVCL)).

See [`lean/README.md`](lean/README.md) for the full verification summary, module layout, explicit cited hypotheses, and build/verification commands.

## Scope

Five statements are compared against standalone specifications. They cover Theorem 2.4 on boundary components, Theorem 1.2 on product actions, both parts of Theorem 1.3 on centralizers and normalizers, Theorem 1.4 on convex carriers and Corollary 5.4 on invariant products.

The library also proves the geometric reduction for Theorem 1.1 and the tree-action closure in Proposition 4.4. Theorem 1.1 starts from universal-cover and deck-action data. The proofs use explicit external mathematical inputs. They include the rank-two geometry and random-walk results listed in the [scope and sources](lean/README.md), including an alternative argument from the later [metric-current-free companion](https://doi.org/10.5281/zenodo.25564781).

## Quick Verification

From the Lean directory run

```bash
lake build StrongTitsCAT0 RegistryChallenge RegistrySolution
lake env lean PrintAxioms.lean
lake --no-cache comparator --config=comparator.json
```

## License

Licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
