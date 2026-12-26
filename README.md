# The Strong Tits Alternative Holds for Real-Analytic 4-Manifolds of Nonpositive Curvature and Higher-Rank CAT(0) Groups

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/TBRBP.SXVCL  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25646320  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25545945

## Abstract

We prove the strong Tits alternative — every subgroup is virtually abelian or contains a nonabelian free subgroup — in several new higher-rank nonpositively curved settings, including spaces of flat rank at least three that admit rank-one isometries. First, we prove the strong Tits alternative unconditionally for all closed real-analytic 4-manifolds of nonpositive sectional curvature, removing both the no-cycle and equal-singular-angle restrictions of Xie (2004). This follows from a general theorem in arbitrary flat rank: if the random-walk hitting support of a finitely generated nonamenable subgroup of a CAT(0) group lies in a one-dimensional discrete-branching Tits component, then the subgroup fixes a point at infinity or contains a nonabelian free subgroup. Second, we prove the strong Tits alternative for every CAT(0) group whose minimal invariant splitting consists of a Euclidean factor together with irreducible factors that each either have flat rank at most two or have a thick spherical building as Tits boundary, with no discreteness assumption on factor projections and no geodesic completeness. Third, for any geometric CAT(0) action of flat rank at most three, we show that every subgroup with an infinite centralizer or a finite orbit in the visual boundary satisfies the strong Tits alternative; in arbitrary flat rank n we establish the same for normalizers of free abelian subgroups of rank at least n-2, for subgroups preserving a closed convex subspace whose asymptotic cones have compact topological dimension at most two (without cocompactness), and for CAT(0) groups acting simplicially on trees with vertex stabilizers satisfying the alternative. All main theorems rely solely on published literature and the independently proved results of our companion paper.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_strong-tits-4manifolds-higher-rank-cat0/tree/main/lean (5 compared statements checked with lake comparator and nanoda 0.4.32). Using Lean's three standard axioms (with no custom axioms and no native_decide), Lean proves 5 compared results—Theorem 2.4 (StrongTitsCAT0.theorem_2_4), Theorem 1.2 / 3.1 (StrongTitsCAT0.theorem_1_2), Theorem 1.3 / 4.3 (StrongTitsCAT0.theorem_1_3_general_splitting), Theorem 1.4 (StrongTitsCAT0.theorem_1_4), and Corollary 5.4 (StrongTitsCAT0.corollary_5_4)—together with 3 library-only exports outside the comparator challenge: a geometric universal-cover reduction of Theorem 1.1 (StrongTitsCAT0.theorem_1_1 from ManifoldReduction.ManifoldInputs), the simplicial-tree closure Proposition 4.4 (StrongTitsCAT0.proposition_4_4), and the rank-bound specialization StrongTitsCAT0.theorem_1_3. Theorem 1.1 remains unformalized in its manifold formulation. All 8 exports are proved conditionally from cited external literature (Adams–Ballmann, Caprace, Caprace–Monod, Tits, Bridson–Haefliger, Kleiner, Kleiner–Lang, Izeki, Kesten, Hurewicz–Wallman) and published companion results ([STA26] v1, doi:10.5281/zenodo.25542041; and [MCF26] v2, doi:10.5281/zenodo.25564781, Lemmas 2.2–2.3 and Theorem 3.4, used as an alternative proof route to the metric-current construction in Theorem 1.4 and the building-boundary case in Theorem 1.2) passed as theorem inputs whose proofs are not formalized here, together with three short geometric steps of this paper's own proof packaged inside those theorem parameters rather than proved in Lean: iterated higher-dimensional parallel-set splitting (ProductTheoremInputs.bh99_flat_parallel_split, used in Theorems 1.2, 1.3, and the reducible branch of geometric Theorem 1.1), existence of three-dimensional balls when parallel planes are sufficiently separated (RankTwo.FactorGeometry.strip, used in Theorems 1.2, 1.3, and the reducible branch of geometric Theorem 1.1), and the Euclidean cube embedding from Section 5.1 Lemma 5.1(4) (CarrierExternalInputs.bh99_flat_strip_2, used in Theorem 1.4 and Corollary 5.4). Supporting Lemma 5.1 is partly formalized (cone-dimension transfer and parallel-flat bound for Gamma-translates, compact angular-family bound on the carrier; Lean also bounds the dimension of a compact metric space covered by two closed asymptotic subsets of W). Not formalized: proofs of the external literature and companion inputs, the three short geometric steps above, and the differential-geometric passage from a closed real-analytic 4-manifold into ManifoldInputs for Theorem 1.1. The asymptotic-rank equality in Lemma 5.1(3) and the metric-current argument in the proof of Theorem 1.4 are not formalized.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_strong-tits-4manifolds-higher-rank-cat0/

## Contents

- `paper/strong_tits_4manifolds_higher_rank_cat0_v2.pdf`: the paper (v2, 19 pages).
- `paper/strong_tits_4manifolds_higher_rank_cat0_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong-tits-4manifolds-higher-rank-cat0/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong-tits-4manifolds-higher-rank-cat0/blob/main/timestamps/v1/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-22 22:38:49 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981239** (`2026-12-22 22:53:33 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong-tits-4manifolds-higher-rank-cat0/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong-tits-4manifolds-higher-rank-cat0/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 05:25:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981649** (`2026-12-26 05:33:16 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
