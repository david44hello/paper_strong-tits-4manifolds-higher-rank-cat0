# The strong Tits alternative for real-analytic 4-manifolds of nonpositive curvature and higher-rank CAT(0) groups

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Preprint (MathPreprints):** [https://mathpreprints.org/TBRBP.SXVCL](https://mathpreprints.org/TBRBP.SXVCL)
**Zenodo (v1):** [https://doi.org/10.5281/zenodo.25545946](https://doi.org/10.5281/zenodo.25545946) (all versions: [https://doi.org/10.5281/zenodo.25545945](https://doi.org/10.5281/zenodo.25545945))
**GitHub (v1):** [https://github.com/david44hello/paper_strong-tits-4manifolds-higher-rank-cat0/tree/v1](https://github.com/david44hello/paper_strong-tits-4manifolds-higher-rank-cat0/tree/v1)
**Companions:** [Paper 1](https://mathpreprints.org/TNMLC.MDGSW) ([doi:10.5281/zenodo.25537969](https://doi.org/10.5281/zenodo.25537969)) · [Paper 2](https://mathpreprints.org/JMRKW.NVWBM) ([doi:10.5281/zenodo.25542040](https://doi.org/10.5281/zenodo.25542040))

## Abstract

We prove the strong Tits alternative — every subgroup is virtually abelian or contains a nonabelian free subgroup — in several new higher-rank nonpositively curved settings, including spaces of flat rank at least three that admit rank-one isometries. First, we prove the strong Tits alternative unconditionally for all closed real-analytic 4-manifolds of nonpositive sectional curvature, removing both the no-cycle and equal-singular-angle restrictions of Xie (2004). This follows from a general theorem in arbitrary flat rank: if the random-walk hitting support of a finitely generated nonamenable subgroup of a CAT(0) group lies in a one-dimensional discrete-branching Tits component, then the subgroup fixes a point at infinity or contains a nonabelian free subgroup. Second, we prove the strong Tits alternative for every CAT(0) group whose minimal invariant splitting consists of a Euclidean factor together with irreducible factors that each either have flat rank at most two or have a thick spherical building as Tits boundary, with no discreteness assumption on factor projections and no geodesic completeness. Third, for any geometric CAT(0) action of flat rank at most three, we show that every subgroup with an infinite centralizer or a finite orbit in the visual boundary satisfies the strong Tits alternative; in arbitrary flat rank n we establish the same for normalizers of free abelian subgroups of rank at least n-2, for subgroups preserving a closed convex subspace whose asymptotic cones have compact topological dimension at most two (without cocompactness), and for CAT(0) groups acting simplicially on trees with vertex stabilizers satisfying the alternative. All main theorems rely solely on published literature and the independently proved results of our companion paper.

## Contents

- `paper/strong_tits_4manifolds_higher_rank_cat0_v1.pdf`: compiled PDF (`19` pages, v1).
- `paper/strong_tits_4manifolds_higher_rank_cat0.tex`: standalone LaTeX source (self-contained bibliography, no external figures).
- `timestamps/`: cryptographic timestamp proofs (RFC 3161 + OpenTimestamps) committed immediately upon publication.
- `CITATION.cff` and `SHA256SUMS`: citation metadata and file checksums.

## Build

```bash
cd paper
pdflatex -interaction=nonstopmode strong_tits_4manifolds_higher_rank_cat0.tex
pdflatex -interaction=nonstopmode strong_tits_4manifolds_higher_rank_cat0.tex
pdflatex -interaction=nonstopmode strong_tits_4manifolds_higher_rank_cat0.tex
```

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-22 22:38:49 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981239** (`2026-12-22 22:53:33 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

## Acknowledgments

This work was done overwhelmingly by AI models, under author's supervision and steer, variously using Anthropic's Claude, OpenAI's ChatGPT and Google's Gemini. The author stands behind every result in this paper and assumes full responsibility for its correctness.

## Rights

All rights reserved. Copyright (C) 2026 Dave Goel.
