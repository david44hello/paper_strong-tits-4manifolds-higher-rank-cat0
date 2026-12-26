# What to read

Dave Goel, *The strong Tits alternative for real-analytic 4-manifolds of nonpositive curvature and higher-rank CAT(0) groups*, [version 1](https://doi.org/10.5281/zenodo.25545946). The theorem numbers follow that version.

Comments in the library are short notes for orientation. What is proved is the Lean statement itself. See [README.md](README.md) for the coverage, assumptions and verification commands.

## Start with a statement

Read [RegistryChallenge.lean](RegistryChallenge.lean) for the five compared statements and their definitions, then [StrongTitsCAT0.lean](StrongTitsCAT0.lean) for all exports. The [claim map](CLAIM_MAP.tsv) gives the paper labels. The library definitions and many external inputs are in [Defs.lean](StrongTitsCAT0/Defs.lean).

## Follow the proof

| Paper section | Where the argument is checked |
| --- | --- |
| §2.1–2.2 | [MetricGraph](StrongTitsCAT0/Proofs/MetricGraph.lean) proves the diameter and tripod results, derives the no-short-cycle property and applies the open-edge argument. [Busemann](StrongTitsCAT0/Proofs/Busemann.lean) supplies the midpoint construction. [BoundaryConsequences](StrongTitsCAT0/Proofs/BoundaryConsequences.lean) derives the support properties from almost-everywhere inputs and proves exact angles on antipodal pairs. [ManifoldReduction](StrongTitsCAT0/Proofs/ManifoldReduction.lean) constructs the action on a connected component. |
| §2.3 | [ManifoldReduction](StrongTitsCAT0/Proofs/ManifoldReduction.lean) constructs the alternatives used in [FourManifolds](StrongTitsCAT0/Proofs/FourManifolds.lean). Inspect the universal-cover assumptions in `ManifoldInputs`, including the wall meridians and product splitting. This result is in the library only. |
| §3 | [ProductsIzeki](StrongTitsCAT0/Proofs/ProductsIzeki.lean) minimizes a dimension sum. [FactorBounds](StrongTitsCAT0/Proofs/FactorBounds.lean) proves factor cocompactness and the two flat-dimension bounds. [ProductCaseOne](StrongTitsCAT0/Proofs/ProductCaseOne.lean) handles buildings and zero-dimensional boundaries. [RankTwoFactor](StrongTitsCAT0/Proofs/RankTwoFactor.lean) obtains a uniform bound from cocompactness and discharges the rank-two case. |
| §4 | [Centralizers](StrongTitsCAT0/Proofs/Centralizers.lean) gives the centralizer and flat-torus quotient arguments, including the product branch. [TreeClosure](StrongTitsCAT0/Proofs/TreeClosure.lean) proves Proposition 4.4 separately. |
| §5 | [CarrierLimits](StrongTitsCAT0/Proofs/CarrierLimits.lean) treats local limits, parallel flats and packing. [CarrierBoundary](StrongTitsCAT0/Proofs/CarrierBoundary.lean) constructs an annulus in a cone. [CarrierAxis](StrongTitsCAT0/Proofs/CarrierAxis.lean) projects the axis. [Transverse](StrongTitsCAT0/Proofs/Transverse.lean) eliminates the translation direction by restricting to its kernel. [Carriers](StrongTitsCAT0/Proofs/Carriers.lean) assembles the carrier and product-slice results. |

## Shared arguments

- [Amenability](StrongTitsCAT0/Proofs/Amenability.lean) and [CAT0Basics](StrongTitsCAT0/Proofs/CAT0Basics.lean) supply group and geometric reductions. [Kesten](StrongTitsCAT0/Proofs/Kesten.lean) proves positive speed from the individual endpoint probability bound. [Orbit](StrongTitsCAT0/Proofs/Orbit.lean) uses the two-step orbit estimate to exclude short powers.
- [CarrierPeriod](StrongTitsCAT0/Proofs/CarrierPeriod.lean) proves finiteness of branching directions in the interior of a periodic semicircle. It proves the separation input internally, via `carrierPeriodInputs`. [Regular](StrongTitsCAT0/Proofs/Regular.lean) supplies the angular triangle inequality, the short-segment theorem and the regular neighborhood of each non-branch interior point.
- [Rigid](StrongTitsCAT0/Proofs/Rigid.lean) derives length-π arcs and simultaneous antipodes for countable subsets. [PiConvergence](StrongTitsCAT0/Proofs/PiConvergence.lean) extracts orbit limits under the π-convergence hypothesis. [RankTwo](StrongTitsCAT0/Proofs/RankTwo.lean) proves that both axis endpoints lie in the support and establishes the equator condition.
- [Meridians](StrongTitsCAT0/Proofs/Meridians.lean) translates a supported semicircle. [AxisFlats](StrongTitsCAT0/Proofs/AxisFlats.lean) constructs the corresponding periodic half-plane or the flat spanned by distinct directions. [NoPeriodicSupport](StrongTitsCAT0/Proofs/NoPeriodicSupport.lean) rules out the first possibility. A common antipode forces branching at every interior direction, contradicting finiteness. [OffCircle](StrongTitsCAT0/Proofs/OffCircle.lean) constructs embedded local arcs with lengths tending to π. The final contradiction uses the resulting sequence of angles. The extraction and non-accumulation lemmas are inputs from the [later companion](https://doi.org/10.5281/zenodo.25564781), pp. 8–10. The proof does not use the doubling and current argument of the printed paper.

## Checks

[NonVacuity](StrongTitsCAT0/NonVacuity.lean) contains examples of individual structures, including the real line and its integer translation action, an interval graph, a three-point building and a singleton carrier. [PrintAxioms.lean](PrintAxioms.lean) reports the logical axioms for all eight exports. The [comparison configuration](comparator.json) selects five statements and enables NanoDa.
