# Infer a path constructor below a function binder

Cubical.HITs.Bouquet.FundamentalGroupProof uses compPathP' with a family
that returns functions. Its first path is implicit. Comparing the codomains
exposes `p i` against `loop a i` under an extra binder. The right side
retains the constructor under an interval application, so the ordinary
constructor case did not recognize it.

Accept the fully applied interval eliminator at that same rigid coordinate
when its path is a constructor. Keep the existing assignment under trial,
including the check that no later binder escapes into the solution and
the checks of both endpoints. Other path shapes keep their previous tests.
The interval algebra in unify_paths.agda is unchanged. This is an
executable inference regression, outside that algebra.

Agda 2.8.0 and the four modes accept an inferred edge, its explicit
version and the case with two later binders. They reject an explicit
constant path and a constructor using a later argument instead of a.
A separate client of the actual compPathP' also passes in reference mode.
See the [step boundary and measurements](../bench/history/2026_12_17_constructor_coordinates/README.md).
