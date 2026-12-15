# 1707. Read an applied path in two parts

Agda's [applied constructor rule](0986_path_occurrences.md) needs four
terms at the enclosing polarity. Read the final path and coordinate
from two applications. Match [the four-argument view](1617_four_argument_view.md)
on the prefix to recover the level, family and endpoints. A definition
at the residual head requires exactly six arguments. Keep the primitive
and constructor guards, and visit the path before the left endpoint,
right endpoint and coordinate.

Other applications keep the original term for normalization and go
through the general spine logic. A bare head already has an empty
argument list. Passing it directly to `spine` avoids constructing a
pair and preserves the guard on partial clauses, which requires at least
one constructor argument. Every call to `scan` still charges one step.

## Checks

In a direct scanner probe, track each variable as a separate argument
of the owner. Compare node order, edge labels and spent fuel in the
reference, cached, native and projection modes. Use the same inputs as
the [allocation measurements](../bench/history/2026_12_15_positivity_paths/README.md),
with additional arities. All 28 results matched. A budget one step
below each observed cost raised `Resource_exhausted Steps`.

| Head and arguments | Observed steps | Edges |
| --- | ---: | --- |
| Path primitive, constructor, six | 6 | Strictly positive at 4, 2, 3, 5 in that order |
| Same at five, seven or 64 | 7, 9, 66 | Strictly positive at 4, mixed at other positions from 2 |
| Path primitive, variable, six | 7 | Strictly positive at 4, mixed at 2, 3, 5 |
| Axiom, constructor, six | 8 | All mixed |
| Axiom, two | 3 | Both mixed |

The existing applied path case in `positivity_datatypes_test.ml` covers
one accepted term and two negative occurrences. Agda 2.8.0 accepts the
first and rejects both others with `NotStrictlyPositive`. The scanner
probe exercises the decomposition directly. The `applied-bad` lemma in
`positivity_scan.agda` covers the combination of four occurrences,
assuming the decomposition.
