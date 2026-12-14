# Keep opaque instances and branch placeholders in their proper scopes

An opaque block containing signatures, clauses and unfolding directives
can occur inside a non-local instance block. Leave the block intact so
the normal sealing logic controls reduction while each signature registers
at the existing nesting level. Agda 2.8.0 --double-check and Ag2O agreed
on the reduced choice example, including rejection of unfolding outside
the block, a wrong endpoint, missing unfolding and an ill-typed choice.

In a nested pattern lambda a branch consisting of an underscore may be
determined by a later field. Its generated helper belongs to the enclosing
definition's metavariable range. Check coverage immediately and defer
final discharge to that definition when such a branch exists. In the
dependent record example both checkers infer Bool. An unused hole, an
incorrect universe and a missing clause all fail. The outer declaration
must still discharge its obligations. Copattern lambdas retain their
existing check.

In Graded Type Theory, Exact-or-at-most stopped at 932:10 before the
opaque change and 1242:21 after it. The branch change also unblocked
Linearity (218:19), Linear-or-affine (4443:19) and Relevancy (846:21).

## Stable control

The [original-source procedure](../bench/history/2026_12_15_substitution_conversion/README.md#original-sources)
in reference mode checked Definition/Untyped/Bool.agda under /usr/bin/time
-lp with the pinned OxCaml. Each run reported 996 definitions. A is
4db98320, B adds opaque instances and C also defers branch placeholders.

| Build | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: |
| A | 4.51 | 613449728 | 42505439292 |
| B | 4.53 | 613498880 | 42541940085 |
| B | 4.56 | 613580800 | 42544361742 |
| A | 4.71 | 613711872 | 42535878932 |
| B | 4.80 | 613564416 | 42557642073 |
| C | 4.93 | 614449152 | 42534696204 |
| C | 4.56 | 614498304 | 42522879996 |
| B | 4.72 | 615956480 | 42558442788 |

Mean instructions rose by about 0.05% in the first pair and fell by
about 0.07% in the second. Times vary under concurrent load.
