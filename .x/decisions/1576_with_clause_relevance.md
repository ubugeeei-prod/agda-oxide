# 1576. Check fresh with-patterns at their own relevance

An irrelevant projection can use the variables in scope when the
projection is checked. Its generated with-function may still use that
evidence and irrelevant definitions, but a fresh irrelevant pattern
variable in the child may only be used in an irrelevant position.
At `dfdf8b07c` the outer erasure depth also covered new patterns. All
four modes wrongly accepted returning a fresh hidden field, even from
a nested with-clause. Replaying a parent pair instead failed before the
child's own patterns were checked.

[Abstraction](../../agda-oxide/semantics/elab/clauses/abstraction.ml) carries
the parent's permission on the inherited binders of an irrelevant
copattern. Charge a visit to each context slot. Check the child as a
dotted definition with a fresh erasure depth and restore both settings
on exit. During [clause normalisation](../../agda-oxide/semantics/elab/clauses/clauses.ml),
reuse the parent's known constructor or bound variable for pattern
checking. A fresh variable keeps its own binder. Dependent types still
receive the wrapped field, as in [1547](1547_irrelevant_constructor_evidence.md).

## Checks

Agda 2.8.0 with `--safe --without-K` and all four Agda Oxide modes
agree on the [regressions](../../agda-oxide/semantics/elab/clauses/with_relevance_test.ml).
The following limits are for the original reduced files. Each check
reports `Resource` one step below the given budget. Rejections point
at the same variable as Agda.

| Child | Result | Steps |
| --- | --- | ---: |
| Returns a fresh field | Typing at 15:15 | 572 |
| Returns it under a second with | Typing at 17:14 | 587 |
| Returns it after matching the parent's dependent pair | Typing at 26:15 | 725 |
| Returns it in a dotted definition | Typing at 15:15 | 570 |
| Passes it to an irrelevant argument | Accepted | 584 |
| Uses a field of the parent pair | Accepted | 665 |
| Ignores the parent pair | Accepted | 665 |
| Uses an inherited module variable | Accepted | 578 |

The targeted check also covers splitting a fresh irrelevant field and
a missing branch of a parent split. PS-Lenses `c528a6b831fe` with
standard library `2a5a0dec` now checks `Domain/QList.agda` in all four
modes with 101 declarations and 14,530,603 steps. The previous
[pattern change](1555_constructor_reading_in_clause_arguments.md)
reached 215:54. Other PS-Lenses modules were outside this replay.

## Cost of equal results

On Darwin arm64 with OxCaml 5.4.0+ox, alternate five pairs of processes
on each source. After ten warmup rounds, sum CPU time around `Check.run`
for 50 rounds of all four modes. Measure reference bytes per call with
`Gc.allocated_bytes`. The hidden case passes the fresh field to
`ignore : .Nat → Nat`. The ordinary case branches on a Boolean and
returns a natural number. Both builds report eight and five declarations
respectively.

| Case | Steps | Bytes | CPU ms per 200 checks |
| --- | ---: | ---: | --- |
| Hidden, before | 583 | 996,048 | 113.797, 132.537, 121.846, 119.602, 119.617 |
| Hidden, after | 584 | 996,144 | 122.666, 121.421, 122.824, 131.052, 122.653 |
| Ordinary, before | 636 | 1,054,128 | 145.728, 148.372, 126.052, 140.632, 138.109 |
| Ordinary, after | 636 | 1,054,128 | 127.298, 139.514, 150.585, 140.019, 129.355 |

The hidden case costs one step and 96 additional bytes. Its median CPU
time rose 2.5%. The ordinary case kept its step and allocation counts
and its median CPU time fell 0.8%. A variant modifying individual
binders during telescope assembly added 16 bytes to the ordinary case,
so the context copy stays confined to irrelevant projections.
