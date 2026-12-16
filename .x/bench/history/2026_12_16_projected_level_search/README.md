# Projected binders at rigid levels

[Decision 2170](../../../decisions/2170_projected_level_search.md)

On Cubical Mini `fba95bc9622375fa5920851f13e7492f1adaf36e` run
`ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include src src/Foundations/Base.agda`.
Reference, cached, native and projection all advanced from 63:19 on
`2f0d2c4a` to 350:9 on `b1812088`. The latter still cannot infer
the path family in a duality instance. Agda 2.8.0 accepted the original
with `agda --no-default-libraries src/Foundations/Base.agda`.

Check the [projected function test](../../../../agda-oxide/semantics/elab/constraints/instances_test.ml)
with a matching module declaration. All four modes and
`agda --no-libraries --double-check` accepted the polymorphic case
and an application of `law {u = lzero}`. They rejected a zero-only
instance, distinct incompatible instances and replacing the body with
`x`. An extra nested probe with `f : Fn (Fn A)`, `x : Fn A` and
`a : A` returned the reflexive path at `f x a`. Ordinary Agda and all
four modes accepted it, while Agda's optional double check reported
`HidingMismatch`. The zero-only mutation failed in all modes and
in Agda. The native instance, declaration, generalization and elaboration
suites passed 110, 67, 41 and 135 cases plus four differentials.

## Equal outputs

Use OxCaml 5.4.0+ox with fresh processes after checking the original.
Start from the polymorphic test case in module `cost_projection`.
Replace `law` with 320 copies named `law0` through `law319` and
insert a hidden `{u : Level}` before each `{A : Set u}`.
Both builds check all 326 definitions. For `cost_ambiguous` rename
the module, append the second instance from the ambiguous case under
a new `instance` block, then append the original `law` without an
explicit level. Both builds reject `_1619 A .Fn A` as a function
at 655:42. This second workload exercises the waiting search.

Run `/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --eval-mode reference .tools/MODULE.agda`.

| Workload | Revision | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Projection | 2f0d2c4a | 0.01 | 0.01 | 22511616 | 157410872 |
| Projection | b1812088 | 0.01 | 0.01 | 22462464 | 157305060 |
| Projection | b1812088 | 0.02 | 0.01 | 22478848 | 157271542 |
| Projection | 2f0d2c4a | 0.01 | 0.01 | 22511616 | 157262168 |
| Ambiguous | 2f0d2c4a | 0.01 | 0.01 | 22544384 | 158541169 |
| Ambiguous | b1812088 | 0.01 | 0.01 | 22495232 | 158872605 |
| Ambiguous | b1812088 | 0.01 | 0.01 | 22495232 | 158763358 |
| Ambiguous | 2f0d2c4a | 0.01 | 0.01 | 22544384 | 158742769 |

Mean retired instructions changed by −0.031% on success and +0.111%
on ambiguity. Mean RSS fell by 0.182% and 0.218% respectively.
One successful candidate run took an extra timer tick. These short
runs do not establish a speedup.
