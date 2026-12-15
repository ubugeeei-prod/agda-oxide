# Kitcat pairs and empty types

[Decision 2127](../../../decisions/2127_kitcat_pairs.md)

## Original modules

Run `check --diagnostics compact --jobs 1 --include ROOT --eval-mode MODE`
on each file under Kitcat's original `src` root. The original package
flags and resource limits apply. Reference, cached, native and projection
reported the same counts in fresh processes. Agda 2.8.0 with
`--no-default-libraries --double-check` accepted each file.

| Path under src | Definitions |
| --- | ---: |
| Core/Data/Sigma/Type.lagda.md | 6 |
| Core/Data/Sigma/Base.lagda.md | 3 |
| Core/Data/Sigma.lagda.md | 0 |
| Core/Data/Empty.lagda.md | 7 |

The last path also requires the bodyless absurd clause change.
Two accepted application displays, five rejected applications, one
accepted unary alias and four rejected aliases agreed with Agda in all
modes. With an eta constructor, the four variants of an inferred
Boolean box were rejected before the mark guard. Agda and all four
modes accept all four after it. A marked non-eta result under an eta
wrapper still requires copattern translation. Native suites passed
95 pragma cases, one primitive differential and nine trigger cases.

## Mark guard controls

A is the named constructor and application display implementation.
B adds the count guard and solved field handling, built with the same
OxCaml 5.4.0+ox. Use the reference evaluator, a fresh process and
`/usr/bin/time -lp` for each run. Both original controls checked six
definitions. The repeated workload checked 1,000 in each run and
Agda also accepted it with double checking.

For the repeated workload, import `Σ` and `_,_` from Agda.Builtin.Sigma
and `Bool` from Agda.Builtin.Bool under `--exact-split -Werror`.
Mark `_,_` INLINE once and concatenate the following definition
with the decimal suffix changed from 0 through 999.

```agda
p0 : Bool → Bool → Σ Bool (λ _ → Bool)
p0 x y = x , y
```

| Input | Build | Wall (s) | User (s) | Peak RSS (bytes) | Instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Core/Data/Sigma/Type | A | 0.00 | 0.00 | 12353536 | 54749860 |
| Core/Data/Sigma/Type | B | 0.00 | 0.00 | 12353536 | 54492316 |
| Core/Data/Sigma/Type | B | 0.00 | 0.00 | 12353536 | 54266987 |
| Core/Data/Sigma/Type | A | 0.00 | 0.00 | 12337152 | 54246192 |
| Issue6660-Pair | A | 0.01 | 0.00 | 11993088 | 63907013 |
| Issue6660-Pair | B | 0.01 | 0.00 | 12042240 | 63739927 |
| Issue6660-Pair | B | 0.01 | 0.00 | 12009472 | 63658670 |
| Issue6660-Pair | A | 0.01 | 0.00 | 11993088 | 63565642 |
| Repeated | A | 0.12 | 0.11 | 23855104 | 1432725962 |
| Repeated | B | 0.15 | 0.11 | 23887872 | 1432552795 |
| Repeated | B | 0.15 | 0.10 | 23871488 | 1432082430 |
| Repeated | A | 0.15 | 0.10 | 23838720 | 1432350781 |

Repeated median user time was equal. Median wall time rose from
0.135 to 0.15 seconds under concurrent load. The candidate used
32,768 more median peak bytes. No speed improvement is claimed.
