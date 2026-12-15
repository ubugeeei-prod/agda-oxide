# Exercise strict splits and record refinements through source programs

Keep the implementation at `bac19325` fixed. Compare the adjacent
[index suite](../../agda-oxide/semantics/elab/constraints/indices_test.ml) with and
without new examples using the [mutation runner](0108_mutation_testing.md).

```
./x mutate agda-oxide/semantics/elab/indices.ml agda-oxide/semantics/elab/indices_test.ml
```

| Index suite | Compiled | Killed | Survived | Timed out | Excluded |
| --- | ---: | ---: | ---: | ---: | ---: |
| Before | 236 | 149 | 87 | 0 | 0 |
| After | 236 | 159 | 77 | 0 | 0 |

The survivor lists differ by ten sites. All 36 named cases pass natively
and with mutations disabled. The following boundaries account for the
change.

- Four sites govern deletion of a reflexive equation under `--without-K`.
  With `--two-level`, a family in `SSet` permits that split. Changing
  only its sort to `Set` makes the split fail.
- Four sites govern replacement of a field in a partially refined record.
  Equate three fields in reverse order so the final replacement has to
  traverse two other fields. Equating one field alone cannot prove the
  records equal.
- One site would treat an undecided constructor equation as impossible.
  A record holding `f n ≡ f m` for unknown `f` cannot be eliminated by
  an absurd pattern.
- One site starts the depth count for a missing branch. A constructor
  carrying 32 boxes around the empty type needs no clause, just as the
  [explicit absurd pattern](0749_health_record_emptiness.md) succeeds.

Agda 2.8.0 with `--double-check` agrees on acceptance and rejection.
For the stuck field, Agda reports unsolved constraints and agx rejects
the absurd pattern. The diagnostics differ. The remaining 77 sites
still need individual reachability and equivalence analysis.
