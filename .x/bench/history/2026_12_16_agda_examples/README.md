# Agda's own examples, 2026-12-16

Every `.agda` and `.lagda*` file (346) under `examples/` of the pinned Agda
checkout (v2.8.0, 3d04bacc) was checked in a private copy, with interface
files removed, by pinned Agda 2.8.0 (`agda --no-libraries -i ROOT FILE`) and
by agx (`check --diagnostics compact --no-libraries --include ROOT FILE`).
`ROOT` is the directory that the module name implies. Where Agda reported
`FileNotFound` from that root alone, the run added the root that upstream's
`examples/Makefile` uses (`simple-lib` for `arith/`, `lib` for `order/`,
`outdated-and-incorrect/AIM6/Cat/lib` for that directory and `lib` for the
remaining modules). [`results.tsv`](results.tsv) has one row per file: its
roots, both verdicts, agx's verdict before and after
[decision 2322](../../../decisions/2322_agda_examples_sweep.md), Agda's first
located error and agx's first diagnostic after the change.

| Agda / agx | before | after |
| --- | ---: | ---: |
| both accept | 187 | 210 |
| both reject | 129 | 129 |
| Agda accepts, agx rejects | 30 | 7 |
| Agda rejects, agx accepts | 0 | 0 |

The 23 modules that changed failed on `--no-termination-check` or
`--no-positivity-check`, directly or through an import.

## Remaining modules that Agda accepts and agx rejects

- `AIM4/bag/Bag.agda:110:32`: `El (Bag a) !=< BagType a`. agx stores the
  parameter types of a datatype declared in an `abstract` block in normal
  form, with abstract definitions unfolded. Agda keeps them as elaborated, and
  checks the later function signature `LookupResult a x b'` in concrete mode,
  where both sides are `El (Bag a)`. A five-line repro: inside `abstract`,
  `Bag a = datoid (El a)`, `data LR (a : D) (b : El (Bag a)) : Set where`
  and `g : (a : D) → (b : El (Bag a)) → LR a b → D`.
- `DTP08/conor/Talk.agda:105`: the `TERMINATING` pragma is unsupported
  ([decision 0938](../../../decisions/0938_non_terminating_functions.md)).
- `DoNotation.agda:151:35`: ambiguous constructor before the expected type is
  known.
- `ISWIM.agda:106:35`: a lambda checked against a type that is still a
  metavariable application.
- `TT.agda:287:18`: `not in scope: SET`.
- `sinatra/Typed.agda:83:27` (and `sinatra/Example.agda`, which imports it):
  an implicit argument is left unsolved.

All 129 modules that Agda rejects are rejected by agx. Their first
diagnostics were not yet compared in detail.
