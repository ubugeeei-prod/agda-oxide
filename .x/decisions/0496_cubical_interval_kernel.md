# The kernel knows the cubical interval and the strict universes

This is the first step of Cubical Agda. agx refused every `--cubical` module,
and the kernel had no interval or strict universe. This step adds both to the
kernel only. `--cubical` stays refused, through
[`Options.unsupported`](../../agda-oxide/semantics/elab/options/options.ml), until
the builtin modules, path types, and the Kan operations can back it. No
source program can reach the new values yet.

## Rule

The kernel follows pinned Agda 2.8.0.

- **Sorts.** `Strict ℓ` is `SSet ℓ`, `Strict_omega n` is `SSetωₙ`, and
  `Interval_universe` is `IUniv`. They follow
  `Agda/TypeChecking/Substitute.hs` (`funSort'`, `piSort'`, `univSort'`) and
  `leqSort` in `Agda/TypeChecking/Conversion.hs`:
  - `IUniv → IUniv` is `SSet₀`. A function from `I` into `Set ℓ` or `Prop ℓ`
    stays in that sort. A function into `IUniv` from `Set ℓ`, `Prop ℓ`, or
    `SSet ℓ` is in `SSet ℓ`.
  - A function type with a strict domain or codomain is strict at the
    maximum level. A codomain level that depends on the bound variable gives
    `SSetω` when either side is strict (including a domain in `IUniv`), and
    `Setω` otherwise.
  - The sort of `IUniv` is `SSet₁`. The sort of `SSet ℓ` is `SSet (lsuc ℓ)`.
  - `Set ℓ` and `Prop ℓ` are below `SSet ℓ'` when `ℓ ≤ ℓ'`, never the other
    way. `IUniv` is below itself, every `SSet ℓ`, and `SSetω`, and it is not
    below any `Set ℓ` or `Prop ℓ`. That last rule is why ch45 `ex03` fails
    with `IUniv != Set`.
- **Reduction.** The primitives `Interval_min`, `Interval_max` and
  `Interval_negation` reduce exactly as `primIMin'`, `primIMax'` and
  `primINeg'` in `Agda/TypeChecking/Primitive/Cubical/Base.hs` do:
  - A connection returns its absorbing endpoint, or its other operand, when
    one operand is an endpoint.
  - Negation swaps `i0` and `i1`, cancels a double negation, and moves
    inwards through `∧` and `∨` by De Morgan's laws.
  - Everything else stays an application. An application that waits for a
    metavariable is `VBlocked` on it, so forcing reruns it once the
    metavariable is solved.

  Negation carries the ids of the endpoints and connections it builds, so the
  store needs no new fields and checked imports need no new events.
- **Conversion.** When either side is an interval operation or an endpoint,
  conversion follows upstream `compareInterval`. Both sides become
  disjunctions of conjunctions of literals, where a literal is a forced atom
  with a polarity. They are equal when each is below the other:
  `(∨ rᵢ) ≤ (∨ qⱼ)` holds iff every `rᵢ` contains all the literals of some
  `qⱼ`. Atoms are compared by conversion without solving metavariables.

  Free De Morgan algebras on a set `X` are the free bounded distributive
  lattices on `X ⊎ ~X`, and this order decides equality there. Therefore
  `i ∨ ~ i` and `i1` differ, and so do `i ∧ ~ i` and `i0`. The algebra is not
  Boolean.

  An unequal pair whose atoms are all bare variables is a mismatch. With
  other atoms the equation waits, as upstream's pattern violation does. If
  either side waits for a metavariable, upstream compares the terms
  syntactically. agx accepts only syntactically equal read-backs and
  otherwise waits. A bare metavariable is solved by the ordinary rule before
  this case is reached, as upstream's `compareAtom` assigns it.

## Soundness

- Every equation conversion accepts holds in the free De Morgan algebra, and
  the order test is exact there. Agda accepts the same canonical equations,
  so agx equates nothing that Agda distinguishes.
- Waiting where upstream would solve a metavariable syntactically can reject
  a program that Agda accepts. That is an incompleteness, not an unsound
  acceptance.
- Distributing a meet over joins can grow exponentially. Every clause and
  literal costs a step of the existing fuel, so the blow-up ends as resource
  exhaustion, not as a semantic answer.

## Evidence

The `unify_test` cases cover the following:
- Endpoint reductions and De Morgan negation.
- The lattice laws (commutativity, absorption, and distributivity).
- The non-Boolean inequalities `i ∨ ~ i ≠ i1` and `i ∧ ~ i ≠ i0`.
- Waiting on a metavariable.
- The order and function rules for the sorts.

The corpus at `6d2a9a95`, before and with this change, gives the same
outcome and the same leading output for every file. Both runs used one
32-vCPU Linux testbox with `x corpus --jobs 28`:

| Fixture | Accepted / total |
| --- | --- |
| standard_library | 810 / 1,187 |
| agda_categories | 154 / 502 |
| cubical | 1 / 1,091 |

The one accepted Cubical module, `Cubical/Experiments/CohomologyGroups.agda`,
is checked without `--cubical`, because agx does not apply the fixture's
library flags.

The new case in conversion is the hot path. Three standard-library corpus
runs took 51.10, 50.86, and 49.37 s with the change (peak RSS 664 MiB), and
49.56, 49.74, and 49.54 s before it (peak RSS 664 MiB). The medians are
50.86 s and 49.56 s, and the first sample with the change is the slowest.

## Next

1. Embed `Agda.Primitive.Cubical` and `Agda.Builtin.Cubical.Path`. Bind
   `CUBEINTERVALUNIV`, `INTERVAL`, `IZERO`, `IONE`, and the `primitive`
   declarations. Refuse `IsOne`, `Partial`, and the Kan operations at use
   until they are implemented.
2. Path types: `PathP` lambdas with boundary checks, path application that
   carries its endpoints (upstream's `IApply`), and the eta rule.
3. `transp` with its side condition, and `hcomp`, `Partial`, and `IsOne`,
   one type former at a time. Where the rules are not implemented, the
   operations stay stuck and that is recorded as an incompleteness.
