# The cycle rule needs a strongly rigid occurrence

`unify_indices` in `indices.ml` meets equations `x = t` with x a flexible
variable. At this commit it reports the case `Impossible` whenever
`mentions` finds x anywhere in t and t's head is a constructor. That
refutes `n = suc (pred n)`, which n = 1 solves, so a clause can match it
absurdly and prove ⊥. The indices lane owns the fix. This record states
the rule the fix should meet.

[`indices.agda`](../../agda-oxide/semantics/elab/constraints/indices.agda), module
`Occurs`, models first-order terms: variables, constructors applied to
terms, and stuck heads (defined functions, postulates, projections)
applied to terms. Values are finite constructor trees, and a stuck head
may denote any function on values. `Rigid x t` holds when x occurs in t
through constructors alone. The file proves:

- `rigid-cycle`: if x occurs strongly rigidly in the arguments of a
  constructor, `x = c ts` fails under every assignment and every meaning
  of the stuck heads. A value is larger than each of its parts.
- `mentions-unsound`: refuting every equation whose constructor-headed
  side merely mentions x is unsound. The counterexample is
  `n = suc (pred n)` with n = 1, and `pred-solvable` restates it on ℕ.
- `rigid?-sound`, `decided-cycle`: a boolean check that follows
  constructors and stops at stuck heads answers `true` only for strongly
  rigid occurrences. So reporting a cycle only on its `true` answer is
  sound.
- `solution-solves`: when x does not occur in t at all, assigning x the
  value of t solves the equation. An occurrence that is not strongly rigid
  must stay undecided (`Stuck`) and must not be reported as impossible.

The model covers inductive datatypes only. Because values are finite
trees, coinductive constructors and records with eta-equality fall outside
it. For a coinductive stream, for example, `xs = cons a xs` is solvable.
The rule must not treat those constructors as rigid without an argument of
its own. Binders, metavariables, literals, and the other
unification rules (injectivity, conflict, deletion) are omitted. This is
a specification proof about the model. It is not a proof about
`indices.ml`. The executable cases in `indices_test.ml` check the
implementation, including that `n ≡ n + 1` stays undecided. A conformance
case for `n ≡ suc (pred n)` belongs with the indices fix, because it
fails at this commit.
