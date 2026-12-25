# 2276. Infer arguments under matching blocked projections

In Cubical.Algebra.Group.ZAction, the local integer lemma returns
a dependent pair. Its witness is `lem _ _ .fst` and the evidence
uses `lem _ _ .snd`. Comparing the evidence types exposes an equality
between two first projections. Projection drops a retained call.
A blocked match still records the function and every elimination,
including the projection.

In lossy mode use that information only for two checked calls to
the same function ending in the same field, with at least one
metavariable blocker. Leave capture, rewriting and projection-like
functions out. Reuse the retained-call trial. It checks the complete
spines in order, respects unused arguments and checks the images
without solving after assignments. Failure or a remaining delay
rolls back the trial. This choice of arguments need not be unique.

Retaining all projected calls instead broke the visible eta helper
test and pushed Exact and IntMod over budget. Requiring the second
blocker to be a variable left the two uncertain calls in Zed unsolved.
A call already reduced to a concrete pair can still lose its origin.
[Naming the fields](#name-the-fields-of-a-finished-call) of such a call recovers
it in one common case.

The [control measurements](../bench/history/2026_12_16_stuck_projections/README.md)
cover the smaller reproducer and existing Cubical roots. Agda 2.8.0
and all four modes accepted both directions and the inferred second
projection. They rejected strict inference, conflicting arguments,
a wrong proof, mismatched fields and an unused hole. Projection,
clause head, injectivity and trial specifications passed Agda
double-check and all four local modes. The 3,054 core, elaboration
and upstream fixture cases passed before integration with 2275.
After integrating 2275, all 3,057 cases passed, the controls agreed
again, and ZAction reached the same later diagnostic.

## Name the fields of a finished call

`MetricSpaces/DedekindReals` of TypeTopology compares a pair of two unknown fields
with a finished call whose result is a pair of a large function and its proof.
Conversion opened the call and copied its image into both fields. Every later
comparison then repeated that proof, and the module ran out of steps.

`name_fields` in
[`unify_pair_solutions.ml`](../../agda-oxide/semantics/core/unify/unify_pair_solutions.ml)
solves the fields as the projections of the call, by its name. It needs

- lossy inference, a finished and unsealed call, and an eta record without
  irrelevant fields;
- a different unsolved metavariable for every field, each applied to a pattern
  that covers the arguments of the call;
- an image too large to copy: more than 8,192 nodes or steps for some field.

The size limit matters. A named field has to run the call again when it is
compared. Without the limit `pisano-periods` in agda-unimath, `Parameterized` in
agda-categories and `Algebra/Ring/Base` in Cubical ran out of steps. The specification
shows that the projections rebuild the call.

A read-only comparison has to start again before it may solve. Ask for that only after
every field turned out to be unknown. Asking for each record that met a call took
`Ordinals/Omega` in TypeTopology from under 60 million steps to over 100 million.

## Compare the arguments of a known record's field

A field such as `_<_ {{order}}` is a projection, so its arguments were never
compared first. In Agda `order` is a definition with a copattern clause, and the
head of `_<_ {{order}} p q` is that definition. Agda's first-order shortcut then
compares `p` and `q` before it unfolds the relation. The difference shows when the
relation ignores part of an argument. `p < q` on the rationals only reads the two
fractions, so the proof that `p` is in lowest terms stayed unsolved in
`make _ : a < d`.

`same_known_record` allows the trial when the record evaluates to the same
constructor form on both sides and an argument after it is still unknown. The other
conditions of the retained-call trial are unchanged. Without an unknown argument there
is nothing to infer. Comparing the arguments anyway took `Ordinals/Limit` in
TypeTopology past 300 million steps: `⟨ α ⟩` only reads the carrier of `α`, and its
argument contains the proof that `α` is well ordered. A record stored in a type is a
copy of the record in its definition, so a field given by a closed lambda is compared
by its syntax, with at most 256 steps.

Agda does not always reach the shortcut. When an operand has no arguments,
`implicitNamedArgs` returns its type reduced, and the relation is already unfolded.
`use a _ l` with `l : a < b` therefore fails in Agda. `operand_family` in
[`head_elimination.ml`](../../agda-oxide/semantics/elab/expressions/head_elimination.ml)
gives up the name of the call in that case.

Ag2O and Agda 2.8.0 agree on 32 of 35 small modules, 15 of them on a two-field example
and 20 on the rationals of TypeTopology. Three on the rationals differ:

- In `F (make _)` Agda also reduces the type of `make _` and leaves the hole open.
  Ag2O solves it, and the solution is checked as usual.
- For `make : {p : Q} → p < d` Agda infers `p` in both `make` and `make x`. Ag2O leaves
  it unsolved.

Open question: can an omitted argument wait for the comparison of the whole call?

[Measurements](../bench/history/2026_12_25_named_fields/README.md).
