# Generated mutual blocks decide positivity as pinned Agda does

The positivity checker's existing cases are written by hand. A wrong
acceptance in this area makes `⊥` provable, so this record adds a seeded
differential test against pinned Agda 2.8.0.

## What is tested

The "positivity differential" cases in
[`positivity_test.ml`](../../agda-oxide/semantics/elab/datatypes/positivity_test.ml)
generate 1,500 modules from seed 2 with a linear congruential generator in
the test, so they do not depend on the standard library's `Random`. Each
module declares one to three types `D0…`, either as a `mutual` block or as
forward declarations followed by definitions. Each type is a data type or
an inductive record, some with a parameter `A`. A module can also declare
a type `G0 : Set` and a family `H0 : Bool → Set` in the block, and a data
type `E` after the block that uses it. Field types are drawn from `ℕ`, the
group's types (applied to generated arguments), arrows, `ℕ → _`, `List`,
and helpers outside the block:

- data types with a positive (`Box`), a negative (`Neg`), and a mixed
  (`Fn`) parameter;
- a record (`Wrap`);
- functions whose argument is kept (`Id`), negated (`Not`), unused
  (`Const`), or kept in one clause and negated in the other (`Sel`).

The test pins three things: Agda's verdict on every case, accepted or
rejected as not strictly positive (no case is rejected for any other
reason); the MD5 digest of the generated sources, so a changed generator
cannot silently invalidate the baseline; and the indices where agx
currently disagrees. A case whose verdict changes fails the test and prints
its source. Setting `AGX_POSITIVITY_DUMP`, `AGX_POSITIVITY_SEED`, and
`AGX_POSITIVITY_COUNT` writes the cases as files, so the oracle can be run
again.

## Findings

Of 1,500 cases from seed 2, 1,394 agree. Seed 3 (6,000 cases, not pinned)
gave 1,999 agreeing acceptances, 3,549 agreeing rejections, 52 cases that
agx accepts and Agda rejects, and 400 that agx rejects and Agda accepts.

- **agx accepts, Agda rejects** (4 in the pinned set). Agda's occurrence
  graph has a node for each parameter of a group member. Any occurrence of
  `D x` in the block adds edges from what occurs in `x` to that node,
  including an occurrence in another member, in `G0`, or in a different
  instance of `D`. The parameter's own polarity then closes a cycle. The
  smallest case is
  `data D (A : Set) where c : (A → ⊥) → D A; data E where e : D (D ℕ) → E`.
  `D` does not depend on `E`, and splitting the block makes Agda accept, so
  this is a parity divergence, not a negative recursive occurrence. Every
  one of the 56 such cases in seeds 2 and 3 goes through such an edge.
  agx rejects each genuine paradox written by hand: `E` with `e : D E → E`
  where `D`'s parameter is negative, `D (D E)`, nesting through `E A`, a
  record, and a mutual `G = D E`.
- **agx rejects, Agda accepts** (102 in the pinned set). Examples: an
  occurrence in the argument of a group member whose parameter is unused
  (`c : D (D A → ℕ) → D A`), and `Const` reported as "not known to be
  strictly positive" in a clause of a block function.

The positivity lane owns both classes and shrinks the lists in the test as
fixes land.

## Scope

This is executable conformance evidence on generated inputs, bounded by
the generator's grammar: no indices, no higher-order parameters, no
`with`, at most three members, and types of depth at most three. It is
neither a specification proof nor a refinement proof. The occurrence-graph
model in `positivity.agda` is unchanged.
