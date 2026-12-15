# Irrelevance and Prop differential

The proof lane looks for wrong acceptances with generated programs that are
compared against pinned Agda 2.8.0. This record covers irrelevant
arguments and `Prop` under `--prop`.

## What is tested

The "irrelevance differential" case in
[`heads_test.ml`](../../agda-oxide/semantics/elab/expressions/heads_test.ml) generates
3,000 modules from seed 2. Each module has a proof-irrelevant `P` with one
constructor, an empty `Q : Prop`, a squash `Sq A : Prop`, a data type
`D` whose constructor takes an irrelevant number, and `k : .ℕ → ℕ → ℕ`.
After these come one to three functions to `ℕ`. Each parameter is a
relevant or irrelevant number or Boolean, a proof of `P`, a squashed
number, or a proof of `Q`. A body uses the parameters as results, as
irrelevant arguments of `k`, and as arguments of earlier functions. One
time in eight it uses an irrelevant number in a relevant position, or an
irrelevant Boolean where a relevant one is expected. A quarter of the
functions split their first parameter. Agda refuses that split when the
parameter is irrelevant, or is a proof of `P` or `Sq ℕ` matched for a
number. Up to two fixed equations follow, such as `g 0 ≡ g 1` for
`g : .ℕ → ℕ` or for `g : ℕ → ℕ`, `d 0 1 ≡ d 1 1`, transport between two
proofs of a Prop, an irrelevant variable in a type, a large elimination of
`Sq ℕ`, and absurd matches on `Q` and `.Q`.

Pinned Agda 2.8.0 accepts 1,539 cases and rejects 1,461, with
`SplitInProp`, `SplitOnIrrelevant`, `UnequalTerms`, and
`VariableIsIrrelevant`. agx agrees on every case. An unpinned run of 1,500
cases from seed 1 also agreed on every case. In that run, before the
generator stopped calling a function that needs a proof of `Q` from where
none is in scope, 75 cases were rejected with `NotInScope`. The test pins
the verdicts and the digest of the sources. `AGX_IRRELEVANCE_DUMP`,
`AGX_IRRELEVANCE_SEED`, and `AGX_IRRELEVANCE_COUNT` write the cases of
another seed to a directory with agx's verdicts.

This is executable conformance evidence on generated inputs. It does not
cover shape irrelevance, irrelevant projections, `--experimental-irrelevance`,
Prop-valued records, or `Prop` levels.
