# Mutual block differential

The proof lane compares generated programs with pinned Agda 2.8.0. This
record covers mutual definitions with forward declarations that mix data
types, records, and functions.

## What is tested

The "mutual block differential" case in
[`declarations_test.ml`](../../agda-oxide/semantics/elab/declarations/declarations_test.ml)
generates 3,000 modules from seed 1. Each module has one to four groups
from sixteen templates. One time in four, a group has one mistake:

- forward-declared `Even`/`Odd` data types and a proof that 2 is even. The
  mistake states 1;
- forward-declared `isEven`/`isOdd`. The mistake makes a call that does
  not decrease;
- a record `Box` declared before the data type that uses it. The mistake
  drops `inductive`;
- a data type declared with no definition. The mistake leaves the data
  type undefined;
- a negative occurrence through a forward-declared data type;
- an induction-recursion universe in a `mutual` block, a forward-declared
  `Tm` whose constructor mentions `eval`, and a forward declaration whose
  constructor index uses a function of the block. The mistake has a type
  error;
- a function defined between the declaration and definition of its data
  type, and a signature whose type is computed by a function defined
  later. The mistake breaks termination or the type;
- forward-declared records, rose trees and forests, an inductive record in
  a `mutual` block, and a record whose function `push` is declared between
  the signature and definition of the record. The mistake has a negative
  occurrence, a call that does not decrease, or a wrong field value;
- a parameterised data type declared as `data L (A : Set) : Set`. The
  mistake defines it as `data L where`, without the parameter;
- a signature without a definition.

Pinned Agda 2.8.0 accepts 1,803 cases and rejects 1,197. The rejections
are `UnequalTerms`, `NotStrictlyPositive`, `MissingDefinitions`,
`NotInScope`, `TerminationIssue`, `RecursiveRecordNeedsInductivity`, and
a missing definition reported as `DisallowedInterleavedMutual`.

## Wrong acceptances

agx accepts 69 cases that Agda rejects, and every case has the same cause.
When the definition of a forward-declared data type or record omits its
parameters, agx still brings them into scope. In
`data L (A : Set) : Set; data L where nil : L A`, Agda reports `A` not in
scope, and agx accepts. The same happens for a record. This was reported to
the coordinator with the repros `DataParams.agda` and `RecParams.agda`.
The test counts these 69 and fails on any other disagreement. There is no
wrong rejection.

Decision 0617 binds a declared type's parameters only by its definition's
header. With it, all 3,000 cases agree, and the test no longer counts known
wrong acceptances.

An earlier draft used `interleaved mutual`. agx refuses it as unsupported
syntax, which gave 20 known wrong rejections in 300 cases, so the template
now writes the same declarations without the block.

`AGX_MUTUAL_DUMP`, `AGX_MUTUAL_SEED`, and `AGX_MUTUAL_COUNT` write the
cases of another seed to a directory with agx's verdicts.

This is executable conformance evidence on generated inputs. It does not
cover `interleaved mutual`, coinductive records, indexed
induction-recursion, or mutual blocks across `where` modules.
