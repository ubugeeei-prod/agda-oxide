# Pattern lambda differential

The proof lane looks for wrong acceptances by comparing generated programs
with pinned Agda 2.8.0. This record covers pattern lambdas and absurd
lambdas, most of them given as arguments, where the expected type comes
from the function being applied.

## What is tested

The "pattern lambda differential" case in
[`patterns_test.ml`](../../agda-oxide/semantics/elab/clauses/patterns_test.ml)
generates 3,000 modules from seed 1. Each declares `Fin`, `Vec`, list
membership `_∈_`, `Apart` (a list whose head proves itself absent from the
tail), a pair record, and consumers whose argument types the lambdas must
meet. Each module then has one to four uses taken from eighteen templates.
One time in four, the template has one mistake:

- a clause split on `ℕ`, `Bool`, or a pair, given to `app`. The mistake
  drops a clause or puts a pair where `ℕ` is expected;
- `λ ()` at `⊥ → ℕ`, `Fin zero → ℕ`, and `1 ≡ 0 → ⊥`. The mistake puts it
  at an inhabited domain;
- `λ { (there ()) }` at `0 ∈ (1 ∷ []) → ⊥` with the indices given
  explicitly, and as the head of `Apart (0 ∷ 1 ∷ [])` with the indices
  left to unification, the shape of `PatLamIndex.agda`;
- clauses of two arguments, given to `app2`. The mistake gives one clause
  a different arity;
- clauses against a hidden index (`{n : ℕ} → Vec ℕ n → ℕ`), against
  `refl` under hidden binders, nested pattern lambdas, `λ where` layout,
  copattern lambdas (`λ { .fst → 1 ; .snd → 2 }`), and an absurd hidden
  argument (`λ { {()} }`);
- `λ { fz → 0 ; (fs ()) }` at `Fin 1`. The mistake uses `Fin 2`;
- a dependent pattern lambda `λ { zero nil → 0 ; (suc n) (cons x xs) → x }`.
  The mistake puts `nil` at `Vec ℕ (suc n)`;
- a pattern lambda inside a recursive function that calls it on `n`. The
  mistake calls it on `suc n`.

Pinned Agda 2.8.0 accepts 1,735 cases and rejects 1,265. The rejections
are `CoverageIssue`, `ShouldBeEmpty`, `UnequalTerms`,
`ImpossibleConstructor`, and `TerminationIssue`. agx makes no wrong
acceptance.

agx rejects 174 cases that Agda accepts: every case that gives
`λ { (there ()) }` as the head of an `Apart` list. agx asks whether
`here` applies before the indices of the outer `_∷_` are known and fails
with "cannot decide whether the constructor here applies". This is the
`PatLamIndex.agda` wrong rejection that round 13 of the proof lane found.
The same lambda passes when the indices are given (`useNotIn {0} {1 ∷ []}`)
or the type is written in a signature. The test pins the verdicts, the
digest of the sources, and the number of these known rejections, so a fix
has to update the count. `AGX_PATTERN_LAMBDA_DUMP`,
`AGX_PATTERN_LAMBDA_SEED`, and `AGX_PATTERN_LAMBDA_COUNT` write the cases
of another seed to a directory with agx's verdicts. When the dump
variable is set, the pinned comparison is skipped.

Later, a constructor application with a pattern-lambda operand is checked
as a function application, which compares the result first. The indices
are then known when the lambda is checked, all 3,000 cases agree, and the
test no longer counts known rejections.

The generator avoids overlapping clauses. agx rejects an unreachable
clause that Agda only warns about (decisions 0064 and 0504), so such
clauses would only add known wrong rejections. An earlier draft that
included a catch-all after `true` and `false` produced exactly those.

This is executable conformance evidence on generated inputs. It does not
cover pattern lambdas with `with`, pattern lambdas that capture module
parameters, or erased and irrelevant pattern lambda arguments.
