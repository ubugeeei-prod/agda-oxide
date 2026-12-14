# 1374. Report a clause without a signature before type errors

Agda 2.8.0 scope-checks the whole file before it type-checks any
declaration. Its nicifier gives a clause to a lone signature of its
block when the clause could be a call of that name
(`couldBeFunClauseOf`). If no signature takes the clause and its
left-hand side is more than a single name, it stays a `NiceFunClause`.
The scope checker then fails with `MissingTypeSignature`. In

```agda
pred : N → N
pred zero = zero

half (suc (suc n)) = n
```

Agda reports the missing signature of `half`. Ag2O checked declarations
in order, so it reported the incomplete `pred` first.

## Decision

`Declaration_warnings.clause_without_signature` makes one syntactic pass
over the file. It records every declared name and its `_`-separated
parts, except datatype constructors. That covers signatures in any block
or `where`, data and record names, record constructors, pattern synonyms,
unquoted names and the notation of `syntax` declarations. It returns the
earliest clause where all of these hold:

- The left-hand side is an application headed by a name.
- None of the clause's left-hand name tokens is one of those spellings.

Clauses inside expressions, such as a `let`, are not examined, because a
`let` may define a function without a signature.

`Elab` checks the file in order as before. Only when that fails with an
error of this file does it run the pass. If the pass finds a clause after
the error's position, the error is replaced by "missing type signature
for NAME" at that clause. NAME is the head that `Patterns.lhs` finds, so
an imported operator such as `_,_` is named as the in-order check names
it. An error of an imported module is not replaced, because Agda checks
those modules while it scope-checks. A clause the pass finds wrongly can
therefore only rename the error of a file that is rejected anyway.
Without an earlier error, the clause is reached and reported in order.

A first version ran the pass before every check. It cost about 3% of the
CPU time of `agda-oxide/semantics/core/unify.agda`. Its steps also made
the work before the leading imports depend on the rest of the file,
which the editor's import checkpoint
([`1361_editor_import_reuse`](1361_editor_import_reuse.md)) does not
allow. Running the pass only after a failure costs an accepted file
nothing.

## Evidence

Pinned Agda gives `MissingTypeSignature` before the earlier coverage
error for each of these:

- a module body;
- a `where` block;
- a nested module;
- a `private` block;
- a mixfix left-hand side;
- a clause whose signature had already received its clauses.

The owned cases are
[`ex25_reject_clause_without_signature`](../fixtures/owned/features/ch07_function_definitions/ex25_reject_clause_without_signature.agda)
(reject) and
[`ex26_clause_names_its_signature`](../fixtures/owned/features/ch07_function_definitions/ex26_clause_names_its_signature.agda).
The second is accepted, and covers an infix clause, a signature
separated from its clauses, a definition without patterns and a `let`
function.

## Open questions

- A clause for a signature that already received its clauses is not
  found earlier, because its name is declared. Agda reports it in scope
  checking.
- Another scope error before the clause, such as a name that is not in
  scope, is replaced by the missing signature. Agda reports it first.
