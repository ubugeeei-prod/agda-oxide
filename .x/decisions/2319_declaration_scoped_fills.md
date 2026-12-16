# 2319. Check a fill in its declaration when only later declarations fail

Lane E7b. [2291](2291_checked_hole_synthesis.md) offers a fill only when
the whole edited document checks, so a document with an unrelated error
anywhere after the goal yields no fills at all. Agda loads no goals at all
in that case; an editor that fills holes while the user is in the middle of
a file needs better. This record admits a second, narrower verdict without
offering anything the checker has not accepted.

## Decision

`Fill.verify` checks each proposal in the whole edited document `E` first.
If `E` checks, the fill's scope is `Document`, as before. If `E` fails, the
proposal is still a fill, with scope `Declaration diagnostic`, exactly when
all of the following hold:

1. The goal has a cut (`declaration_cut.ml`): the byte offset where the
   unit around the goal ends. The unit is the outermost declaration that
   contains the goal, found inside module bodies and `private`, `abstract`
   and `instance` blocks, with the clauses and pragmas that follow it up to
   the next other declaration. Mutual blocks, records, datatypes and `where`
   blocks are units whole. There is no cut when nothing follows the unit,
   when a fixity or `syntax` declaration follows it, or when the document
   does not parse.
2. `E`'s error is a lexical, syntax or typing error in the document itself
   (not a resource limit or an import), at or after the cut.
3. The document without the fill, with every goal opaque as during the
   rechecks, fails with the same message at the same place, shifted by the
   edit. It is checked once per `Fill.run`, only when a proposal needs it.
4. The prefix of `E` that ends at the cut, a complete document with every
   goal opaque, checks.

`ag2o/fills` reports the scope, and for `Declaration` the later error and
its line; completion items say "fill checked in its declaration".

## Why the verdict is sound

What is promised: the fill's declaration, with the fill, is accepted by the
checker, and no declaration after the cut can change that; nothing is
promised about the rest of the document, which already failed.

- Condition 4 is a complete check of a document, the same judgment as for
  a `Document` fill, so the fill's declaration is accepted in a document
  that contains exactly the declarations before the cut. Unsolved
  metavariables, missing definitions, coverage and termination are all
  decided at its end.
- The edited document's first `k` declarations are that prefix, so what
  remains to argue is that declarations after the cut cannot change the
  verdict on those before it. Agda checks declarations in order; the only
  constructs through which a later declaration reaches an earlier one are
  the following, and each is excluded or made to fail closed:
  - Fixity and `syntax` declarations apply to the whole block, before them
    too, and so can change how the earlier text parses: condition 1 refuses
    a cut with one after it.
  - Mutual blocks are units whole. A forward-declared function or datatype
    whose definition is after the cut, and a function whose clauses
    continue past it, leave a missing definition in the prefix, which the
    checker refuses: condition 4 fails.
  - Metavariables of the declaration that a later declaration would solve
    are unsolved at the prefix's end, which the checker refuses.
  - Anything else a later declaration might do to an earlier one, such as
    an instance that would make the earlier declaration's search ambiguous,
    makes the edited document fail at the earlier declaration. Its error is
    then before the cut, and condition 2 refuses the proposal. A failure
    that the checker would only report at the document's end is reported
    by the prefix's own check at its end, and condition 4 refuses it.
- Conditions 2 and 3 make the claim local: the first error of `E` is the
  one the document already had, at the same place, so the fill did not
  introduce an earlier error, and every declaration between the cut and that
  error checked with the fill as it did without it. A fill that changes how
  later declarations check, for instance by computing differently in a
  later `refl`, changes that error or its place and is refused.

`declaration_cut.agda` models the verdict: a declaration-scoped fill was
accepted on the prefix, and under a sequential checker (every prefix of an
accepted document is accepted) a document-scoped fill is too, so both
scopes promise the same of the fill's own declaration. It does not prove
that ag2o's checker is sequential; that is the argument above.
`fill.agda`'s theorems are generic in the checker's verdict and cover the
combined verdict: only accepted proposals are published, in order, within
the recheck budget.

## Evidence

`fill_test.ml`: a fill whose document fails later is offered with scope
`Declaration` and the later error; a fill whose own declaration fails is
refused. `declaration_cut_test.ml`: cuts after a function's clauses, inside
a module, around mutual and `where` blocks, and none before a fixity
declaration or at the end.

## Open questions

- A later error inside the same unit (another clause of the same function)
  still blocks every fill of the goal.
- The cut does not descend into parameterized module applications or
  `opaque` blocks' `unfolding` lists, which are units whole.
