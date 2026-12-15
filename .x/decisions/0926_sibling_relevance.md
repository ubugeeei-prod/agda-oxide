# Restore relevance between copattern fields

The [sibling selector](0920_sibling_projection.md) can use an earlier
field while checking another field of the same definition. The scope
that permits irrelevant arguments in one field must end before checking
the next relevant body.

Add a [three-field case](../../agda-oxide/semantics/elab/clauses/copatterns_test.ml).
An irrelevant field stores a secret. A relevant field computes a successor
and a third copies it by postfix projection. With inputs 10 and 2 the
copy must reduce to 3. Check rejection of a proof that it equals 10 and
of two definitions that expose the secret directly, once in each relevant
field. Agda 2.8.0 accepted the computation, reported `UnequalTerms` for
the wrong result and `VariableIsIrrelevant` for both leaks. The native
suite passed all 31 named cases and its 3,000 generated comparisons.

## Focused mutation evidence

Use the checkout at `d5d8b76b` and the pinned compiler. Generate the
copattern test executable with the project mutation runner.

```sh
./x mutate agda-oxide/semantics/elab/copatterns.ml agda-oxide/semantics/elab/copatterns_test.ml
```

This initial module run with the original tests detected 131 of 233
mutants, with 98 survivors and four timeouts. No sites were excluded.
Only the regions below were retested with the additional case.

Compare the nine sites in `Copatterns.define` on the original and
extended tests. Separately, use `Mutate.sites ~first:1` on `heads.ml`
and pass just lines 538–562 to `Mutate.instrument` in a temporary
mirror with the original `copatterns.ml`. This isolates the seven
sites in the new postfix selection branch. Run the same test executable
for each instrumented build with `AGX_MUTANT` unset, then with each site
identifier in turn. All four controls passed. No focused run timed out
under a 22-second limit or exited by signal.

| Source and site identifiers | Detected before | Detected after | Remaining identifiers |
| --- | ---: | ---: | --- |
| `copatterns.ml` 224–232 | 4 / 9 | 8 / 9 | 225 |
| `heads.ml` 149–155 | 5 / 7 | 5 / 7 | 151, 153 |

The new checks detect sites 227, 228, 230 and 231, which change the
arithmetic or the guard used to restore relevance. Site 225 replaces
`<` with `<=` on clause positions. Each position belongs to one field,
so two distinct groups cannot share that position. The two surviving
selector mutations drop the owner sealing check and the erased helper
check respectively. These tests do not establish whether either guard
is redundant. The counts above cover only the two named regions.
