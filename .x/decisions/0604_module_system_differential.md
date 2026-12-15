# Module system differential

The proof lane looks for wrong acceptances by comparing generated programs
with pinned Agda 2.8.0. In the module system, a wrong acceptance is
usually a scope leak. This record covers module application, `open` with
`using`, `hiding`, `renaming`, and `public`, private names, and ambiguity.

## What is tested

The "module system differential" case in
[`applied_modules_test.ml`](../../agda-oxide/semantics/elab/declarations/applied_modules_test.ml)
generates 3,000 modules from seed 1. Each declares a module `M (n : ℕ)`
with a function `k`, a data type `T` with constructor `mk`, a private
`hidden`, and a submodule `Inner`. Then come one to four uses from
eighteen templates, each inside its own module `W<d>` so that its opens
stay local. One time in four, the template has one mistake:

- an application `A = M n` and `A.k`. The mistake uses `A.hidden`, which
  is private;
- `open M n` with `using`, `hiding`, or `renaming`. The mistake uses a name
  the directive leaves out, hides, or renames away;
- `open M n public using (k)` in `P`, then `P.k`. The mistake drops
  `public`;
- `module B = M.Inner n`. The mistake leaves the parameter unapplied;
- `k` from `M n` and `M (n + 1)` together. The mistake opens both, so `k`
  is ambiguous;
- the constructor `mk` of `M n` and `M (n + 1)` at `M.T n`, and the
  pattern `A.mk` of `A = M n` at `M.T n`. The mistake changes the
  argument;
- `M.k n`, where the mistake leaves out `n`;
- a module's own private definition, a re-export with `renaming`,
  `renaming (Inner to I)`, a definition named `k` beside `open … using (k)`,
  an anonymous module with a parameter, `open R` for a record, and
  `module A = M n using (Inner)`.

Pinned Agda 2.8.0 accepts 1,320 cases and rejects 1,680. The rejections
are `NotInScope`, `NoSuchModule`, `UnequalTerms`, `AmbiguousName`, and
`CantResolveOverloadedConstructorsTargetingSameDatatype`.

## Wrong acceptances

The first run found 245 cases that agx accepted and Agda rejected, all
with one cause. agx ignored the parameter that a module application fixes
in a constructor copy. `open M 1 using (mk)` then `u : M.T 3; u = mk`
checked, and so did the pattern `A.mk` of `A = M 4` at `M.T 3`. Agda
rejects both with `UnequalTerms`. When `mk` of `M 1` and of `M 2` are
both in scope, Agda refuses to resolve them with
`CantResolveOverloadedConstructorsTargetingSameDatatype`, even at
`M.T 1`. The test landed with those 245 pinned as known. 11b5c425
(decision 0609) fixed them, and agx now agrees with Agda on every case.
The test pins the verdicts and the digest of the sources and fails on
any disagreement.

`AGX_MODULES_DUMP`, `AGX_MODULES_SEED`, and `AGX_MODULES_COUNT` write the
cases of another seed to a directory with agx's verdicts. The pinned
comparison is skipped when the dump variable is set.

This is executable conformance evidence on generated inputs. It does not
cover imports of other files, `open import … public`, instance arguments
of module telescopes, or `module _` with hidden parameters.
