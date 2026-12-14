# Proposal: share helper lemmas between specifications

Status: proposed. Nothing here changes the verification tooling. The
project owner decides whether to adopt it.

## The duplication

Every specification is self-contained, because both checkers search only
the specification's own directory
([`1294`](1294_self_hosting_inventory.md)). On `main` after `3680234e`, the
149 specifications define these copies:

| Helper | Specifications defining it |
| --- | ---: |
| `data _≤_` | 47 |
| `_++_` | 37 |
| `data ⊥` | 36 |
| `sym`, `cong` | 34 each |
| `trans` | 33 |
| `+-suc` | 29 |
| `≤-trans` | 22 |
| `+-assoc` | 14 |
| `if_then_else_` | 12 |
| `cong₂` | 9 |

The copies differ in names, implicit arguments and fixities. One proof
cannot be reused in another file. Each new proof repeats twenty to fifty
lines of order and list lemmas before its first statement.

## What the current include path allows

A probe module `proof_prelude` in a separate directory, imported by a
specification in another one, gave these results:

* With only the specification's directory on the path, as `./x check` and
  `@@self` run today, Agda reports `FileNotFound`. ag2o reports `module not
  found: proof_prelude`. A shared module is not reachable.
* With the prelude's directory added (`-i` for Agda, `--include` for ag2o),
  both checkers accept the import.
* A symbolic link `proof_prelude.agda` in the specification's directory
  that points at the shared file is accepted by both checkers without any
  tooling change.

So sharing is not feasible with the one-directory path alone. It needs
either one extra include directory or a link in every directory that uses
the prelude.

## Recommendation

Add one library, `lib/proof_prelude/proof_prelude.agda`, under `--safe
--without-K`. Give it only general order, list, equality and `Bool`
lemmas, with stable names and explicit `using` lists at every import.
Then change, in one reviewed commit to
[`verify.ml`](../verify/verify.ml):

1. Add `-i lib/proof_prelude` to `agda_invocation`.
2. Add `--include lib/proof_prelude` to every command of `self_rule`.
3. Add the prelude's sources to the proof cache key. Today `proof_inputs`
   hashes only the specification's own directory. Without this change an
   edited prelude would reuse stale stamps.
4. Check the prelude in both invocations even while no specification
   imports it.

Migrate specifications one at a time, deleting each local copy as its
module adopts the prelude. Leave a specification unchanged when its local
lemma differs in strength or in implicit arguments.

Do not use per-directory links. They work on macOS and Linux, but they
need `core.symlinks` on Windows checkouts, which `x.ps1` supports. They
would also hide the extra input from the cache-key logic in step 3.

## Open questions

* Should the prelude be importable by `agda-oxide/` specifications too, or
  only by those under `lib/`, so that generic libraries stay independent of
  the processor?
* Should every lemma the prelude exports carry an ag2o-only regression
  case, so a checker change cannot silently break every importer at once?
