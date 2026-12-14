# Adopt the proof prelude

[`1302`](1302_shared_proof_prelude_proposal.md) proposed one library of
lemmas that specifications share. The project owner accepted it.
This record states what was built.

## One library and one extra include directory

[`lib/proof_prelude/proof_prelude.agda`](../../lib/proof_prelude/proof_prelude.agda)
holds equality, empty, sum and product types, Booleans with `decide`,
natural-number order and arithmetic, and list lemmas, under `--safe
--without-K`. It imports only Agda's builtin modules, with explicit `using`
lists. No implementation depends on it, and it has no OCaml counterpart.

[`verify.ml`](../verify/verify.ml) treats it as a specification:

* `proof_targets` puts the prelude first and requires `--safe`, as it does
  for colocated specifications.
* `proof_includes` gives every other specification its own directory and
  then `lib/proof_prelude`. `agda_invocation` passes both with `-i`.
* `specification_inputs` hashes the sources of every include directory
  into the stamp. Editing the prelude invalidates every stamp and checks
  every specification again.
* `self_rule` lists the prelude as a source of `@@self` and passes
  `--include lib/proof_prelude` to each of the four ag2o modes. Each Dune
  sandbox therefore holds the file.
* The rule generator depends on `lib/proof_prelude/*.agda`, so its
  sandbox sees whether the prelude exists. The import audit covers the
  prelude.

The include is a plain relative directory. No symbolic link is created,
so Windows checkouts and `x.ps1` are unaffected. A workspace without the
prelude keeps the previous behavior.

## Evidence

A new case in `verify_test.ml` adds a prelude to a two-specification
workspace. It checks that the generated `@@self` rule lists the prelude
and passes the include to every mode, and that pinned Agda checks all
three files. Each check must read the prelude directory. An unchanged
rerun checks nothing, and editing the prelude checks all three again. All
26 verify cases pass.

On the full workspace, `verify proofs` with Agda 2.8.0 checked 155 files,
the prelude included, in 207 s. `dune build --root . @@self` passed in all
four modes.

## Installation

The package `agx-proof-prelude` installs the prelude in its library
directory, next to the specifications that the other packages install.
An installed specification that imports it is checked with both directories
on the include path, as the prelude README shows.
