# Checking direct imports keeps the --safe promise transitively

Pinned Agda 2.8.0 rejects a module that uses `--safe` and imports a module
that does not, with `CoInfectiveImport`. It checks only the direct imports
of the module it is checking. agx does not implement the check at this
commit. Given these three modules, Agda rejects `open import middle` in
`safe_top`, and `agx check safe_top.agda` accepts:

```agda
module unsafe_dep where
postulate P : Set

module middle where
open import unsafe_dep public

{-# OPTIONS --safe #-}
module safe_top where
open import middle
Q : Set
Q = P
```

A lane owns the fix. This record states why the direct check suffices.

The section "--safe is coinfective" of
[`imports.agda`](../../agda-oxide/semantics/elab/scope/imports.agda), module
`SafeImports`, models a program as an import graph in which each module
either uses `--safe` or does not. It proves:

- `direct-transitive`, `transitive-direct`: every module passes the direct
  check exactly when every module that a `--safe` module depends on,
  however indirectly, uses `--safe`.
- `blame`: if a `--safe` module depends on a module without `--safe`, some
  module on the path uses `--safe` and directly imports a module that does
  not. The check of that module rejects the program.
- `Decide`: over a finite list of imports, `rejects` checks each import
  once. `rejects-sound` and `rejects-complete` show that it is `true`
  exactly when some `--safe` module depends on one without `--safe`, and
  `accepted-transitive` restates the accepting direction. No reachability
  search is needed.
- `Probe`: the three modules above are rejected by evaluation, as is the
  variant in which `middle` uses `--safe`. A program in which every module
  uses `--safe` is accepted.

The model records only the `--safe` flag. It omits the other coinfective
options, such as `--without-K`, the infective ones, what `--safe` forbids
inside a module, and how interfaces carry the flag. The fix must take the
flag from the imported module's own options, not from its importer. This
is a specification proof about the model. It is not a proof about agx,
which accepts the probe at this commit. A conformance case for the probe
belongs with the fix.

## Conformance test

The coinfective import check landed in `c958f2e2`
([0481](0481_typed_pragma_options.md)). The `pragmas_test.ml` case "should
blame the direct import as the safe import model does" runs five chains
`Top → Middle → leaf`. With a `--safe` top over a middle without the flag,
the error names `Middle`, as in the example above. With a `--safe` middle
over a leaf that has a postulate, the error names `Leaf`. That is
`blame`: the module rejected is the `--safe` one whose direct import lacks
the flag. A chain that is `--safe` throughout, a chain with no `--safe`
module, and a top without the flag over a `--safe` middle are all
accepted. Pinned Agda 2.8.0 gives the same five answers and names the
same imports. This is a conformance test on five graphs, not a refinement
proof about `options.ml` or `check.ml`.
