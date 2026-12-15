# Obsolete constructor builtins

[Decision 1246](../../../decisions/1246_old_builtins.md) · [All checked paths](current.txt)

The [previous inventory](../2026_12_14_local_synonyms/current.txt)
included three files from [Agda From Nothing](https://github.com/scott-fleischman/agda-from-nothing/tree/dab66f9bd77fc6af388744cdcd5ab12ff28896b9/Solutions).
Three more pass, bringing the project to 6 of 7 and the 47 additional
projects to **2,902 of 9,424** (30.79%). The remaining file,
`HelloWorld.agda`, requests `--no-termination-check` and still fails.

Run each file separately with `ROOT=.x/fixtures/git/from_nothing/Solutions`
and `ag2o check --jobs 1 --eval-mode MODE --diagnostics compact --include "$ROOT" "$ROOT/FILE"`.
Reference, cached, native and projection produced identical output and
diagnostics for the six files below. In a fresh copy of the sources
Agda 2.8.0 accepted each with `agda --no-libraries -i . --double-check --ignore-interfaces FILE`.

| File | Definitions | Change |
| --- | ---: | --- |
| 01-Boolean.agda | 41 | Previously checked |
| 02-Natural.agda | 73 | OldBuiltin at 38:1 |
| 03-Equality.agda | 7 | OldBuiltin at 8:1 |
| 04-Logic.agda | 44 | Previously checked |
| 05-List.agda | 27 | Previously checked |
| Everything.agda | 0 | Imports 01, 02 and 04 |

The new [upstream case](../../../fixtures/upstream_accepted.tsv)
requires warnings at 8:1 and 9:1 in `BuiltinSucWarning.agda`.
All 217 upstream acceptance cases passed locally.

## Differential checks

For each of REFL, ZERO, SUC, NIL and CONS, run a safe module
declaring `data T : Set where` with one constructor `c : T`,
followed by `{-# BUILTIN NAME c #-}`. Use the default warnings,
`-WnoOldBuiltin`, `-Werror`, an unbound name in place of `c`,
then a duplicated pragma with the default warnings.
All four modes agreed with Agda on 15 acceptances and 10 rejections.
The [regression tests](../../../../agda-oxide/semantics/elab/declarations/pragmas_test.ml)
also check that a pragma naming the wrong constructor cannot replace
the existing binding or introduce a natural literal without NATURAL.
