# Generalized function results and partial relations

Cubical Mini at `fba95bc9622375fa5920851f13e7492f1adaf36e`
supplied `src/Foundations/Equiv/Base.agda`, SHA-256
`e935adbbf0dc7d8873665f70693f8b730877c9cccf924e06e611ed3e4c0b43ec`.
Agda 2.8.0 accepted the module in a scratch package copy.

```sh
agda --no-default-libraries src/Foundations/Equiv/Base.agda +RTS -M4000M -RTS
```

Build `agda-oxide/bin/agx.exe` with Dune and pinned OxCaml 5.4.0+ox
on a shared Apple M2 Max. Each process checks imports from the original
`src` directory as `ROOT` with default limits and package flags.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode "$MODE" --include "$ROOT" "$ROOT/Foundations/$f"
```

On the sources of 7d8dbe49, line 15 stopped with
`CantGeneralizeOverSorts`. Checking the result binder moved the
failure to the transitivity instance at 131:50. Typed comparison
checked all 56 definitions, but an ambiguous reduced relation raised
an internal error while checking for flexible arguments. The same
error occurred before the change under backtracking. Reading arguments
in telescope order restored the ambiguity diagnostic.
The complete result was byte-identical in all four modes.

| Mode | Wall s | User s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: | ---: |
| Reference | 0.85 | 0.21 | 37257216 | 2166574937 |
| Cached | 0.23 | 0.22 | 37273600 | 2141892652 |
| Native | 0.22 | 0.22 | 37257216 | 2141052175 |
| Projection | 0.23 | 0.22 | 36995072 | 2144090071 |

For equal work, check `HLevel/Base.agda` in reference mode with
the result sort change in both builds, before (A) and after (B) typed
candidate comparison and the argument order fix. Run A, B, B, A in
fresh processes. All outputs were byte-identical with 60 definitions.

| Build | Wall s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: |
| A | 0.21, 0.23 | 35586048, 35373056 | 1860608462, 1856309620 |
| B | 0.22, 0.25 | 35733504, 35733504 | 2004052999, 2005086681 |

Mean instructions rose by 7.9%. The increase was also present
before changing argument order. On the same module, checking the
result binder alone cost 1873660534 and 1853998552 instructions
against 1854114921 and 1852603840 before the change.

Four fully named arrows, two open sorts and a bad implementation
agreed with Agda 2.8.0 `--no-libraries --double-check` in all four
modes. An extra `A → x` with `x : A` still fails in Ag2O even though
Agda can refine the type of the result variable. The guarded sort
check does not infer such an extra restriction on a carrier.
Three valid path relations and five invalid or ambiguous ones
included explicit evidence, reversed endpoints and backtracking.
The lint target, 70 declaration, 41 generalization, 112 instance and
136 elaboration cases and four differential suites passed.
Agda double-checked `instances_trials.agda` and Ag2O checked 181
definitions in reference mode. The proof models pointwise wrappers
and gives an ordered counterexample to exchanging the endpoints.
It assumes checked relations and does not prove the implementation.
