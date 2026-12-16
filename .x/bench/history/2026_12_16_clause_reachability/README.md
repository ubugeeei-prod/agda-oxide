# Cubical clause reachability

[Decision 2240](../../../decisions/2240_clause_reachability.md)
shares the [termination scan](../2026_12_14_termination_scan/README.md)
with component discovery. In [runs.tsv](runs.tsv), `singleton` is
`8a4c036edaf2dccd54a6f53e6ba5b70f8c8329a0` and `mention` adds the
implementation in this commit. Build with OxCaml 5.4.0+ox and
`dune build --profile release agda-oxide/bin/ag2o.exe`.
The host was a shared Apple M5 Pro on macOS.

Run from Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f` using
the original library flags. Use a fresh process per row. Copy
`cubical.agda-lib` to the prefix directory. For gp54 and gp158, take
the first 54 or 158 lines of `Cubical/Algebra/Group/GroupPath.agda`
and change its module name to gp54 or gp158 respectively. Full is the
unmodified original file. Other paths are relative to
`Cubical/Data/IterativeSets/`.

```sh
/usr/bin/time -lp "$EXE" check --eval-mode reference --jobs 1 \
  --diagnostics compact --include . --include "$PREFIX" "$FILE"
```

| Prefix | SHA-256 |
| --- | --- |
| gp54 | `7230ba57f80609d31bcb6e2a004644c21283d425c559300ff227722f089387db` |
| gp158 | `c03b19399f141873533a0ab711fb3c0151a4149d23e6fcbcd209bc8b99daca05` |

The change restores the 114 definitions through `uaCompGroupEquiv`
at the default limit of 100 million steps. Agda 2.8.0 accepted that
prefix. The baseline exhausted its budget there. Both builds exhausted
the budget on the full file. Peak RSS on the incomplete full check
rose from 369 to 424 MB. Different work before exhaustion makes these
runs unsuitable for speed comparisons.

## Equal outputs

Each control printed byte-identical stdout. Compare means in ABBA order.
Wall times include unrelated builds.

| Control | Definitions | Instructions | Peak RSS | User time | Wall time |
| --- | ---: | ---: | ---: | ---: | ---: |
| gp54 | 57 | −0.83% | −1.65% | −1.36% | −1.36% |
| Sigma | 22 | −4.03% | −4.42% | −6.14% | −17.05% |
| OrderedPair | 10 | −4.28% | −5.26% | −1.61% | +9.38% |

In the [small tree case](../../../../agda-oxide/semantics/elab/datatypes/termination_group_test.ml)
with eight levels, all four modes exhausted 8,000 steps before the change
and accepted the eight definitions afterwards. Agda 2.8.0 accepted the
same program with `--no-libraries`. Both checkers accepted the recursive
call on the predecessor and rejected the call on the original argument.
