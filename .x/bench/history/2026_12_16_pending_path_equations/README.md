# Instance passes with pending path equations

On Cubical Mini `fba95bc9622375fa5920851f13e7492f1adaf36e` use
`src/Foundations/Path/Groupoid.agda`, SHA-256
`113905dac46f217f37867f55489c0b813ffb97643526912187e6db4881a2f23d`.
In a scratch copy keep the first 32 lines and rename the module
to `Gpath` in `src/Gpath.agda`, SHA-256
`f409291087a6d8764e7041ef3b19e32e1e0614c590e83c03ea959fdced1847a5`.
Agda 2.8.0 accepted both using `--no-default-libraries`. The prefix
failed at 32:38 on 1753de64. With the isolated retry it checked
10 definitions in reference, cached, native and projection modes.
The full source reached 47:63. The prefix adds no coverage.

The reduced case in `metas_checks_test.ml` changed from unsolved
to accepted. A changed endpoint, duplicate witnesses, a swapped input
and three standalone endpoint constraints remained rejected. All four
modes matched Agda `--no-libraries --double-check`. Lint, 111 meta,
115 instance and 136 elaboration cases passed alongside the level
and interval differentials.

## Equivalent work

Build `agda-oxide/bin/agx.exe` with Dune and pinned OxCaml 5.4.0+ox
on the shared Apple M2 Max. Run 1753de64 (A) and the isolated change
(B) in A, B, B, A order. In each fresh process set `ROOT` to the
package's `src` directory and pass all 64 Cubical Mini source files
in the order of the [verified list](../2026_12_16_mini_transport/current.txt).
All outputs matched byte for byte.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --eval-mode reference \
  --diagnostics compact --include "$ROOT" "$@"
```

| Build | Wall s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: |
| A | 1.57, 1.58 | 92618752, 92520448 | 14787086384, 14778241857 |
| B | 1.55, 1.54 | 91766784, 91766784 | 14649097670, 14644983029 |

Mean retired instructions fell by 0.92%. The two samples per build
are a regression check on these specific inputs.
