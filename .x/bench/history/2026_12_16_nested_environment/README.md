# Nested environments in System T

[Decision 2114](../../../decisions/2114_nested_environment.md) covers
the change. Use [the TypeTopology pin](../../../decisions/1930_type_topology_substitution.md)
with `root` set to its source directory. On macOS with OxCaml 5.4.0+ox
the base executable at d8e6c61c has SHA-256 prefix `ec38f153ec0a`
and the candidate at b684b91f has prefix `c015ca114a38`.

## Original files

Run each file under `EffectfulForcing/Internal/` using
`check --jobs 1 --diagnostics compact --eval-mode "$mode" --include "$root"`
and the absolute path to its `.lagda` file. The reference base fails at
`SystemT.lagda:166:30` while checking the lambda case of preservation.
Agda 2.8.0 accepts all twelve files. Ag2O checks all twelve with default
limits in reference, cached, native and projection modes. The table
gives the reference measurements.

| File | Definitions | Wall s | User s | Maximum RSS bytes |
| --- | ---: | ---: | ---: | ---: |
| AnotherCorrectnessProof | 40 | 0.93 | 0.89 | 106496000 |
| Correctness | 85 | 1.03 | 1.00 | 124878848 |
| Degrees | 5 | 1.08 | 0.98 | 104579072 |
| External | 23 | 1.07 | 0.99 | 105381888 |
| FurtherThoughts | 20 | 1.03 | 1.00 | 120258560 |
| Internal | 30 | 1.35 | 1.04 | 104841216 |
| InternalModCont | 122 | 1.05 | 1.02 | 123060224 |
| InternalModUniCont | 152 | 1.05 | 1.03 | 125747200 |
| PaperIndex | 220 | 1.14 | 1.10 | 127746048 |
| Subst | 155 | 1.72 | 1.14 | 117374976 |
| SystemT | 46 | 2.86 | 0.99 | 104120320 |
| index | 0 | 1.43 | 1.32 | 126615552 |

## Equal-output control

Copy SystemT to `EnvControl.lagda` outside the fixture and change the
top-level module to `EnvControl`. Add `--level-universe --exact-split` to
the file options and replace line 166 with the following clause.

```agda
preservation {Γ} (ƛ {σ = σ} {τ = τ} t) α = ap {X = 【 Γ ,, σ 】 → 〖 τ 〗} {Y = 【 Γ 】 → 〖 σ 〗 → 〖 τ 〗} (λ f xs x → f (xs ‚ x)) (preservation t α)
```

Include the control directory as a second search root. Both executables
check 46 definitions with byte-identical output. Three ABBA blocks of
[/usr/bin/time -lp samples](samples.tsv) show median wall time of
0.84 s before and 0.82 s after. User time went from 0.815 s to 0.800 s,
maximum RSS from 104,382,464 to 104,226,816 bytes and retired instructions
from 6,796,314,944 to 6,781,949,640. The timings under concurrent load
establish no speedup.

## Diagnostic difference

Ag2O reports `CoverageNoExactSplit` on `rank` at `Degrees.lagda:56:1`
in each mode. The upstream acceptance run reported no such warning.
For a separate control, copy Degrees to `DegreeControl.lagda`, rename
its module accordingly, add the same two options and change only the
SystemT import to EnvControl. Both executables check five definitions
with identical output including the warning. This diagnostic difference
predates the change to lambda checking and remains open.
