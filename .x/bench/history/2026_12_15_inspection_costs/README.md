# Pricing inspection shortcuts

Compare work through the installation of meta 68856 in the Cubical
Woset Simulation prefix. The [earlier census](../2026_12_15_conversion_retries/README.md#follow-up-on-stuck-applications)
saw 230 matches in 108,460 attempts to prove reflexivity of the
arguments of stuck calls. This time retain the test, sample less
often after costly failures and start every inspection fresh.

## Spine sampling

The [runs](sampling.csv) use the same prefix with both private
EvalJIT hooks off. The first four samples alternate original (o)
and adaptive (s) in ABBA order. Arithmetic means follow.

| Metric | Original | Adaptive | Change |
| --- | ---: | ---: | ---: |
| Steps | 94,675,962 | 92,837,271 | −1.94% |
| Retired instructions | 175,388,057,211 | 175,170,418,797 | −0.12% |
| Allocated bytes | 29,025,306,416 | 28,907,355,960 | −0.41% |
| Peak RSS bytes | 464,314,368 | 465,330,176 | +0.22% |

The installation is an intentional interruption (exit 3), with
64,459 solutions, 68,888 metas and 32 pending entries at origin 11459.
The full root is still open. One separate pair (sy0, sy1) checked
all 141 definitions of [LogRel Symmetry](../2026_12_15_logrel_symmetry/README.md)
with identical output. Instructions increased 0.03%, allocated bytes
rose by 531,368 and peak RSS rose 4.16% in that pair. The modest
instruction differences and process peak memory are noisy.

## Reproduction

Use disposable archives of `fc4db09c` on macOS arm64 with the pinned
OxCaml 5.4.0+ox. Keep the frontend and the private measurement driver
fixed. Follow the [common setup](../2026_12_15_conversion_retries/README.md#reproduction)
including its five patches and then apply that directory's
`checkpoint.patch`. This is the original control. Add
[sampling.patch](sampling.patch) for the adaptive version. The patch
applies the evaluator change around the earlier private driver fields.
Rebuild the release executable in each archive.

Use the same command as the control there with `CUT=64459 TRIAL=off`
and **100,000,000** steps. Run a fresh process per row. For the sy
rows use the pinned absolute LogRel and standard library roots from
the main workspace, `CUT=0 TRIAL=off`, native mode, one worker and
the Symmetry command linked above. Instructions and peak resident
bytes use `/usr/bin/time -lp`. Allocated bytes are the driver's last
`stats` field. Completed roots leave the step and install fields blank.
