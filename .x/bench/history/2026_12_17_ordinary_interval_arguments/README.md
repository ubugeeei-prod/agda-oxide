# Ordinary interval arguments in a dependent record

[Decision 2378](../../../decisions/2378_ordinary_interval_arguments.md)
restores Cubical.HITs.Join.Properties on f92da774dd687f717fd0db4e095768e1b73c7a8f.
The [four fresh processes](integration.tsv) checked the original 120 definitions
within the default limits. The parent exceeded the depth bound. Agda 2.8.0
accepted the identical file from a separate archive using
`--no-default-libraries`. This root was already in the cumulative inventory.

The [controls](controls.tsv) use ABBA order on a shared Apple M5 Pro.
Build with the pinned OxCaml release profile. Run each from the Cubical
root with `ag2o check --jobs 1 --include . --diagnostics compact FILE` under
`/usr/bin/time -lp`, adding `--eval-mode MODE` for the four integration runs.
The parent 01de7e085 (red20a) and candidate (pick20a) have identical output
on both controls. Relative changes of the means were as follows.

| Root | Wall | User | Peak RSS | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| HITs.Join.Base | −4.25% | −0.50% | +4.34% | +0.22% |
| HITs.Torus.Base | −5.22% | −1.09% | +1.33% | −0.15% |

Both memory measurements increased. Two processes per build on a busy
host are insufficient for a throughput claim.
