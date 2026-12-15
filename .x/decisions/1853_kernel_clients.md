# Use the kernel modules directly in scalar, JIT, AOT and benchmark code

Use Term for syntax, values, globals and checked integer operations.
The developer benchmarks also use Eval for evaluation and Unify for
solving equations. Keep Core available to external clients. Replacing the
new qualifiers with Core reproduces the eight original source files byte
for byte. No local aliases or new opens are needed.

Only natural lowering needs Term directly among the AOT libraries. Drop
the unused kernel dependency from lower_entry, lower_bool and lower.
Declare the individual libraries at the remaining Dune call sites.

All 217 targeted tests passed before and after the change, including the
AOT snapshots, JIT checks and developer benchmark tests. The logs matched.

## Native comparison

Compare the new qualifications with `60a6b1490` on macOS arm64 using
the pinned OxCaml 5.4.0-ox9 dev build. Run eight alternating pairs with
the original first on odd pairs. Use the bench executable's jit-trial
command for the first five workloads and bench-agda with one warmup
and one measured run for each solver. Keep each workload's result checks.
Every pair matched on allocation, live words and evaluator counters where
reported. Both solver checksums were 1,024. Each field trial recorded
100,000 projection hits.

Bytes cover the measured loop on either build. Changes are median paired
differences. Elapsed time covers the workload. Retired instructions and
peak footprint cover the entire process via macOS `/usr/bin/time -l`.

| Workload | Iterations | Bytes | Elapsed | Instructions | Peak |
| --- | ---: | ---: | ---: | ---: | ---: |
| `scalar-batch` | 20,000 | 16,960,080 | +3.86% | +0.13% | +0.25% |
| `nat-offsets` | 3,000 | 8,640,080 | +1.83% | −0.26% | +0.06% |
| `vector-head` | 30,000 | 2,160,080 | −1.74% | +0.34% | +0.35% |
| `head-native` | 100,000 | 7,200,128 | −2.57% | −0.24% | +0.14% |
| `field-projection` | 100,000 | 12,000,080 | +6.78% | +0.12% | +0.13% |
| `agda_solve_32` | 1,024 | 4,046,960 | +1.49% | +0.04% | +0.05% |
| `agda_solve_reverse_32` | 1,024 | 4,046,960 | −2.08% | −0.09% | +0.05% |

The field trial had the largest time increase. These short samples on a
shared machine do not establish a speedup.
