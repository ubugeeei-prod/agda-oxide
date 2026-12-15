# Scanning applied paths for positivity

Compare the original `Positivity.scan` at `51eda6bee` with each variant
on that commit, using native OxCaml 5.4.0+ox on macOS arm64. The
[paired samples](samples.csv) alternate process order. Each process
uses one reference-mode session and an empty occurrence graph. Construct
the terms once. For each workload warm up 1,000 scans, run a full major
collection and measure 200,000 further scans with `Sys.time` and
`Gc.allocated_bytes`. Use `/usr/bin/time -lp` for process totals.

The terms are left-associated applications to distinct variables.
The empty tracking context skips edge storage. In the constructor case
replace variable 4 with a constructor applied to that variable. The
ordinary call has an axiom head. Step totals match on all runs.

| Term | Steps | Original bytes | Final bytes | Original median ms | Final median ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| Path primitive, constructor, six arguments | 1,200,000 | 81,600,080 | 62,400,080 | 20.750 | 19.690 |
| Ordinary two-argument call | 600,000 | 142,400,080 | 132,800,080 | 23.321 | 21.407 |
| Path primitive, variable, six arguments | 1,400,000 | 417,600,080 | 388,800,080 | 55.318 | 52.943 |

All percentages below are medians of paired relative changes.

- `prefix` peeled the final two operands and used `Core.spine4` on
  the prefix. Calling the fallback on bare heads as well as applications
  raised instructions by 4.84% over nine pairs.
- `suffix` used the view for all spines, then matched the hidden
  arguments in its residual head. Instructions rose 8.52% over seven
  pairs. Both trials kept the original allocation.
- `direct_heads` uses the prefix view and passes bare heads to the
  scanner with empty arguments. This saves 24 bytes per bare head.
  Instructions fell 5.40% and peak footprint fell 0.14% over seven
  pairs. Each workload was slower in one pair. These are scanner
  measurements. They do not estimate overall type-checking speed.

The [decision](../../../decisions/1707_path_application_view.md)
records the separate checks with tracked variables and limited fuel.
