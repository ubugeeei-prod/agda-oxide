# Record the oracle runner before toolchain setup

The [failed oracle job](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48851619768/job/150218293370)
uploaded 276 numbered logs in artifact `16558171787`. After
[command logging](1513_ci_command_logs.md), the
[successful oracle job](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49476637397/job/152310046201)
uploaded 358 numbered logs and `oracle.log` in artifact `16850131917`.
Neither archive included the runner measurements. The verification jobs
run on different machines, so their measurements cannot describe the oracle.

Reuse the verification environment step through a YAML alias immediately
after oracle checkout. This records the checked-out SHA, kernel, CPU, memory
and available CPU quota before the first toolchain mount. The existing
upload can retain this file even if setup fails before Agda starts.
Checkout failures still depend on the Actions log.

Actionlint 1.7.12 and ShellCheck passed with the four Blacksmith labels
configured. Comparing the expanded workflow confirmed that only the oracle
gained a step and its later directory creation became redundant. Local probes
with stand-ins for the Linux CPU and memory commands and Nix retained
`environment.txt` after a simulated setup failure and after oracle exits
0 and 37. Both oracle runs also retained their output in `oracle.log`.
