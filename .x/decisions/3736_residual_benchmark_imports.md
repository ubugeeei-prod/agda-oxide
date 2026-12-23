# Follow the extracted residual modules in the accounting probes

The full workspace build at 6a327242b found two historical executables
still looking up Residual through Admission and Sample through Residual.
Use Eval_jit's direct exports for both. Keep the workloads and the original
measurements unchanged.

Both native executables built. At stride 256 sample_cost checked all
33,554,432 inputs and reported 131,072 probes. For four ordered slots
dispatch_cost reported 950,272 visits in both collectors. The per-slot
and group CSV rows matched byte for byte. These checks exercise accounting,
without establishing a new timing comparison.
