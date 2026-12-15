# Replay the level join benchmark in native tests

The [x64 and arm64 verification jobs](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49457775993)
stopped during specification discovery because the level join workload
had a colocated Agda control but no module test.

The [Dune test](../bench/history/2026_12_15_level_atom_sharing/level_join_test.ml)
runs the benchmark executable for two joins in each of its three
scenarios. The executable checks the quoted result and the test checks
the scenario, iteration count, and charged steps in its output row.

The focused Dune test passed, and Agda 2.8.0 accepted the safe control
with interface caching disabled and internal double checking enabled.
