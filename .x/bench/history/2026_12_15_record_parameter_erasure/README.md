# Record parameter erasure

[Decision 1900](../../../decisions/1900_record_parameter_erasure.md)

Run the 103 originals listed in the [agda2hs manifest](../2026_12_13_package_coverage_014ef8eb/agda2hs.json)
in file order as one CLI invocation with `check --jobs 1 --diagnostics compact`.
Include the fixture's `lib/base` and `lib/containers/agda`. Both executables
were built with the workspace OxCaml dev profile on 3bc928bbb, differing
only in the options and record changes. All 12 runs exited successfully
and matched the same 103 lines of output byte for byte.

[Six alternating pairs](samples.csv) measured with macOS `/usr/bin/time -lp`
on a shared host gave mean wall time 4.375 → 3.965 s, user CPU 3.740 →
3.532 s, maximum RSS 64.78 → 58.89 MB and retired instructions
31.93 → 31.87 billion. The third pair took 0.65 s longer and retired
more instructions. The ranges overlap and scheduling varied considerably.
