# Build only the native test targets for x test

The native tests' declared Dune dependencies build the executables and
generated data they use. A pinned dev-profile checkout ran 5,254 test
processes with `@runtest`. Adding `@all` to the populated test cache ran
401 build-only processes, including standalone benchmarks, and no extra
test processes. That invocation took 10.37 seconds. With both targets
warm, `@runtest` and `@all @runtest` took 3.40 and 3.63 seconds respectively.

Use `@runtest` for `x test`. The workspace build and full check keep
their existing targets. The removal saves build-only work on a cold
checkout. Separate profiling located the multi-minute delay inside
native tests that link and execute host programs.
