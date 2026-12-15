# Keep arena flags on the emitted instructions

The Cranelift bridge registered trusted memory flags in two unused bindings
before emitting arena loads and stores. The builder's instructions already
take trusted flags as inputs. Pass the flags through those instructions and
keep the helper that compiles test command streams inside the Rust test module.

The release bridge and Rust test builds report zero Rust warnings. The
Cranelift and natural runtime suites pass, and a host arena example emits
byte-identical object and CLIF output across the change. Its JIT and linked
AOT entrypoints both produce the expected values at the arena boundary and
exit 3 with empty output once the arena is exhausted.
