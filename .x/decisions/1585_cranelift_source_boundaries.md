# Separate Cranelift command decoding, emission, and bridge tests

The root bridge owns the foreign ABI and mode dispatch. The commands module
decodes the bounded command stream into a validated program before code
generation. The codegen module emits that program. Rust unit tests use a
test-only module and preserve their registration names.

The OCaml tests separate division witnesses from builder and ABI tests.
Both suites run in one native executable and share the same linked-object
helpers. The production archive rule depends on the bridge, decoder, and
emitter. The Cargo test rule also depends on the extracted Rust tests.
The largest source file in the split is below 666 lines.
