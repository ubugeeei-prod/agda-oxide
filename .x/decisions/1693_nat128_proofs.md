# Separate bounded digit and register proofs

Keep the division model, limb representation, byte instantiation and
register consumption in nat128_limbs. Subtraction, addition and scaling
reuse them through the original module names in nat128.

The original 1,133-line proof now occupies 2 installed files, each at most
582 lines. The original declaration blocks are unchanged. Explicit public
imports retain the proof interface. The native implementation is unchanged.

The 5 native cases, Dune install target and import audit passed. Each proof
passed upstream Agda with `--safe --without-K --double-check` and ag2o in
reference, cached, native and projection modes.
