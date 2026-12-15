# Separate static map placement and word proofs

Keep lookup soundness, collision handling and serial marks together in
static_map_placement. Give bit masks, shifts and reversible bucket mixing
their own model. Keep key admission and the global probe budget in
static_map.

The original 1,465-line proof now occupies 3 installed files, each at most
631 lines. The original declaration blocks are unchanged. Explicit public
imports retain the proof interface. The native implementation is unchanged.

The 17 native cases, Dune install target and import audit passed. Each proof
passed upstream Agda with `--safe --without-K --double-check` and ag2o in
reference, cached, native and projection modes.
