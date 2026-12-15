# Separate constraint labels from graph proofs

Keep comparison weights, collection order and label composition in
size_solver_labels. Graph insertion, closure and the negative loop criterion
continue to use that label model.

The original 734-line proof now occupies 2 installed files, each at most 504
lines. The original declaration blocks are unchanged. Explicit public
imports retain the proof interface. The native implementation is unchanged.

The 30 native cases, Dune install target and import audit passed. Each proof
passed upstream Agda with `--safe --without-K --double-check` and ag2o in
reference, cached, native and projection modes.
