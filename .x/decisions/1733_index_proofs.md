# Separate UTF-16 column proofs from line indexing

Model byte and UTF-16 offsets, malformed bytes, surrogate pairs and
printable runs in index_columns. Keep line endings, line tables and binary
search in index.

The original 731-line proof now occupies 2 installed files, each at most 535
lines. The original declaration blocks are unchanged. Explicit public
imports retain the proof interface. The native implementation is unchanged.

The 15 native cases, Dune install target and import audit passed. Each proof
passed upstream Agda with `--safe --without-K --double-check` and ag2o in
reference, cached, native and projection modes.
