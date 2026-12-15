# Split natural number proofs by operation

Keep the canonical digit representation and bounded publication rules in
natural_digits. Separate arithmetic, quotient search and word conversions
while sharing that representation. Reopen each part in Base at the same
radix so Bytes, numeral parsing and decimal output use the original names.

The original 2,065-line proof now occupies 5 installed files, each at most
614 lines. The original declaration blocks are unchanged. Explicit public
imports retain the proof interface. The native implementation is unchanged.

The 13 native cases, Dune install target and import audit passed. Each proof
passed upstream Agda with `--safe --without-K --double-check` and ag2o in
reference, cached, native and projection modes.
