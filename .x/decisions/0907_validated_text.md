# Return the valid UTF-8 prefix to Text

Text.of_string decoded every scalar to report the first invalid offset.
The [existing validator](../bench/history/2026_12_12_utf8_rescan/README.md)
already skips ASCII words and checks non-ASCII sequences using the same
decoder. Its Boolean result discarded the failure location.

Expose Utf8.valid_prefix_length, the length in bytes of the longest
valid UTF-8 prefix. The cursor starts at a scalar boundary and advances
only over verified ASCII or a complete canonical scalar. For a malformed
sequence it therefore points to the failing lead byte. Return the input
length at the end. Keep the strict zero allocation contract and derive
Utf8.valid by comparing this result with the length. Text.of_string can
now keep the input or raise Invalid_utf8 at the exact byte in one pass.
Text.of_bytes still copies its mutable input. The existing prefix_length
operation only adjusts a cut in already valid text.

Compare offsets with the standard decoder for every byte at 65 alignments
after mixed text, including stray continuations and truncated sequences.
The [measurements](../bench/history/2026_12_13_validated_text/README.md)
show lower Text.of_string times across all four module files and unchanged
allocation. The Boolean validator has some small regressions. Whether
specializing its result for short malformed inputs pays for the extra
code remains open. No whole-checker speedup is inferred.
