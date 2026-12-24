# Accept documents without code and types exempt from the positivity check

A literate file without a code block is an empty module for Agda. The scanner
reported it as an error, because a forgotten block is a likely mistake. Three
chapters of the CS410 notes from 2014 are plain documents, and Agda accepts
them. The scanner now keeps the text as prose. Malformed delimiters and an
unclosed foreign block are still errors.

`{-# NO_POSITIVITY_CHECK #-}` before a datatype or record exempts its mutual block
from the positivity check, as `--no-positivity-check` does for a file. `--safe`
refuses the pragma. Before anything else, and inside a local block, it stays
unsupported.

The left-hand side of a rewrite rule can compare any path of projections from a
record that an earlier argument binds, also at a function type. It compared a
single field before. The comparison also accepts a function and its eta
expansion. agda-calf's rule for parallel composition needs both.

[Measurements](../bench/history/2026_12_25_flat_arguments/README.md).
