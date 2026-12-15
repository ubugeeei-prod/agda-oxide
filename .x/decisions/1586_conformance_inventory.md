# Keep the pinned conformance cases beside their runner

The conformance test mixed a large table of files and expected results
with command execution, syntax checks, and shard selection. Move the
pinned file cases and their expectation type into a separate module of
the existing test executable.

The table preserves its order and every expected diagnostic and result.
The syntax inputs still follow the pinned file cases when assigning
indices to shards. The same Dune test action uses the same checker,
inputs, and eight shard invocations.

The inventory bytes are identical after removing the new introductory
comment. The focused native test and format checks passed. All 246
named cases and the eight shard summaries matched the earlier suite.
