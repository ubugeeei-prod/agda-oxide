# Filter reflection traces by module verbosity

Interpret the module's `-v` and `--verbose` settings for `debugPrint`.
This lets tactic authors select one namespace without flooding diagnostics.
The reference is the pinned Agda source under `src/full/Agda`, in
`Interaction/Options/Base.hs`, `TypeChecking/Monad/Debug.hs` and
`TypeChecking/Unquote.hs`.

Split keys at dots and colons, dropping empty components. Look up the
longest complete prefix. A later setting replaces an identical key.
The threshold is inclusive and defaults to one. Parse levels as 64-bit
integers and reject malformed settings. Refuse arguments over 1,024 bytes
or a 65th distinct key to bound the table and lookup work.

Expose messages through `Check.debug_messages`. Charge a 64 KiB budget
including 256 bytes per message. Bound rendering to a single line with
4,096 bytes and 1,024 parts per message and mark truncation. A successful
root check prints messages to stderr before warnings. Keep JSON diagnostics
and cached imports free of these traces. Internal Agda checker traces
remain outside this interface.

The [oracle and cost comparison](../bench/history/2026_12_14_reflection_verbosity/README.md)
cover ordering, invalid levels and disabled messages. The three mutations
were all detected. Whether to expose import traces independently of cache
hits remains open.
