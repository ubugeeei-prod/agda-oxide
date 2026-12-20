# 2985. Complete ordinary opaque record retries within the unfolding scope

The bounded pending-field probe can retain a closed record for a
later pass. In a non-cubical opaque block a later pass may already
have lost permission to unfold a required definition. Use full
pending readback while those definitions are available. Outside a
block keep the previous bounded probe. Preserve the existing
cubical condition, rewriting and operand capture paths.

The field-list model proves that the bounded test retains every
pending case. It allows false positives at the cutoff. Four-mode
tests distinguish pending, solved and closed fields across the
1,024-visit boundary. Can the full scan in opaque blocks be
avoided without carrying their unfolding permissions forward? See the
[measurements](../bench/history/2026_12_21_opaque_retries/README.md).
