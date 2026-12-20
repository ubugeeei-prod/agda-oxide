# 3089. Preserve the completed prefix in editor checkpoints

At `e149fdcf9`, editing the do-block example
`ch16_syntactic_sugar/ex06_doblock_without_binds.agda` left 9,999,950
steps on resume and 9,999,948 from the start. The same deterministic
edit failed the checkpoint comparison in CI on x64 and arm64.

The completed global and meta boundaries describe the declaration
prefix. Resetting them in a fork changed how a solved meta was quoted
after the edit. Copy both scalar bounds from the parent, even when
subsequent entries have already been allocated. Keep evaluation scratch
and mutable caches private. Do not infer the prefix from the current
array lengths.

All five checkpoint cases pass locally with the original comparison,
including exact remaining fuel after every edit. The kernel regression
forks a partial prefix and advances only the child. Can the other
long-lived scope fields be grouped separately from conversion scratch?
