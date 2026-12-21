# 3187. Share inferred constructor arguments across alias uses

When inferring a constructor alias without a signature, insert
its remaining leading implicit arguments once at the binding.
Otherwise two occurrences can choose incompatible indices, or
the first occurrence can leave a hole that a later one should
determine. The same problem occurs for private top-level aliases.
Keep the telescope of an ordinary function alias. A signature
can still request an explicitly polymorphic constructor alias.

How should the later literal split in Inequality use its hidden
index when the first visible pattern cannot determine it? See the
[measurements](../bench/history/2026_12_21_constructor_alias_inference/README.md).
