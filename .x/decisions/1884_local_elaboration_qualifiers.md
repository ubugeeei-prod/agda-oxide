# Local elaboration qualifiers

Use function-local aliases for repeated references in builtin binding, module
application, declaration checking, metaprograms, and module warnings. Each
binding names the source module where the caller uses it. The scope interface
uses `InferenceIds` for the set in its private view. Its existing `.mli`
preserves the public type identity and hides the alias.

The elaboration test alias passes on the pinned OxCaml switch. All 34
reflection fixtures produce identical exit codes, output, and diagnostics in
the reference, cached, native, and projection evaluators. The
[paired CLI measurements](../bench/history/2026_12_15_local_elaboration_qualifiers/README.md)
record instruction counts and peak memory for equal work.
