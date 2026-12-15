# 1687. Separate warning names and Boolean option defaults

Keep the public `warnings.mli` and `options.mli` unchanged. Both source
files now include a small, independent responsibility at the point where
its types become necessary.

- `warnings_names` owns the 157 names, numeric indices, spellings,
  enumeration order and reverse lookup. `Warnings` still owns warning
  sets, reporting and the policy for enabling and promoting warnings.
- `options_flags` owns the Boolean pragma constructors, switch spellings,
  order and defaults. `Options` still owns explicit assignments, any
  implications between flags, diagnostic settings and import checks.

Reassembling the implementation bodies without the new includes and
restoring the position of the report type reproduces the originals
modulo whitespace. Remove the migration allowances for `warnings.ml`
and `options.ml`. The longest new source is 657 lines.

## Checks

All 21 named cases passed, including the option import differential.
The original test executables register the warning round-trip and
default-flag cases in order. The `AGX_OPTIONS_DUMP` generator stays
in its original file. The [benchmark](../bench/history/2026_12_15_warnings_flags/README.md)
compares the two public interfaces with equal outputs and allocations.

Move the flag precedence lemmas to `options_flags.agda` and re-export
them. `warnings_names.agda` proves that a round-tripping spelling
function is injective. The native catalogue test checks its premise for
all 157 warning names. This separates the specification lemma from
executable evidence. Install both original specifications and both new
siblings. Agda 2.8.0 checked all four with `--safe --without-K` and ignored
interfaces. Agda Oxide checked each root in all four modes.
