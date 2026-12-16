# Rule out absent references to warned names

Agda 2.8.0 reports `WARNING_ON_USAGE` when the name is actually used.
An open import with a selection can still expose the full qualified
module. The selection alone cannot establish that no reference occurs.

Keep up to 32 plain spellings from warning pragmas on ordinary globals
defined by their own file at top level. Require an ASCII alphanumeric
identifier of at most 64 bytes. Check the identity, the qualified name
and the absence of syntax declarations and renamings. Inspect the
owner once when finishing the file, so a later alias also counts.

Look for each spelling in the importing source, including qualified
uses and pragma bodies. If no spelling occurs, the import cannot
supply a written use. Retain the ordinary warning tables and the
original warning on import. Propagate the bounded evidence through
cached imports. If a spelling occurs, fall back to the conservative
decision and invalidate the evidence for clients. This includes
renamings in pure re-exports even when [decision 2115](2115_usage_warning_reexports.md)
allows the re-export itself.

Mixed notation, nested declarations, unknown targets and overflow of
the bounded set retain the prior refusal. A spelling even in a comment
can still result in a conservative refusal. Resolving every usage site
remains open. Charge the source bytes before each scan.

[Verification and costs](../bench/history/2026_12_16_usage_spellings/README.md)
