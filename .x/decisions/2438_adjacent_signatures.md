# Seal adjacent nonterminating signatures

Club's Term.Parse declares three parsers together followed immediately
by an argument parser with a different type. All signatures precede
the first clause. Agda 2.8.0 treats these as one implicit mutual group
for NON_TERMINATING. Even a sibling with a constant body cannot reduce
in conversion.

Extend [1258](1258_shared_signature.md) to a contiguous run of signatures.
Check each normally and collect name tokens in reverse declaration order.
Require the first clause to name a member and the pending list to match
the entire run. Seal every member before checking bodies. The scan and
token storage are linear in the declaration count and names. Safe mode,
explicit mutual blocks and mixed groups retain the existing restrictions.

The native suite checks rejected bodies, holes, missing definitions,
safe mode and a later unmarked loop. Agda 2.8.0 with --double-check and
the checker accept the reduced mutual example and reject unfolding the
constant sibling. Term.Parse checks 39 definitions in all four modes.
TypeCheck still has an unresolved implicit at line 51.
See the [control measurements](../bench/history/2026_12_18_adjacent_signatures/README.md).
