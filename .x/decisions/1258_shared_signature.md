# Seal the names of a shared NON_TERMINATING signature together

In [agda-prelude](https://github.com/UlfNorell/agda-prelude/blob/4230566d3ae229b6a00258587651ac7bfd38d088/src/Text/Parse.agda#L92)
the mutually recursive parsers `many` and `many₁` share one signature
under `NON_TERMINATING`. Agda combines termination directives for a
group in [combineTerminationChecks](../fixtures/git/agda/src/full/Agda/Syntax/Concrete/Definitions.hs#L107).
Even when both bodies are constant, neither application unfolds in
conversion.

Extend the [standalone rule](0938_non_terminating_functions.md) to
multiple names written on one signature. Keep the existing checks for
safe mode, transparent scope and an empty group. Require the first
prefix clause to name one of these functions. After ordinary signature
elaboration, compare the pending name tokens in source order with the
entire declaration. Withhold every function before checking any body.
Each checked tree remains available for execution through the existing
seal. No checking scope, including explicit unfolding, can disclose it.

At group completion reject a mix of marked and unmarked definitions
before disclosing any trees. This excludes local helpers and intervening
signatures. The check takes one pass over groups with multiple members.
Termination checking still visits ordinary groups. Missing clauses,
incomplete patterns, ill-typed bodies and unresolved holes still fail.

Separate signatures, explicit mutual blocks and `TERMINATING` remain
outside this rule. The scalar backend still requires callees before
callers. The runtime example uses that order.

[Package result, differential cases and costs](../bench/history/2026_12_14_shared_signature/README.md)
