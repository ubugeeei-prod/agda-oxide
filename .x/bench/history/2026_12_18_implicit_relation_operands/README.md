# Check written implicit binders before specializing a relation

Release A (7804c9a91) and B (the [change](../../../decisions/2558_implicit_relation_operands.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.7775 and 0.7675 seconds
of user CPU. Maximum resident sizes were 199180288 and 199163904
bytes respectively. Other checks ran concurrently.
