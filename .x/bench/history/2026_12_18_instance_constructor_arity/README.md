# Rule out instance carriers that need too many constructor fields

Release A (f61cc490e) and B (the [change](../../../decisions/2538_instance_constructor_arity.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0150 and 0.9625 seconds
of user CPU. Maximum resident sizes were 200245248 and 200310784
bytes respectively. Other checks ran concurrently.
