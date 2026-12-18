# Keep early constructor resolution local to family arguments

The [equality operand retry](2526_equality_constructor_operands.md) recovered
overloaded constructors in a transport motive. Running that retry for
every equality with a following argument also changed inference inside
the chain in `Definition.Untyped.Erased`. The proof at line 251 then
left an implicit argument to `wk1-[][]↑` open.

Keep the early pass when the residual type has the form `P x → Q y`
with both applications headed by variables and applied to variables.
This includes `subst` and the standard library's `Respects` wrapper.
The operands of transitivity still undergo ordinary settlement. This
test schedules a retry only. It proves no equality and cannot clear an
obligation by itself.

The [pinned replays](../bench/history/2026_12_19_constructor_retry/README.md)
distinguish the schedules. The smaller equality-chain and transport
tests check compatible and conflicting constructor indices. Whether
other family shapes need an early pass remains open.
