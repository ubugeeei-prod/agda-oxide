# Compare stuck families at a singleton argument

The recursive branch of Zero-topological compares two families
in the last argument of a function stuck on a natural number.
Comparing them at a fresh i leaves the two constraints x = g i
and y = h i. The missing endpoints cannot refer to i. Here
the domain of i is a lift of the unit record.

After ordinary comparison delays one or two rigid equations
under a binder, recover the two domains from the head telescope.
Use the [singleton test](0235_eta_for_nested_singleton_records.md)
and require a closed constructor tree. An irrelevant field alone
does not supply an inhabitant. Check that both domains agree.
Replay the prefix and the two lambda applications in a trial
at that point. Only a successful comparison with no new delays
can replace the original equations. Keep the ordinary behavior
for nonvariant arguments, operand capture and rewriting.

The test retains both an observable natural-valued field and
a record without eta as negative controls. The pinned module
now reaches a separate equality comparison on line 322.

The colocated Agda proof shows pointwise equality from equality
at the unique point. It does not verify the implementation of
scope checking or rollback.

See the [control measurements](../bench/history/2026_12_21_singleton_family_argument/README.md).
