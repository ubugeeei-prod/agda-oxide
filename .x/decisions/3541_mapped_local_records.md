# Retain mapped records in retractable local signatures

The proof I inside H-has-min' in `Ordinals.ArithmeticReflection`
maps both endpoints through ordinal multiplication. While checking a
nested helper with an open signature, the checker expanded both record
images to infer the type of I. A diagnostic run exceeded 1.5 GiB before
that readback returned. Keeping the applications completed this readback
in 157 steps and exposed another expensive proof, II, with solved
metavariables at both indices.

Allow let quotation for an inferred relation in a retractable clause
when both endpoints already call the same completed, unsealed function
and both images use the same eta record constructor. Keep the existing
[relation guards](3360_inferred_relation_indices.md) otherwise. This
changes how the local type is represented. It neither assigns the
endpoints nor bypasses conversion or the clause's undo trail.

Agda 2.8.0 accepts the nested helper with an inferred argument type and
rejects a proof about the other variable. For the depth-eight example
the minimum reference budget fell from 18,369 to 6,137 steps. All four
evaluators exhausted 10,000 steps before the change and checked twelve
definitions after it. They all rejected the wrong variable at depth two.
Can the second proof retain its calls through solved indices? The
package ledger is unchanged.

See the [control measurements](../bench/history/2026_12_22_mapped_local_records/README.md).
