# Infer the complete type of irrelevant evidence

At `0fd54d9f`, the underscore at `Data.Rational.Properties:258:48`
has type `Coprime n d`, a function with a hidden first argument.
Inserting a lambda first left an erased `λ {k} → ?m k`. The
[existing evidence rule](0253_reuse_checked_irrelevant_evidence.md)
only assigns a goal at the head of the erased argument.

For an underscore in an irrelevant position, create a typed goal for
the whole expected type before inserting hidden binders. Keep the
ordinary checks on scope, type and quantity. Written evidence still
goes through ordinary argument checking, including the
[hidden argument check](0760_checked_hidden_witness.md).

Agda 2.8.0 with `--double-check` and agx accept a reduced example
when a stuck call supplies the proof. Both reject two missing proofs
and a proof at the wrong index. The standard library check reaches
a different failure in binary composition on line 965. This change
alone does not complete the module.
