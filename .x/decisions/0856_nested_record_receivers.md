# Supply a record receiver to nested module parameters

In `Data.Fin.Substitution.Lemmas` at standard library revision `2a5a0dec0`,
opening `TermSubst termSubst` already provides the record receiver of its
nested module `Lifted`. At 488:31 agx still expected a TermSubst for
`lift₁`. It had specialized the nested definitions while retaining the
original parameter types for applying the nested module itself.

Ordinary modules identify their enclosing sections in the parameter
telescope. Record modules can instead derive parameters from projections.
When there is no telescope but there are submodules, look up the already
registered section path of the module's identity. The existing path check
specializes only descendant telescopes, using the checked arguments and
retaining each descendant's own parameters. Re-exported modules with
unrelated section paths stay independent.

Agda 2.8.0 and agx agree on opening a nested module in a later record
field and reducing its definitions. They reject a missing receiver,
repeating the receiver, a false result equality and a Boolean where the
receiver's type field specifies naturals. The safe proof in
`applied_modules.agda` checks the dependent result for any record value.
Both agx and upstream Agda with `--safe --double-check` verified it.

With the index descent change from decision 0851, all three roots
previously stopped at 488:31. Upstream Agda and agx now accept
`Data.Fin.Substitution.Lemmas`, `List` and `Example` (999, 110 and 131
definitions in agx). Combined corpus checks remain separate.

[Receiver specialization costs](../bench/history/2026_12_12_nested_record_receivers/README.md)
