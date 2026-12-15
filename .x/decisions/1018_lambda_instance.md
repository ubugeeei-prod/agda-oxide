# Resolve the instance blocking a lambda binder

In Cubical.Data.Nat.Mod, the numeral in
`isOfHLevelRetractFromIso 1 QuotRemIsoΣ` determines whether the next
argument is a function. The constructor of the numeral cannot reduce
until its Number instance is available. Forcing the expected type of
the lambda therefore returns a blocked call.

Use the [existing targeted search](0879_instance_blocker.md) for
that exact relevant metavariable. Only a successful search removes
the obligation and retries the same lambda. Preserve the annotations,
continuation and remaining names. Leave unrelated instances pending.

Agda 2.8.0 with double checking and agx accept the successor index
and reject both a zero index and a missing Number instance. The
[specification](../../agda-oxide/semantics/elab/constraints/instances.agda)
checks the result by reflexivity. [Measurements](../bench/history/2026_12_13_lambda_instance/README.md)
separate checking the quotient proof from accepting the whole module.
