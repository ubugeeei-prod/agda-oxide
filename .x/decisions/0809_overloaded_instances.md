# Use the known record in an overloaded instance projection

When several records export the same field, the first visible argument
selects its record. If that projection came from `open R {{...}}`, normal
application would insert a new instance and then pass the supplied record
to the field result. In agda2hs this made `neg-inv lawb (f x)` fail as a
non-function in `Haskell.Law.Num.Def`.

Follow the known principal argument rule in Agda 2.8.0
(`Agda.TypeChecking.Rules.Application.inferOrCheckProjAppToKnownPrincipalArg`).
Require the copied telescope to end its parameter prefix with an instance
domain convertible to the actual record type. Recover omitted parameters
from that type. Check written parameters against those values in order,
respecting names, hiding and erasure. Then use the existing typed postfix
operation on the record itself and check trailing arguments as usual.
Leave ordinary applications and non-overloaded instance search alone.

Agda 2.8.0 with double checking and agx accept prefix and postfix reads
even when an instance parameter is available only through the record.
Both reject a different value supplied for that parameter, an extra
instance and a non-record principal. The regression also checks reduction
by reflexivity. See the [ordinary projection control](../bench/history/2026_12_12_overloaded_instances/README.md).

Two issues remain separate. Opening a field both through an instance and
through a particular record can still leave two candidates in agx.
The agda2hs example now reaches a remaining unsolved implicit at 119:7.
