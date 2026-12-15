# 1900. Erase record parameters at the two record boundaries

Both Scope and Agda Core request `--erase-record-parameters` in their
library files. The checker used to reject this option. Plain `--erasure`
also left projection parameters relevant, so the projection could fail
to inhabit a type with an erased index.

Follow Agda 2.8.0's [record rule](../fixtures/git/agda/src/full/Agda/TypeChecking/Rules/Record.hs#L315-L361).
Under erasure, close field projections over erased parameters. For other
record declarations erase these parameters only when the record option
is enabled. This option implies erasure. Both rules include surrounding
module parameters and add the record receiver afterwards. The constructor
and the original field telescope keep their declared quantities.

The two upstream inventories now exercise the passing and failing
EraseRecordParameters fixtures. The failing use of x is rejected at
7:7 with VariableIsErased. The four evaluators also agree with Agda on
ordinary projection erasure, erased definitions, runtime field access,
and rejection of runtime references to direct and enclosing parameters.
The native record and option suites passed all 57 cases, including both
differential registrations. [Matched agda2hs runs](../bench/history/2026_12_15_record_parameter_erasure/README.md)
cover all 103 previously accepted modules.

After [the erased arrow fix](https://github.com/ubugeeei-prod/agda-oxide/commit/3f3e39e47b17ab26e8c17384002809cb425dc91d),
four Scope utilities and Agda.Core.Prelude check from the original
package roots. Scope.Core still fails to infer an implicit argument at
66:7. Agda 2.8.0 accepts Prelude with its own library dependencies.
Optional upstream double checking fails inside Haskell.Law.List at 43:1.
