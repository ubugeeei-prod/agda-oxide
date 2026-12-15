# 1902. Keep the record module's own parameter quantities

[1900](1900_record_parameter_erasure.md) fixed field types but made
Issue4786c check incorrectly. Without a section telescope, application
of a record module infers its parameters from a member. Under plain
`--erasure`, a projection accepts erased arguments even though the module
itself still requires a runtime parameter.

Save the module telescope in this case, including for a record with only
fields. Reuse the existing section application and copy machinery. When
`--erase-record-parameters` applies, the projection can still witness the
module parameters. The record receiver remains available in either case.

Agda 2.8.0 and four Oxide evaluators reject the direct application at
7:48 and the copied module at 9:52 with VariableIsErased. They accept
a relevant argument, a declared erased parameter and the explicit option.
All 218 accepted and 391 rejected upstream fixtures passed, along with
96 native record, option and module application cases including the
differential suites. [Measurements](../bench/history/2026_12_15_record_parameter_erasure/README.md#record-section-correction)
include all 103 agda2hs modules.
