# 2273. Compare constructor applications in mixed projection heads

The prefix hole in `make suc n` contains an application. Parentheses
turn the same argument into a leaf. The mixed clause planner compared
leaves and operators but treated every application as a possible
shadowing binder and never grouped two applications.

Compare the heads and arguments in order, charging each application
node. Search both parts for shadowing before lowering a projection.
Keep sections and unrecognized patterns conservative. The regular
pattern checker still checks every selected constructor.

Agda 2.8.0 and all four evaluator modes accept the reduced example and
the dependent Box specification. All reject a changed result and a
missing subcase. A binder named after the projected field exercises
the conservative refusal. The 3,053 core, elaboration and upstream
fixture cases passed. Formatting, boundary and line audits passed.

[Measurements](../bench/history/2026_12_16_applied_copatterns/README.md)
include the remaining budget failure on the original IntMod file.
