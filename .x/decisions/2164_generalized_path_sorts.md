# Check the sorts of generalized points and homogeneous paths

[Cubical Mini](https://github.com/cmcmA20/cubical-mini/blob/fba95bc9622375fa5920851f13e7492f1adaf36e/src/Foundations/Base.agda#L21-L52)
declares points of a variable type and paths between those points.
The names create fresh metas during generalization. Agda 2.8.0 checks
for [open sort metas](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Generalize.hs#L333-L351)
before issuing `CantGeneralizeOverSorts`.

Recognize the result of a checked telescope when it names its last
binder of type `Set ℓ`. Also recognize a fully applied `PATH` builtin
whose level, carrier and endpoints are variables. Match the builtin by
identity to handle renaming. Allow three written identifiers to account
for an infix path. Leave the ordinary metavariable and path boundary
checks in place. A bare underscore still goes through the undecided
warning check.

An inferred endpoint such as `x ＝ _` remains unsupported under fatal
warnings even when Agda generalizes the endpoint. The projected
function type in `apᴾ` is a separate blocker for the full module.

[Checks and costs](../bench/history/2026_12_16_generalized_path_sorts/README.md)
