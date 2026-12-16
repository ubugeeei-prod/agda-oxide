# Check named binders and open constructor heads in Kitcat

[OneTwist](https://github.com/biocini/kitcat/blob/c8711ce5d28b88a74db32c11a3bb7d1d7b35dc37/src/Bb/OneTwist/Base.lagda.md#L71-L91)
selects the second hidden argument of `act-π` before the final fields
of a record. Its clause uses `{y = y}`. The left name selects an
argument and the right name binds a variable. These names can differ.

## Declarations between fields

The restricted prefix of a record admits a single clause with
variable arguments. In implicit or instance braces inspect the
value of a named argument. It must be a lone identifier or an
underscore. Keep the existing scope check for constructors and
pattern synonyms. The standard clause checker still checks the
label, visibility, body and all uses of the definition. No new
traversal or lookup is needed for an unnamed argument.

## Local definitions under constructor inlining

The module also imports a marked non-eta constructor from `Core.Type`.
In the [last clause](https://github.com/biocini/kitcat/blob/c8711ce5d28b88a74db32c11a3bb7d1d7b35dc37/src/Bb/OneTwist/Base.lagda.md#L119-L121),
the body of the local `y = _` is still open when the checker installs
the definition. Its use in the surrounding clause determines the value.

Agda 2.8.0 instantiates the clauses in `Agda.TypeChecking.Rules.Def`
before `Agda.TypeChecking.RecordPatterns.recordRHSToCopatterns`
inspects constructor heads. An unsolved metavariable has no visible
constructor at that point, even if a later use determines a constructor
value. Continue with ordinary checking in that case. Keep the refusal
for a solved head that we cannot classify, and report unresolved
goals at the existing check. A visible marked non-eta constructor
still triggers the [copattern translation](2130_inline_copatterns.md).

The [controls and measurements](../bench/history/2026_12_16_named_field_binders/README.md)
include both a later constructor solution and an explicit constructor.
It remains open whether additional solved metavariables can be
classified without evaluating their applications.
