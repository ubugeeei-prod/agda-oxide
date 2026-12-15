# Keep the receiver of a re-exported record after applying its wrapper

[Local opens](1914_local_module_exports.md) already preserve the receiver
inside the wrapper. Applying the wrapper consumes its lexical arguments
and used to leave the exported record module with no parameters at all.

Pass the owning scope to the copy operation. Once the enclosing parameters
are supplied, recover the remaining telescope from the checked record
and its receiver only for projections in the declaring record module.
An unrelated module that opens a field must keep its own arity. The
existing entity copier and application checker still perform substitution
and check the receiver.

Agda 2.8.0 and all four evaluators accept the original name, a renamed
export and the fully qualified projection module. They reject a natural
number as the receiver and a second explicit receiver. In pinned graded
type theory, Definition.LogicalRelation.Properties.Quotient moves from
the module application at line 61 to an undecided equality at line 305.
It remains outside the confirmed count. See the
[copy measurements](../bench/history/2026_12_15_record_submodules/README.md).
