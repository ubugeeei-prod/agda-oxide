# 2963. Keep completed calls in specialized module signatures

A complete module application can repeat the same large computed
index in many signatures. Use let readback for that member type
when the section is nonempty and fully bound and inference is unique.
This keeps references to completed definitions where safe. Preserve
signature readback for remaining parameters, deferred local types,
shadowing, restricted faces and line reads.

Test all four modes on an expanding tree, a wrong index, an unknown
name and an unsolved argument. A small step budget must still fail
as a resource limit. Can the same sharing be preserved when closing
a clause over its original section? See the
[measurements](../bench/history/2026_12_21_applied_members/README.md).
