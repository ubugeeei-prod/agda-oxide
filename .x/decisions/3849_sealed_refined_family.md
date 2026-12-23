# Retain a refined argument of a sealed family

The relation in Fundamental.Nat is opaque at the point of use. Its
application contains the exact assumptions record refined by the
strictness split. The [definition rule](3845_refined_family_record.md)
previously missed this case because evaluation returns a blocked call.

During a retry, accept a function blocked on its own withheld body
when it is sealed, has no exposed clauses and has no builtin. Copy
its public application using the bounded refined inverse. Preserve
the ordinary treatment of rigid matches, open forward declarations,
calls waiting for a different definition and unsolved scrutinees.

The direct test raised `Exit` before the change. It now recovers the
same parameter in all four modes, rejects the unsealed case and
different blockers, and keeps later fields out of scope. All 61 rename
cases and 464 unifier cases passed. The incremental check passed
9,635 tests and 804 safe specifications.

See the [control measurements](../bench/history/2026_12_24_sealed_refined_family/README.md).
