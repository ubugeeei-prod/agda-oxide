# Check deferred record comparisons before a local solve

A trace of `Categories.Diagram.End.Parameterized` showed that the same
record builder can appear both before and after solving local metas.
Protect the fallback path before extending inspection to the former.

Use the same two-field record fixture as the call tests. The first
argument is a large rigid tree and the fifth determines both fields.
At depth four or with little fuel left, both images must be forced
whether they agree or disagree. Different final arguments must also
fail at depth three. Check the depth, argument nesting and postponed
equations on return.

The native unification suite passes 460 cases on `01e897e98` with
these tests, including all four evaluation modes. Can the matching
shallow case finish without forcing either record?
