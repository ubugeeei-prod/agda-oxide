# Infer binary operations from mapped pair fields

The binary wrapper leaves two constraints. In the first, both fields
of the packed argument already occur in the surrounding telescope.
Guessing which occurrence to use would lose information. In the second,
the fields are images of two projections of a fresh variable outside
that telescope.

On a stuck equation, require the complete preceding context and a
rigid binary head applied to the two images in order. Check each image
by conversion. Abstract both together and use ordinary assignment on
the packed argument with fresh leaves. The inverse checks the nested
eta constructors and empty tail, and the original equations still
have to convert. Bound the projection chain on the mapping function
at eight. Leave rewriting and operand capture alone.

Agda 2.8.0 with double checking accepted both a local function and
one selected through two projections. Release A left both unsolved.
Release B checks both in all four modes. Changing the order in the
result or in the supplied proof failed in Agda and in all four modes
on three negative probes. The focused tests passed 427 unification
and 231 expression cases. Both Equality tactic roots passed. The
incremental check passed 9,328 tests and 477 safe specifications.

Can this extend to longer vectors without increasing the search
space for dependent pairs? Keep the package count unchanged here.

See the [control measurements](../bench/history/2026_12_23_mapped_pair_fields/README.md).
