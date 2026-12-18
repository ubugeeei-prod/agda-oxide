# Resolve constructor operands after an equality argument

When a section is the motive for transport, overloaded constructors
inside it may still be waiting for the relation's carrier. If checking
a builtin equality solves metas and another operand follows, give
pending constructors one pass through the usual resolver before
checking that operand. Keep unresolved choices pending.

At ae8c02908 the second Π in the section on line 52 of the pinned
NonCumulative.Ascribed.Completeness.Pi left a meta unsolved. Qualifying
that occurrence as D.Π in a scratch copy made the problem disappear.
With this change the original module checks all 377 definitions.

The smaller test exercises both the inferred index and a conflicting
index. Agda 2.8.0 with double checking agrees on both outcomes. The
pinned module distinguishes the builds. Expression, head, elaboration
and differential tests passed.

See the [control measurements](../bench/history/2026_12_18_equality_constructor_operands/README.md).
