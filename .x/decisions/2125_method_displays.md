# Validate forwarded methods and distinguish pattern declarations

Confirm that the left-hand side of a method display names a local
record member. The right-hand side must refer to a distinct copy of
that member. For methods, verify both the recorded origin and the
unapplied forwarding body. Restrict accepted displays to an original
head and its copy, with the same variables in the same order. This
prevents recursive displays through an ordinary opening.

Agda 2.8.0 and all four modes agreed on one valid mixfix method
display and four invalid forms involving recursion, scope or a lost
variable. This admits Composition and Duality in Cubical Mini.

Attribute and directive checks use parsed positions. A pattern synonym
is not a record directive. A clause without a right-hand side, with
arguments including an absurd pattern, cannot raise the warning about
a body after that pattern. Under explicit selection a hidden module can
remove an implicit companion namespace without introducing a collision.
Keep the conservative refusal for explicit module renames.
Tests cover those distinctions, including an inferred erased binder
whose domain is fixed by a later parameter. An unconstrained domain
still fails.

## Inline clauses

The initial constructor guard refused the existing upstream fixture
NestedRecConstrInline at line 31. Agda's
[function checker](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Rules/Def.hs#L359-L371)
keeps the clauses of an explicitly inline function. Apply the same
exception before automatic inlining. Agda with double checking and
all four modes now check the original fixture. A non-inline function
returning the same marked non-eta constructor still needs translation
and is refused. How can the full translation preserve the equations
of a non-eta constructor?

See the [package runs](../bench/history/2026_12_16_forwarded_methods/README.md).
