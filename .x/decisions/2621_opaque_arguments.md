# Normalize the type of an opaque macro argument

A solved implicit natural can lose its constructor syntax. When a macro
takes a Term argument, finish checking the entire quotation and give
the interpreter its existing opaque stand-in if the number is ambiguous.
Keep rejecting direct quoteTerm and attempts to inspect the stand-in.
Later unresolved holes in the argument still block the operation.

Under withNormalisation, inferType first unquotes and checks the term.
Test the inferred type itself for opaque values before reflecting its
normal form. This lets a tactic ask about a checked proof's type even
when its argument syntax is unavailable. Plain inferType still needs
the original syntax.

Agda 2.8.0 and the native tests agree on a normalized index of one
and reject two. A separate test rejects an attempt to expose the
unavailable term. The [Prelude replay](../bench/history/2026_12_19_opaque_arguments/README.md)
advances Numeric.Nat.Prime to another tactic inside a negation.
How should the interpreter expose that goal's projection name?
