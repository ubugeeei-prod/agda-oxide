# Keep a constructor ambiguous until its let use determines the type

In Graded.Heap.Typed.Reduction a local binding applies an overloaded
constructor to a function application. Inspecting the result of that
application to choose a constructor would accept ambiguous programs.

Keep three controls for `let z = leaf (f zero true) in use z`. A use
requiring Left accepts the term. A use requiring Right reports the
Nat versus Bool mismatch in the argument. A polymorphic use leaves
the choice ambiguous even though only one constructor accepts Nat.

Upstream Agda with `--safe --double-check` and the reference evaluator
agreed on all three programs. The release suite passed 96 head cases
and the erasure and irrelevance differential checks. Which local
constraint in the heap proof should settle the type?
