# 2975. Check for group references before inlining continuations

Expanding a nested inline continuation can duplicate the argument
at every level before termination checking sees any calls. For an
earlier inline definition with a final lambda, use the existing bounded
reference scan over both the actual body and the branch environment.
Only omit expansion when the scan proves that the recursive group
is unreachable and the local bindings cannot call it.

Fall back to the original walk on incomplete evidence, instance
references in the term, active rewriting, capture or restricted
faces. Keep the negative cases through both the body and a local
binding. Can the same cost be avoided for continuations where an
instance argument is known to reference an earlier definition? See the
[measurements](../bench/history/2026_12_21_earlier_continuations/README.md).
