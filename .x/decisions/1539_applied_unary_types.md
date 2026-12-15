# Admit applied aliases of unary native types

The unary native signature check accepted a builtin datatype or a named
nullary alias. It refused `Ty Nat → Ty Nat` with `Ty A = A`, and
`Unary Nat Nat` with `Unary A B = A → B`. Both types check in Agda.

Expose the function type through the checked reference reduction. Open
the codomain with a fresh rigid variable and use its captured type
arguments. The ABI still needs an explicit relevant natural argument and
a builtin scalar result. An applied opaque signature stays opaque, an
implicit argument remains implicit, and an input-dependent codomain keeps
its rigid argument.

The Pi and its domain share one 1,024-step reduction. Opening the codomain
gets a separate 1,024-step reduction, as reducing a named codomain did
previously. The checked session recovers its fuel and depth after each
read. A nominal signature with a 750-step domain and codomain still
compiles, and an applied 2,048-step alias reports resource exhaustion.

Agda 2.8.0 checks the numeric results 1, 3 and 8 by reflexivity for
inputs 0, 2 and 7. The JIT and linked AOT agree for both applied forms.
The regression also covers a Boolean result for the applied whole
signature, the portable evaluator, and object emission. Point-free
applications of a whole signature still need the eraser to expose
their argument telescope.
