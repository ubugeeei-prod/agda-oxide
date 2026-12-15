# Admit aliases of a unary native signature

A checked definition with an explicit argument was refused when its whole
function type was named by an alias. The native admission check inspected
the written function type and delegated only the two datatype names to
bounded reference reduction.

Use the same reduction for a named function type. Its function value must
have a builtin scalar domain and a closed result name. The same binder,
layout and rewrite checks apply after reduction. An abstract type stays
abstract, and an implicit argument cannot enter the native unary ABI.

Agda 2.8.0 checks the natural and Boolean examples by reflexivity. With
inputs 0, 2 and 7, the checked reference, native JIT and linked AOT agree
on 2, 4 and 9 or false, true and true, respectively. The portable plan and
emitted objects are also exercised. The abstract and implicit examples
check as Agda and are refused by the native commands.

The eraser derives arity from the written type and the case tree. A
point-free definition such as `main = suc` with an aliased whole
signature also needs the eraser to see its function telescope.
