# Lower unary entries with transparent datatype aliases

Both `ag2o run --nat` and `ag2o build --nat` refused a checked function
whose signature used `Word` with `Word = Nat`. The unary admission check
compared the written definition identifiers, so an alias differed from the
builtin datatype it names.

Resolve a closed named type through the checked reference evaluator before
testing its scalar layout. Each alias reduction gets at most 1,024 kernel
steps. The resulting datatype still passes the existing builtin layout and
rewrite checks. A function of an abstract type remains outside the unary
subset. This reduction happens during preparation.

Agda 2.8.0 checks reflexivity proofs for the natural and Boolean outputs.
Portable and native preparation agree, and the normal CLI checks that JIT
and linked AOT output `1,3,8` or `false,true,true` for inputs `0,2,7`.
The corresponding abstract-type identity checks as Agda and is refused by
both native commands.
