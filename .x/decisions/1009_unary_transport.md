# Move a constructor field along its type parameter

Cubical.Structures.Maybe uses the computation of transport on `just x`
at line 108. Its argument has type `S (ua e i)`. The
[identity cases](0825_constructor_transport.md) cannot move a value
along this line.

Follow Agda 2.8.0's `compData` and `defineTranspFun` for a point
constructor with a single relevant, unerased field. Require its
uninstantiated domain to be a parameter variable. Read the variable's
index before substitution and recover its universe from the instantiated
parameter telescope. The datatype may live in a higher universe.
Transport the field along that parameter at the original face and
rebuild the constructor. Share line abstraction with record projections.
Charge nested transports against the depth limit.

Keep the existing restrictions on the datatype and constructor.
A blocked field type retains its blocker. Dependent fields still need
fillers and are outside this case.

Agda 2.8.0 with `--safe --cubical --double-check` accepted a field in
a smaller universe, a non-final parameter, a nested wrapper, a family
under a variable function and a constant type at a variable face.
It rejected dropping the transport of an unknown type and substituting
another field value. The candidate agrees. All four evaluators agree
on the unchanged Structures.Maybe and Structures.Macro modules.

[Package checks and paired runs](../bench/history/2026_12_13_unary_transport/README.md)
record what remains blocked.
