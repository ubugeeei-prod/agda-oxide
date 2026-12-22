# Keep forced calls on unchanged variables

Splitting reflexivity in Ordinals.CumulativeHierarchy-Addendum
expanded a quotient element at the index equation, again in the
constructor field and again when binding the pattern. The element
is a checked call on plain variables with a rigid image.

In lossy mode, check dependence on the proposed slot both directly
and through the types of all arguments. Require live relevant
variables and keep the existing usability check. Exclude sized types
and erasure from this new index solution. During later substitutions,
keep a call or a unary constructor carrying it only while each
argument still denotes itself. Limit that environment check to 64
slots and 32 arguments. Otherwise use ordinary readback.

The colocated specification proves agreement of applications under
pointwise agreement on the argument list. It does not prove that
the implementation detects every dependency. Executable tests cover
changed slots, inaccessible arguments, arity and a second split that
fixes the input of the call.

Agda 2.8.0 accepted the forced field and the later refinement to
zero. It rejected a successor in place of zero and the cyclic
equation n = emit n. Reference mode agrees. On a depth-14 tree it
previously exhausted 80,000 steps and now passes at 22,000. Four
evaluation modes check the regression at 40,000 steps.

The pinned root now reaches inspection of solved arguments during
termination checking and still exceeds the original budget.

See the [control measurements](../bench/history/2026_12_22_forced_rigid_calls/README.md).
