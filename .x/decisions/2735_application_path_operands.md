# 2735. Path operands through overloaded application

In a cubical application such as `sym $ tactic`, choosing the
application method may depend on the result. A method that maps
functions can survive until the result is known to be a path.
Plan the first argument, constrain the result with a typed placeholder
for the explicit proof, and retry the pending instance equations.
Check the proof against the resulting domain, compare it to the
placeholder and check the completed application.

The method can wrap the second binder in a computed function type.
Recover the written endpoints for a reversal with signature
`R x y → R y x` under the original clause telescope, with ordered
slots, no boundary and a homogeneous path signature. Require conversion
to the actual hole type before exposing the syntax. Quoting the evaluated
domain would erase endpoint definitions visible to the macro.

Agda 2.8.0 and the release agree on a macro inspecting a named endpoint,
the rejection of the same inspection expecting a reduced constructor,
and a mismatched endpoint. [Meta.Regularity and the control](../bench/history/2026_12_19_cubical_mini_regularity/README.md)
exercise the release checker. Other dependent application methods still
need their own evidence.
