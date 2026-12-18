# Checking generated definitions in instance blocks

Admit unquoteDecl in nonlocal instance blocks. The reflected ArgInfo
decides whether a generated name enters instance search. Mark every
named result as handled after the declaration succeeds. This avoids
both registering a visible definition and repeating a declaration-time
registration. Existing generated body checks and local block restrictions
still apply.

Agda 2.8.0 with double checking and the native checker select a generated
instance returning seven, reject the result eight and find no candidate
for ordinary visibility. The 77 declaration cases, 112 metaprogram cases
and the mutual, sealing and reflection differentials pass.
Tactic.Nat.Coprime.Reflect now checks 29 definitions in all four modes.

See the [control measurements](../bench/history/2026_12_18_instance_unquote/README.md).
