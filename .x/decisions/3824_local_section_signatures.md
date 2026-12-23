# Keep completed calls in fully applied local sections

Copying a member of the isomorphism opened in PointwiseTensor at
631:11 repeatedly expands large proof terms. A diagnostic build spent
over four million steps on each of five member signatures in that
opening. The release checker exhausted its budget at 631:82.

Extend [the completed-call readback](2963_applied_members.md) to a
complete application under a deferred local declaration. Keep unique
inference, a nonempty fully bound context and the existing shadowing,
line and face restrictions. Require no speculative solution trail,
operand capture, endpoint read or active rewriting for the new case.
Escaping arguments still restart ordinary quotation. Leave all local
obligations for the enclosing declaration.

The local version of the section test exhausted 3,500 steps before
the change. All four evaluators now accept it at that budget and
report exhaustion at 100 steps. Agda 2.8.0 with double checking also
accepted the local index and the inferred argument, and rejected a
wrong index and missing name. Outside the clause an unresolved
argument still fails. The applied module suite passed 61 cases plus
its differential. The combined check passed 804 safe specifications
and 9,012 native tests.

On the same 11 definitions at depth 18 the mean instruction count
fell from 5.93 billion to 208 million. Can we also avoid expanding
the subsequent named isomorphism modules? Keep PointwiseTensor out
of the ledger until the full file checks in all four modes.

See the [control measurements](../bench/history/2026_12_24_local_section_signatures/README.md).
