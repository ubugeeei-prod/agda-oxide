# Retain data index shapes containing eta records

In Scope's `subToIn`, splitting on `ConsR` determines the old packed
key as `Erased y ∷ tail`. The recursive call reconstructs the same
wrapper with key `tail` and the smaller proof. The index metadata lost
the list shape because its first element was a record constructor. The
comparison saw an unknown change in the key and could not use the
structural decrease in the proof field.

An already structural constructor can retain a fully applied nested eta
record when its fields also have structural shapes. Coinductive
constructors are excluded and the outer refinement still requires a data
shape or an existing scalar case. The size-change comparison counts the
eta wrapper at zero offset.

Pinned Agda 2.8.0 with `--double-check` accepts the reduced dependent
wrapper and rejects the unchanged recursive argument. All four Ag2O
modes agree with these outcomes. The original `subToIn` prefix checks
16 definitions in every mode. The full Scope inventory still has eight
accepted files. Its six remaining paths advance to erased splitting at
`Scope/In.agda:114:23`. The 64 termination cases, the differential case,
format, lint, and the 666-line audit passed.

Eight alternating pairs on `Scope.Split` produced identical output for
78 definitions. Median process CPU was 146.9 ms on `ac12a548d` and
148.7 ms on `12a57be19` with this change. Median elapsed times were
175.7 and 217.1 ms with other work running on the Darwin arm64 host.
