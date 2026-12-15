# Prove the face law for projected transport

Separate the selection and face obligations of
[decision 0869](0869_projected_transport.md) in
[eval.agda](../../agda-oxide/semantics/core/eval/eval.agda).

`TransportSelection` starts after the record and application spine
checks. A successful lookup must find the requested projection at the
requested field and fetch both the level and type lines from its direct
parameter slot. The examples use a second field at the first parameter
and reject a mismatched projection, a dependent field and a missing
parameter sort. Eligibility of the table, including eta, visibility and
field modalities, is an input to this specification.

`ProjectedTransport` assumes a checked line of record parameter codes.
The field type depends only on the code. Its fixed universe can differ
from the record universe. Constancy of the codes on the original face
implies constancy of the projected type there. Given the ordinary face
law for field transport, equality elimination shows that transporting
the projection agrees on that face with projecting the cast of the
record. The proof uses the conjunction checks from `TransportSide`.
It gives no license to drop transport away from the face.

Agda 2.8.0 with double checking and agx check the safe specification.
The relationship between telescope evaluation and these abstract codes,
varying universe levels and dependent fillers remain outside the proof.
Executable cases and package measurements are recorded in decision 0869.
