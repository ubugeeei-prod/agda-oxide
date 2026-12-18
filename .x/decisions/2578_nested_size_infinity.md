# Compare successors of infinity inside applications

The size solver recognizes that the successor of infinity is infinity.
In Equality's Conat, max-cong also needs this equality when the arguments
to pred are compared inside another application. At that depth, ordinary
conversion compared distinct neutral heads and rejected the proof.

Keep the two builtin identities in the core and its copies. When one
side is the registered infinity, follow a unary spine of registered size
successors on the other side, charging work at each step. Require the
same infinity at the end. This leaves open sizes and unrelated definitions
to ordinary conversion. The rule makes no assignment and does not change
the reflected syntax.

Agda 2.8.0 and the release checker accept either orientation, including
two successors, and reject the successor of an arbitrary size. All 37
size cases and the differential passed. The 34 standard library modules
under Codata/Sized retained their definition counts.

See [Conat and the controls](../bench/history/2026_12_19_equality_conat/README.md).
