# Stored types name large finished constants

[Decision 3852](3852_named_constants.md) made solutions hold the name of a
large constant. Types that are read back from a value and stored still held the
value written out: types of parameters, constructors, projections, inferred
local definitions and generalized variables. Every use evaluated the stored type
into a new copy. Two copies share nothing, so comparing them walks the whole
tree.

- **Stored types:** `Session.quote_type` and the readback of signatures write a
  value that is the very object of a large finished constant as its name.
- **Positivity:** a constant older than the open block cannot mention the
  block. The scan reads its name as a leaf instead of walking its value.
- **Seals:** each kept value records how many definitions were complete when it
  was read. Sealing a definition drops only values that can mention it. Before,
  every seal emptied the table. `Seals` in `eval_retained.agda` states the
  argument.
- **Modes:** the termination check evaluates without retaining calls, and it
  replaced the kept values at every function. Each mode now has its own buckets.
- **Two lists of names:** a chain of terms pushed the names of its types out of
  the list of 16. Definition applications and constructor applications now have
  separate lists.

`resolve_type` names constants only after abstraction has replaced the
scrutinee. The readback that searches a type for the scrutinee still writes
constants out, because an occurrence can be inside one. Therefore `with` over
such a type still grows exponentially.

A table of expensive comparisons was tried first and rejected. It cost 0.19%
instructions on ordinary files, let no further module finish, and did not stop
the growth here.

[Measurements](../bench/history/2026_12_24_named_stored_types/README.md).
