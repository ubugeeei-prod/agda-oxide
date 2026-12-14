# Prove the S-expression limits and quoted atoms

[`sexp.agda`](../../lib/sexp/sexp.agda) proved that the token loop of
[`sexp.ml`](../../lib/sexp/sexp.ml) reads back what was written, with an
unbounded stack. The `max_depth` and `max_values` limits of `parse_many`
and the byte-level scanner `quoted` were covered only by named cases,
although [`sexp.mli`](../../lib/sexp/sexp.mli) documents both: limits raise
`Resource_exhausted`, distinct from `Error`, and quoted atoms keep their
bytes.

## Model the counters as the loop keeps them

`Bounded.bounded-run` carries the open-group count `d` and the value count
`c` and compares each with its limit before it grows, as the `(` case and
`count ()` do. A closing parenthesis gives one level back with `d - 1`.
The token alphabet and the stack are those of the existing model.

* `limits-only-refuse`, `read-refines`: in every state, the bounded loop
  either ends as the unbounded `run` does or stops with `exhausted`.
* `Exact.within-write`, `Exact.within-writes`: from any state, a written
  value or sequence that fits both limits is pushed and counted.
* `Exact.beyond-write`, `Exact.beyond-writes`: from any state within both
  limits, a written value or sequence that goes past either limit stops the
  loop with `exhausted`, whatever tokens follow.
* `Exact.read-within`, `Exact.read-beyond`: the limits are exact. A written
  sequence whose nesting is at most `max_depth` and whose count is at most
  `max_values` is read back; otherwise it is exhausted, never malformed.
* `three-deep`, `four-deep`, `three-values`, `four-values`,
  `depth-returned`: the named cases of `sexp_test.ml`, by evaluation.

`depth` counts groups and `size` counts one value per atom and per group,
which is what `count ()` charges.

## Model the quoted-atom scanner over byte codes

`scan` follows `quoted` from the byte after the opening quote. A quote ends
the atom, a backslash keeps the next byte whatever it is, and any other byte
is kept. The output is accumulated in reverse and reversed at the end,
matching the order the buffer keeps. `quoted-form` is a writer that escapes
only quotes and backslashes.

* `read-quoted`: every byte string is the atom of its quoted form, and the
  scanner returns the bytes after the closing quote unread.
* `quoted-form-injective`: distinct atoms have distinct quoted forms.
* `unterminated-body`, `incomplete-body`: a missing closing quote and a
  final backslash are refused with the two distinct errors.

## Evidence

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in the reference, cached, native and projection modes (130
definitions). Two mutations were rejected by ag2o: `four-deep` stated at
depth limit 4, and the `escape` case of `scan-byte` restated for an
arbitrary next byte.

`sexp_test.ml` adds two executable cases for the same statements. One
reads every sequence of at most two values and at most five counted values
under every limit pair up to depth 4 and count 6, and requires success
exactly when both fit. The other reads the quoted form of every string of
length at most 3 over `a`, `"`, `\`, space, `(` and `;`, with and without a
closing quote, a final backslash, and a following atom.

These are specification proofs about a model and executable conformance
cases. Neither proves that the OCaml function refines the model.

## Open questions

Byte offsets in `Error`, bare atoms, comments, whitespace, and the split of
text into tokens remain covered only by named cases.
