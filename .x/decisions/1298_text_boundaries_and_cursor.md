# Prove the text boundary test exact and the cursor loop complete

[`text.agda`](../../lib/text/text.agda) proved that the one-byte `boundary`
test of [`text.ml`](../../lib/text/text.ml) accepts every cut between
scalars and rejects every cut inside one. Its closing note said that it
did not prove that every offset is one of those two cuts. Without that,
the test is shown sound on both kinds of cut but not exact. The loop that
`next`, `fold_slice` and `scalar_length` run was not modeled.

## Classify every offset

`cut` shows that an offset up to the byte length is either `aligned`,
between `pre` and `post`, or `inside`, after the leading byte of a scalar
`s` and `k` of its continuation bytes with `k < s`. `boundary-exact`
combines this with `split-boundary`. Every offset the test accepts lies
between two scalars, so `slice` borrows exactly the scalar-aligned ranges
and `next` decodes only from the start of a scalar.

## Model the cursor loop

`decode` reads the leading byte and the run of continuation bytes after it,
as `Utf8.decode` returns a scalar and its width. `walk` is the `while` loop
of `fold_slice`. It decodes, applies the action, and continues after the
scalar, with fuel bounding the iterations and `false` standing for a raise.

* `decode-bytes`: at the start of a scalar, `decode` returns that scalar
  and the bytes after it.
* `walk-bytes`: with one iteration per scalar, the loop folds the scalars
  in order and finishes.
* `scalars-≤-bytes`, `fold-slice`: every scalar has at least one byte, so
  the byte length bounds the iterations. The loop runs while the offset is
  below the byte length, so it ends.
* `scalar-length`: the counting loop of `scalar_length` returns the
  number of scalars.

## Evidence

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (101 definitions). ag2o rejected two
mutations. In one, `skip` drops only one continuation byte. In the other,
`boundary` accepts a continuation byte.
A new case in `text_test.ml` builds a text of one- to four-byte
scalars. It requires `slice` to accept exactly the scalar starts and the
end among all offsets, and `fold_scalars` and `scalar_length` to return the
scalars in order and their count.

These are specification proofs about a byte model that keeps only the
distinction between leading and continuation bytes, plus an executable
conformance case. UTF-8 validation, scalar values, machine-integer offsets
and refinement of the OCaml loop are outside the proofs.
