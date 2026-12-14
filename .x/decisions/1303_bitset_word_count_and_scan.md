# Prove the bitset word count and the is_empty word scan

[`bitset.agda`](../../lib/bitset/bitset.agda) modeled lanes, the
`(word, bit)` decomposition and in-buffer loads. It did not model `create`
or `is_empty`, the two operations of
[`bitset.ml`](../../lib/bitset/bitset.ml) that work on whole words.
`is_empty` is correct only if the padding lanes after the capacity stay
zero.

## The word count of create

Above 64 lanes `create` allocates `((capacity - 1) lsr 6) + 1` words.
With `capacity - 1 = last-bit + last-word * 64` and `last-bit < 64`, as
the existing layout section writes indices, that is `suc last-word`.

* `words-cover`: the words cover every lane.
* `words-needed`: the last word holds the last lane, so no word is wasted.

## The word scan of is_empty

The stored words concatenate the lanes and zero padding up to a whole
word. `scan` follows the `while` loop over words, and `zero-word` the
comparison of one word with zero. The small set's single comparison is the
same scan over one word. `Bits` holds only lanes below the capacity, and
`insert` and `remove` reach only those lanes, so the padding stays zero.

* `scan-concat`: scanning words is testing all their lanes, wherever the
  words are cut.
* `is-empty-words`: scanning the stored words of a set equals `isEmpty`
  of its lanes.

## Evidence

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (84 definitions). ag2o rejected two
mutations. In one, the padding has a set lane. In the other, the scan
stops after the first word.
A new case in `bitset_test.ml` sets and removes each lane of sets whose
capacities straddle word boundaries. After every step it checks that
`is_empty` sees the bit or its absence.

These are specification proofs about a model and an executable conformance
case. The 64-bit word operations, the storage-limit check and refinement of
the OCaml code are outside them.
