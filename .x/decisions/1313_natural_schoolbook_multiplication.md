# Prove natural's schoolbook multiplication exact

[`1312`](1312_natural_canonical_and_add.md) modeled the digits, the
canonical encoding and `add` of [`natural.ml`](../../lib/natural/natural.ml).
This record adds `mul`.

## Rows in the order the loops run

`mul` processes the digits of x from the least significant (`i` from
`lx - 1` down to 0 in the big-endian buffer). Each row walks the digits of
y from the least significant. It adds the window digit, `factor · digit`
and the carry, stores `low` and carries `high`. The position after the
window, which no earlier row has reached, gets the final carry. `row`
follows one row. `mul-loop` keeps the lowest position of each row, which
no later row touches, and passes the rest on as the next row's window.

* `row-carry`: the carry stays below the base. With every input below `k`,
  `a + f · y + c ≤ (k - 1) + (k - 1)² + (k - 1) = k² - 1`.
* `row-value`: a row adds `factor · y` to its window.
* `mul-loop-value`: the rows add `x · y` to the window, which starts as
  `ly` zeros.
* `mul-published`: `mul` answers zero for an empty factor. It refuses when
  `lx + ly - 1 > B`, and otherwise runs the rows and publishes the canonical
  product. The early refusal loses nothing. A canonical x of `lx` digits is
  at least `k^(lx - 1)`, so the product is at least `k^(lx + ly - 2) ≥ k^B`
  and needs more than B digits. So `mul` publishes exactly the product when
  it fits and refuses exactly when it does not.
* `product-carries`: `16 · 16 = 256` by evaluation.

## Evidence

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (219 definitions). ag2o rejected two
mutations: the early refusal one byte too strict, and a row that drops its
final carry. A new case in `natural_test.ml` checks
`(256^n - 1)² + 2(256^n - 1) + 1 = 256^(2n)` for n up to 30. It also
multiplies factors whose product has exactly `max_bytes` bytes, which is
published, and one byte more, which is refused.

The digit split in the model counts up to its argument, so evaluated
examples stay small. The proofs hold for every input.

These are specification proofs about a model and executable conformance
cases, not a proof that the OCaml loops refine the model.
