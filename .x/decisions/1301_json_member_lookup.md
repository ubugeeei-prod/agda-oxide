# Prove the bounded, duplicate-refusing member lookup of Json

[`json.mli`](../../lib/json/json.mli) documents that `member` and
`object_member` reject a requested name that occurs more than once and
stop with `Resource_exhausted` past `max_fields`. Protocol consumers rely
on the first so they never choose silently between conflicting values.
[`json.agda`](../../lib/json/json.agda) modeled only parsing and
rendering.

## Model find_field field by field

`Members.find` follows `find_field` in
[`json.ml`](../../lib/json/json.ml). Each field costs one unit of the
budget before its name is compared, a second match raises at once, and
otherwise the scan runs to the end of the fields. Names are numbers and
`key <> name` is `_==_`. `occurrences` lists the values of the fields
with the requested name, and `settle` gives the documented answer for
them: absent, the one value, or a duplicate.

* `within`, `member-within`: within the budget the lookup is exactly
  `settle` of the occurrences, from any earlier match.
* `duplicate-refused`: a name that occurs twice is refused within the
  budget and is never resolved to either value.
* `beyond`: past the budget the lookup is refused, either by the budget or
  by a duplicate met before it.
* `answer-within`: any answer implies that the fields fit the budget.
* `three-fields`, `four-fields`, `no-fields`: the named cases of
  `json_test.ml`, by evaluation.

## Evidence

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (157 definitions). ag2o rejected two
mutations. In one, a second match keeps the first value. In the other, a
spent budget returns the answer so far.
A new case in `json_test.ml` looks up a name in every list of up to four
fields over three names, under every budget from 0 to 5. It requires the
documented answer within the budget and no answer past it.

These are specification proofs about a model and an executable conformance
case. Name decoding, the conversion from `Json.t`, and `integer` are not
modeled, and refinement of the OCaml function is not shown.
