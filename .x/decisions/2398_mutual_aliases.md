# Infer simple aliases in an explicit mutual block

Agda 2.8.0 checks a mutually defined `Items = List Item` before
`Item = Nat`. The old header pass registered only written signatures
and datatype headers. This left thirty Cedille checks at a reference
to `ctr` before its definition.

Give a transparent, unbound, single identifier with a plain right-hand
side an underscore signature in the header pass. Keep the source order
of written signatures and the existing rules for sealed definitions.
The inferred signature and its clause share a token. If the body creates
metavariables while another signature is pending, keep its range for
the existing final group check before termination. In particular the
implicit level of List can depend on the later definition of Item.

[Tests](../../agda-oxide/semantics/elab/declarations/declaration_order_test.ml)
cover a valid use, a wrong element, an unresolved hole and a forward
reference outside mutual. Agda 2.8.0 with double checking and all four
Ag2O modes accept the [list example](../../agda-oxide/semantics/elab/clauses/definition_body.agda).
This example checks definitional equality. It does not prove the range
implementation correct.

[Controls](../bench/history/2026_12_17_mutual_aliases/README.md) retain
the same results. Cedille now reaches line 226, where a constructor
mentions another inferred alias before its universe is known.

The extracted range helper also has a [separate model](../../agda-oxide/semantics/elab/clauses/definition_ranges.agda).
It proves that concatenating hole statuses preserves an open obligation
and that a discharged prefix leaves the next range unchanged. The
[colocated tests](../../agda-oxide/semantics/elab/clauses/definition_ranges_test.ml)
exercise two uses of a later alias, a wrong element, a remaining hole and
an unresolved cycle. The model is independent of the executable tests.
