# Check the sort class of a function motive before its level is known

A pattern lambda in Cubical's ordinal construction splits a sum and
returns a function into `Acc`. Its universe level is still open.
`Session.type_of` cannot yet determine the exact sort of that Pi,
so the fibrancy guard rejected the split before the branch could
determine the missing argument.

For an ordinary fibrant domain and codomain, every outcome of
`Core.pi_sort` is fibrant, including an omega when the level depends on
the bound variable. If the normal test and the existing pending binder
rule fail, check these two sort classes separately. Open the codomain
under a fresh variable of the domain type. Exclude the special interval
domain allowance here, since an interval and a dependent universe can
give a strict omega. Leave level inference and checking of the rest
of the telescope unchanged.

The [source controls](../../agda-oxide/semantics/elab/clauses/definitions_test.ml)
give the branch a small box that fixes the level left open in the
expected function type. Agda 2.8.0 with double checking and all four
evaluators accept the ordinary case. A strict domain and a strict box
are each rejected. A nested Pi whose own sort class is unknown can
still block the check. See the [ordinal replay](../bench/history/2026_12_14_ordinal_base/README.md).
