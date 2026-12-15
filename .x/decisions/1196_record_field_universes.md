# Check field levels under their binders in Setω records

The previous record checker tried to remove earlier fields from
every nonconstant universe before checking whether the field fit.
That rejects a package whose first field carries a level and whose
next field is a type at that level. A declared Setω bounds all
finite Set levels independently of their value.

For a Setω record, including higher omega indices, apply the existing
sort comparison in the field's context. It still checks the universe
family and the omega index. No level escapes into the outer context.
Keep the finite-record dependency guard, the existing size exception
and the other universe families unchanged. Whether to extend this
treatment to strict or propositional omega records remains open.

Agda 2.8.0 with `--no-libraries --double-check --ignore-interfaces`
and the [record tests](../../agda-oxide/semantics/elab/datatypes/records_test.ml)
agree on these examples.

| Declaration | Outcome |
| --- | --- |
| A Setω record with a projected level, a type at that level and an inhabitant | Accepted |
| A Setω relation using an earlier hidden level field | Accepted |
| The projected-level record in Set₁ | Rejected |
| An additional field of type Setω in a Setω record | Rejected |
| The same field in a Setω₁ record | Accepted |
| An additional field of type SSet at the earlier level under `--two-level` in a Setω record | Rejected |

The [Agda example](../../agda-oxide/semantics/elab/datatypes/records.agda) proves
that unpacking the dependent package returns the supplied value at
any finite level. Both Agda and ag2o checked the example. The
[paired runs](../bench/history/2026_12_14_record_sorts/README.md)
cover existing finite and omega records and record the newly accepted
upstream Level.Bounded and Class.Setoid.Core modules.
