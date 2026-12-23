# Allow record fields to repeat dependencies of a settled store

Methods of a monoidal category reuse the same structure and parameters.
A field-by-field scan can visit their dependencies many times and in an
order unrelated to the allocation of metavariables.

Extend the [store model](3827_settled_store_segments.md) with a
[read sequence](../../agda-oxide/semantics/elab/constraints/metas_closed.agda).
Each step identifies a slot from either segment. Induction shows that
any such sequence has no waiting dependency when the two store scans
succeed. The proof permits duplication and omission. Relating an
evaluator's actual reads to that store is an implementation obligation.
In particular the classification must still hold when the query runs.

Agda 2.8.0 accepted the safe specification with double checking.
The four modes at 8050ed70e each checked 48 definitions. Can the
implementation avoid the readback in Kleisli.CounitalCopy?
