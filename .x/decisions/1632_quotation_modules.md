# Separate reflected syntax construction and context operations

Keep [Quotation](../../agda-oxide/semantics/elab/reflection/quotation.ml) as the entry
point and leave its mutually recursive reflection operations together.
[Quotation_kit](../../agda-oxide/semantics/elab/reflection/quotation_kit.ml) resolves
the checked builtin constructors and builds lists, arguments and
abstractions. [Quotation_context](../../agda-oxide/semantics/elab/reflection/quotation_context.ml)
owns variable numbering, let substitution, instantiation and eta contraction.
Both are included in the original wrapped library, preserving existing
qualified calls. The largest source is now 598 lines.

Keep the original reflection model and install it alongside two new safe
specifications. One recovers field order from the constructor spine.
The other recovers the original variable slot when the runtime context
also contains definitions. These are properties of the models.

The executable suites retain all 19 named cases in order, including
the expansion budget for let substitution. The [paired trial](../bench/history/2026_12_15_quotation_modules/README.md)
compares the same original inputs and assertions against both builds.
