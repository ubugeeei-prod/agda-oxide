# Respect quantity when checking reflected binders and operands

In erasure mode the type of a record parameter can contain a
quantity-zero binder. Preserve its quantity in a reflected Pi and
when extending the TC context. Check reflected types in compile-time
mode. For a reflected application use the checked function domain to
decide when to enter compile-time mode. Otherwise a tactic could
mark a run-time operand erased and read an erased variable. Apply
the ordinary local relevance and quantity checks to a reflected
variable before applying its spine.

Agda 2.8.0 and the release checker accepted an erased argument to an
erased domain. Both rejected reading that variable at run time through
a visible ordinary domain and returning it directly from a function
with a reflected type. Other uses of erased argument information,
including declaration visibility, still fail closed. Irrelevant
binders remain unsupported.

The metaprogram, quotation, elaboration and declaration suites passed.
The [package runs](../bench/history/2026_12_19_cubical_mini_record_reflection/README.md)
include a generated isomorphism with an erased index.
