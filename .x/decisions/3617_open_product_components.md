# Keep open product components under the original binder

The domain of a product can be a local family applied to a
still flexible index. A macro can reduce that product, extend its
context with the binder and inspect the result before solving the
index. Keep the domain and body opaque. Expose only a relevant,
explicit binder of a product recorded in the original context.

Distinguish product components from [instance bodies](2937_instance_bodies.md).
The domain stays in its original context. The body requires the
original prefix and exactly one extension with the same visibility,
relevance and quantity. Require identical domain terms on readback
as well as conversion. The existing checks for instances and local
holes still require closed binder types.

Agda 2.8.0 with double checking and all four release evaluators
accept a partially applied hypothesis whose index is fixed by the
final unification. All reject an incorrect result head, moving the
body outside the binder and changing its domain to Nat. The last
two are unsupported scope changes in ag2o. Previously the product
was withheld.

The pinned Propositional file advances from 213:36 to 235:18.
How does reduction affect the names of module copies? No file is
credited.

See the [control measurements](../bench/history/2026_12_23_open_product_components/README.md).
