# Retain a checked local receiver for a complete record module

The final argument of a complete record module is its receiver. For
a fully applied module without a section prefix or a separate telescope,
retain checked syntax if the receiver evaluates to a constructed record
with fields. Shift its free variables under the member's binders. Section
parameters must all be bound variables. Delayed local types, rewriting
and active capture retain the previous path.

The FactoryDeep control checks 23 definitions with 792 steps, down
from 8,973. Agda 2.8.0 --double-check accepts the nested application and
correct indices, and rejects the differently indexed builder.
[Package results](../bench/history/2026_12_15_local_builders/README.md)
cover construction of a category from a bicategory.
