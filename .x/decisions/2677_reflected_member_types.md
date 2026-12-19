# Use the enclosing type to specialize reflected member signatures

Inside a parameterized module, Agda 2.8.0 reports a constructor
or projection type with the current module arguments already applied.
Constructor overloads need not have independent module parameter
entries. A field name can also live in the record's own scope.

Look up the prefix on the parent datatype, preserving parameters
declared directly on the record. This reuses the ordinary prefix
check for anonymous siblings. The regression compares the indices
of the field domain and projection result and checks that a sibling
cannot supply its unrelated parameter. Agda accepted this test and
the old checker failed the first equality.

Quotation, metaprogram and elaboration tests passed, including
differential cases. [Release controls](../bench/history/2026_12_19_reflected_member_types/README.md)
cover reflection imports. Cubical Mini's `Meta.Record` progressed from
the local isomorphism at line 215 to the erased parameter at line 266.
Support for that parameter remains open here.
