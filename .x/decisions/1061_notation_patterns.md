# Resolve clause notation to its pending signature

Prelude.Equality in agda-prelude defines a function using the notation
declared for it. Match the identity captured at the syntax declaration
against the current pending definition. Reorder ordinary explicit holes
according to the declaration plan, as for expressions. A shadowing name,
a qualified definition or a plan requiring hidden or binding holes cannot
use this path. Keep pattern checking and coverage checking on the result.

The pattern tests exercise argument permutation, coverage, a wrong result
and a hidden pattern in an explicit hole. Three positive and four negative
standalone tests agreed with Agda 2.8.0 with double checking enabled.
The full agda-prelude inventory rose from 12 to 27 accepted files out
of 139. The next shared failure was a hidden pattern in Prelude.Smashed.
