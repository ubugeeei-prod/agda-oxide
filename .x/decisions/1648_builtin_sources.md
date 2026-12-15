# Group embedded Agda sources under the existing library

Keep `agda-oxide/semantics/library/library.ml`, the
`agx-semantics.library` package and the `Library` interface. The wrapper
still builds the ordered module table and its bounded lookup with the
original fallback. Put the source literals in four private modules for
builtin types, scalar operations and literal classes, cubical operations,
and reflection. This lets each group keep the upstream text and its
license notices together. The largest source now has 411 lines, so remove
the 1,389-line migration ceiling.

A native probe at `cd826c3c8` and after the split checks that every
`Library.modules` entry resolves to the same string. For each entry in
order it writes the name, a zero byte, the decimal source byte length,
a zero byte and the source. The 35 entries give identical 42,978-byte
streams with SHA-256
`f7eced2f676ef146bd53aeaa88c9f182bccf1b4ed4c37ece875b487d305947e8`.
The inferred signatures of all 36 exported values match. The module
table, lookup and name enumeration are byte-identical source. The
installed Agda license matches the original file.

Keep the three existing library tests and check each binding group and
the three generated conversion pragmas in five more cases. The safe
Agda models keep arithmetic and scalar examples available through
`library.agda` alongside the lookup proof. New siblings check reflected
constructor names and the endpoints of reversed cubical paths. Upstream
Agda 2.8.0 and all four native checker modes accept all five files.
These examples specify individual operations. The byte comparison
checks the actual embedded sources.
