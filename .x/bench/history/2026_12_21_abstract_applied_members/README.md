# Preserve original seals when applying a module

Agda 2.8.0 with double checking accepts the transparent member
through an open, a rename and a named module alias inside an abstract
block. The [four evaluators](examples.tsv) now agree on these three
uses and seven rejections, including an originally hidden definition,
a local abstract wrapper and a wrong result. The adjacent Agda
specification checks the forwarding equation. Lint, 57 named module
cases and the module differential passed in isolation.

The [reference controls](controls.tsv) compare the release code on
`ed75c93a2` (bc200) with this change (tt81copy3n), collected in ABBA
order and grouped by executable. Miller Unification.Injections still
checks 159 definitions. Mean user time rose from 0.655 to 0.685 s
and mean RSS rose by 24,576 bytes. Syntax.NbE.Properties checks 155
definitions. Mean user time rose from 0.860 to 0.905 s and mean RSS
rose by 32,768 bytes. The change in mean retired instructions was
under 0.11% for each. The TypeTopology lattice duality proof still
requires separate work on the surrounding obligations.
