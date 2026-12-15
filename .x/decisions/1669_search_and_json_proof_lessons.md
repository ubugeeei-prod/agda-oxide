# Teach complementary proofs in standalone Playground files

The existing red-black tree lesson still implements search, insertion
and deletion. It proves the update operations against sorted lists.
[Search in red-black trees](../../web/playground/examples/02_data_structures/red_black_search.agda)
focuses on a membership path, its key bounds and the two implications
relating membership to a successful search. A small hand-built tree
illustrates both directions and a failed search.

The existing JSON parser lesson proves that the parser recovers every
printed value and that the input length suffices for fuel.
[Soundness of JSON parsing](../../web/playground/examples/06_languages_and_automata/json_soundness.agda)
starts with an accepted input and proves the converse. Its example
keeps the sign of negative zero and rejects a trailing character.

Each file can be opened offline or copied into a fresh Agda directory
on its own. This requires including the same operations in both lessons.
The [catalogue tests](../../web/playground/src/examples_test.ts) compare
the tree type and search definitions and the JSON parser and printer
between the corresponding lessons. Both entries were appended to their
fields, at 02.17 and 06.09. All 114 existing paths, titles and numbers
remained unchanged.

The four modules passed pinned Agda 2.8.0 and each Ag2O evaluation mode
under the worker budget. Chromium checked all four after going offline.
The native example alias and 13 catalogue tests passed. Both existing
snapshots still match. The two new snapshots each compare four values
with the evaluator across JavaScript and both Wasm string backends,
with no traps.
