# Add typed formatting to the playground foundations

The universes lesson builds a function type from an argument count. The
next lesson computes a format-dependent type with slots of different types.
It also shows how a parsed value can select that type directly.

The grammar has text, natural and Boolean slots, and escaped percent signs.
A format ending in a bare percent sign or containing an unknown slot
evaluates to a typed failure. The renderer for a valid format is a curried
function with one argument per slot. A structural proof relates that
function to collecting and joining chunks from a list of arguments indexed
by the same format.

Append the module to the Markdown catalog's Foundations field and give
it the same 1,000,000-step budget as the other playground modules. The
closed witnesses exercise both slot types, formats without slots, literal
percent signs, and both kinds of malformed format.

Agda 2.8.0 accepted the module without external libraries. Ag2O accepted
it in all four evaluator modes with the browser step budget. Both
checkers rejected a scratch version that passed a Boolean into the
natural slot. The playground's native alias and its catalogue and budget
tests passed.

The first retry message is a closed string with a reflexivity witness. The
JavaScript and WebAssembly fixture runs compare its emitted value with the
evaluator and retain the result in the conformance snapshot.
