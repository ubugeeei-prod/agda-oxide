# Admit the full native loop state

The erased front end admits 63 state words in a tail loop. A native loop
header also receives shared recursion fuel and, for a program using the
arena, the current arena top. Such a loop needs 65 block parameters.
The previous limit of 64 raised an exception in the builder during
`ag2o run --nat`, `ag2o build --nat` and `ag2o dump clif --nat`.

Allow 65 block parameters and jump arguments in the builder and the
bridge reader. Keep the function parameter and call argument limit at 64.
The existing bounds on the source loop state, command words, fuel and arena
size still apply. The emitter carries fuel and the arena top as
separate words.

The regression checks a 63-word loop that allocates a constructor each
iteration. For inputs 0, 1 and 4 it returns 7, 8 and 8. Agda 2.8.0 checks
these equations by reflexivity. The portable and native evaluators compare
against those values and check the same arena exhaustion with a 128-byte
arena. The test also emits the object used by the AOT path.
