# Teach run-length encoding with two round trips

Add [run-length encoding](../../web/playground/examples/03_algorithms/run_length_encoding.agda)
beside prefix sums in the playground's sequence algorithms. A black and
white row needs just its first colour and a count for each run. Counting
extra pixels makes every run nonempty. The decoder flips the colour at
each boundary, so adjacent runs always differ. The empty row has a
separate constructor.

These choices let learners prove both directions. Decoding recovers every
row by induction on its pixels. Encoding recovers every code by extending
the current run or moving to the next run when the count reaches zero.
This second proof explains why the representation is unique.

Agda 2.8.0 checked the safe module with `--no-libraries`. Ag2O checked it
in reference, cached, projection and native modes with the playground's
1,000,000-step budget. In a scratch copy, setting the white repeat count
to one on every extension still encoded the sample row correctly. Both
checkers rejected that change at the general `decode-push` proof.

The catalogue and budget tests and the native playground alias passed.
The JavaScript and Wasm conformance test matched the evaluator on the
row, the run count of three and the decoded picture `###..#`, with no
Wasm traps. The Chromium menu test opened the example and observed a
clean check in the playground's Wasm worker.
