# Preserve evaluator test order across topic modules

Split the 5,883-line evaluator suite by behavior. Keep the single
`eval_test.exe` target and one `describe "eval"` call in the 27-line
driver. The driver passes the same `it` function to 20 topic modules.
Record eta, depth limits and quotation table growth each have a separate
registration call so their tests stay in their original positions.
Shared builders live in `eval_fixture_test.ml`. The deferred operand,
primitive and path scenarios keep their own setup. Dune lists the new
modules only in the evaluator test stanza.

Compare the original registration blocks with the split modules in
driver order, excluding extracted helpers and the final sequence
separator of each block. All 135 case bodies match byte for byte.
Build only the evaluator test with one Dune job and run it before and
after with `AGX_TEST_PROGRESS=1`. The complete 142-line output matches,
including all case names in order, the passing summary and the six
allocation measurements. Each measurement still reports 80 bytes and
checksum 100,000 over 100,000 iterations.

The largest file is `eval_transport_test.ml` at 613 lines. Remove the
old suite's migration ceiling. The production evaluator and its proofs
are unchanged by this split.
