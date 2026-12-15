# Keep the unification tests in one executable

Split the 9,616-line suite into 24 groups in registration order. The
original `unify_test.ml` owns the single `describe "unify"` call. Each
group receives its `it` function. This keeps the existing test names,
ordering, shared setup and failure reporting. Shared term and datatype
builders live in `unify_fixture_test.ml`. Each group retains its own
scenario-specific helpers. Only the test stanza lists these modules.

On OxCaml 5.4.0-ox9, parse the original suite and the split groups with
the compiler parser. Compare the printed syntax of each complete `it`
application in order, including its assertions. All 252 matched. Build
only `unify_test.exe` with one Dune job and run it with
`AGX_TEST_PROGRESS=1`. All 252 cases passed before and after the split
with byte-identical progress and result lines.

The registration file has 28 lines. The largest group has 583. Remove
the old entry from the migration ceiling. The strict line report against
`db5a2373d` lists 97 remaining files outside these test modules.
