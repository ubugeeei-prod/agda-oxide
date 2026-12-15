# 1601. Resolve a dump through its Dune test executable

CI 49501708934 exposed an assumption in the replay inventory. For example,
clauses_coverage_differential_test.ml writes the coverage dump, while
clauses_test.exe links that module and runs it. Inferring an executable
from each source file reported a mismatch after splitting the suites.

Declare the elaboration test stanzas as a sandbox input and read the name
and explicit module list of each test with the existing S-expression reader.
Keep scanning every test source and comparing sorted executable and prefix
pairs with the independent replay list. Missing owners and ambiguous
ownership fail. Keep the grouped executable names and all 21 generators.

The original command test failed locally on the inventory assertion.
All nine cases passed with the new lookup, including an unrelated helper
basename. Scratch workspaces rejected an unowned dump, a new dump absent
from the command and a changed executable owner. If the suite declarations
move again, update the sandbox input and the inventory reader together.
