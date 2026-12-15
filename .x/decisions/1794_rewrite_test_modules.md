# 1794. Separate rewrite reduction and legality cases

Keep the `rewriting_test.exe` runner and its two suites. Register
the reduction, scope, and resource cases from one module and the
relation and rule legality cases from another. The groups reuse
the existing rewrite setup and diagnostics helper. The frozen
Agda 2.8.0 verdicts and generator remain together.

The 1,256-line file becomes a six-line runner and companions
of at most 517 lines. The 26 named cases and the differential
test against pinned verdicts for 2,000 inputs produce byte-for-byte
identical ordered progress. The pinned build, `@fmt`, and `@lint`
pass, along with all nine replay command tests, which exercise
the existing generator through its Dune test executable.
