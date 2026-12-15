# Check commitTC in computations that finish without blocking

In the pinned Agda `src/full/Agda/TypeChecking/Unquote.hs`, `tcCommit`
records the state for resuming a blocked computation. A successful run
retains its solutions. A surrounding `catchTC` still has its own rollback
point. Ag2O refuses blocked operations, so completed computations need
no retained snapshot. Supporting resumption would require one.

Track declaration effects per invocation. Reserving a name leaves the
state clean. After `declareDef`, `declarePostulate` or `defineFun`, raise
a distinct unquote error on commit. A tactic cannot suppress that error
through `catchTC`. Committing never solves a hole.

Five probes agreed with Agda 2.8.0 under `--no-libraries --double-check
--ignore-interfaces`. Clean and repeated commits and rollback succeeded.
A commit following a declaration failed even inside a handler, and an
unsolved result also failed. The native suite covers these boundaries.
Both Agda and Ag2O accepted the extended safe model in
[metaprograms.agda](../../agda-oxide/semantics/elab/reflection/metaprograms.agda)
with 253 definitions. This model describes the transition rules.

The standard-library-meta ring tactic now reaches an attempt to inspect
a withheld reflection at line 43. Keep that root outside the inventory
until the inspection and the rest of the module check.
