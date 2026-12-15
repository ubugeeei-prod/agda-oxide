# A covering split tree leaves no closed value unmatched

Coverage checking in `clauses.ml` compiles clauses into a split tree.
When a branch has no rows left, it reports `incomplete pattern matching`
unless it can show that the branch is empty. A missed case lets a
function get stuck on a closed argument, which breaks canonicity. No
model stated what a successful check guarantees.

[`clauses.agda`](../../agda-oxide/semantics/elab/clauses/clauses.agda), module
`SplitOrder.Coverage`, checks a matrix of patterns against a signature
`ctors`, which gives each type's constructors and their argument types.
Splitting the first column makes one branch per constructor of the
column's type:

- A row with that constructor and arity contributes its argument
  patterns.
- A row with a variable contributes one variable per argument.
- Any other row is dropped.

A branch succeeds when its first row has only variables. It fails when it
has no rows. The module proves:

- `specialize-sound`: a row of a branch that matches the constructor's
  arguments and the remaining values comes from a row of the matrix that
  matches the constructor value.
- `cover-sound`: when the checker succeeds, every list of closed values
  of the argument types matches some row.
- `covered-first`: so the first matching row always exists for typed
  arguments.

A type with no constructors splits into no branches and needs no clause.

The model always splits the first column and runs on fuel. It may
therefore reject more than `clauses.ml` does, which is sound. Agda's
choice of split column affects which definitions are accepted, not
soundness: each split enumerates every constructor. Absurd pattern syntax,
literal patterns, indexed families and their unification, and the
empty-branch proofs of `clauses.ml` are not modelled. This is a
specification of coverage, not a refinement proof of `clauses.ml`. The
owned fixtures under `rejected/coverage/` are the executable checks that
incomplete definitions are rejected.
