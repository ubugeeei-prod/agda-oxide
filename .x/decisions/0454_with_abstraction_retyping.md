# With-abstraction retypes the variables whose types mention the scrutinee

`with e` abstracts e in the goal. It must also abstract e in the type of
every clause variable whose type mentions e, and bind those variables
again after the fresh variable. The roadmap lists this as an open
soundness fix: at this commit agx can leave such a variable with its old
type. [`abstraction.agda`](../../agda-oxide/semantics/elab/clauses/abstraction.agda)
proved only that abstracting the goal and instantiating the fresh variable
with e restores the goal (`plug-generalize`).

The new section extends that term model to a context given as a list of
closed variable types. It proves:

- `retyped-iff`: a variable's abstracted type mentions the fresh variable
  exactly when its type contains e. These are the variables to bind again
  after the fresh variable.
- `stale-differs`: for such a variable the abstracted type differs from
  the old one, so keeping the old type is not the abstraction.
- `plug-context`: instantiating the fresh variable with e restores every
  type of the context, so the call site of the helper is well typed.

The model omits dependency order among the retyped variables, binders
inside types, and occurrences of e up to reduction rather than syntactic
equality. This is a specification of the rule, not a proof about
`abstraction.ml` and not a fix of the open item. The owned fixtures
`abstraction_forget.agda` and `abstraction_illtyped.agda` are the
executable checks that pinned Agda and agx both reject.
