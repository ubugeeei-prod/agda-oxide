# Run metaprograms with unquote

The third step of reflection support, after
[`0530_quote_term`](0530_quote_term.md). `unquote` was refused as
unsupported.

## Decision

[`Metaprograms.unquote`](../../agda-oxide/semantics/elab/reflection/metaprograms.ml)
follows Agda 2.8.0's `unquoteM` and `Agda.TypeChecking.Unquote`. The tactic
is checked against `Term → TC ⊤` and applied to a new hole, a metavariable of
the expected type, reflected as `meta x []` with a new metavariable literal.
The hole is the result. Where `unquote` is inferred, its type is a new
metavariable. Hidden lambdas are inserted before the hole, as for other
applications.

The interpreter reduces the computation to an operation that the embedded
module binds and performs it.

- `returnTC` and `bindTC` are the monad. A chain of binds is a stack of
  continuations, not OCaml recursion.
- `unify u v` follows `tcUnify`. `u` is checked against a new type, `v`
  against the same type, and the two are equated.
- `typeError` fails with the parts side by side.
- `catchTC m h` runs `m` in a core trial. When `m` fails, its metavariable
  solutions and the elaborator's new obligations and warnings are undone and
  `h` runs, as Agda restores its state. Type errors of the elaborator count
  as failures, as in Agda. A refusal as unsupported does not count, and
  neither does resource exhaustion. A computation that leaves constraints
  behind is refused, because whether it fails is not settled.
- A computation that is not an operation is rejected with Agda's "Cannot
  unquote non-canonical type checking computation".
- Every other operation is refused as unsupported. `quoteTC` is among
  them: Agda quotes its argument unreduced, but agx's values are evaluated,
  so the reflection would differ.

A reflected term is unquoted through the ordinary elaborator, never by
building core terms directly. `var`, `def`, and `con` heads become a
variable, a global reference (with the parameters of an enclosing module
supplied), or a constructor. Their reflected arguments become argument
records whose checker unquotes the argument against the type the elaborator
asks for. Implicit arguments are therefore inserted, instances searched, and
constructor parameters taken from the expected type, exactly as for written
code. `lam` inserts hidden lambdas before a visible one, and their
variables get no reflected index: a reflected `var` counts the other
variables of the context, as Agda names reflected variables before it
checks them ([0596](0596_inserted_lambdas_have_no_index.md)). A `lam`
whose expected type is not a function type gets one of new
metavariables. `pi` checks
both sides as types. `agda-sort` accepts `set` and `lit`. `lit` gives an
unoverloaded literal. A `word64` literal is refused: pinned Agda fails with
an internal error (`Unquote.hs:505`) on it. `unknown` is a new metavariable. `meta` is only the
hole of the running tactic. Irrelevant or erased arguments, pattern-matching
lambdas, and the other sorts are refused as unsupported.

Every step is charged to the core's step budget. A diverging tactic
therefore ends as a resource failure, distinct from a type error.

Positivity, termination, coverage, and `--safe` are untouched: `unquote`
produces a term inside a checked definition and declares nothing.

[`metaprograms.agda`](../../agda-oxide/semantics/elab/reflection/metaprograms.agda)
models the interpreter with fuel. It proves that `catchTC` undoes a failed
computation's solution, that an exhausted budget is not caught, and the
left unit law. This is a specification proof about the model, not a proof
about `metaprograms.ml`.

## Evidence

Pinned Agda 2.8.0 and agx agree on the module in `metaprograms_test.ml`.
It covers implicit insertion, constructor parameters, lambdas, function
types, sorts, binds, and a `catchTC` that undoes a solution. Both reject
an `unknown` hole as unsolved. In the owned reflection chapter, agx now
accepts `ex08_run_metaprogram` and `ex16_catch_failures`, and rejects
`ex09_ill_typed_solution` for its ill-typed solution, matching pinned
Agda.

Termination sees the unquoted term. The case "should check termination
through the terms that tactics build" in `metaprograms_test.ml` gives
pinned Agda 2.8.0's verdict on seven definitions: a structurally
decreasing call built by a tactic is accepted; a reflected call to the
definition itself, with its own argument, through a mutual partner, from a
`catchTC` handler, from a `bindTC` continuation, and with a growing
argument under a reflected lambda are rejected with `TerminationIssue`.
This is a conformance test on seven programs, not a proof.
