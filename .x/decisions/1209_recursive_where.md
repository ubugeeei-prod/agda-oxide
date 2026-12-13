# 1209. Capture a local pattern lambda's own name

An inferred `go = λ where …` used to save its scope before defining
`go`. Checking the postponed lambda after its enclosing use supplied
the argument types then failed on recursive calls. Agda's
[mkFunDef](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/Syntax/Concrete/Definitions.hs#L726-L734)
inserts a signature with an underscore when the type is omitted.

For a lone, unapplied pattern lambda definition in a local where block,
declare the missing signature through the regular declaration checker.
This preserves the enclosing context, deferred metavariable checks and
termination group. Exclude let bindings, whose bodies cannot see their
own names. Multiple helpers and named where modules are unchanged.

To avoid the [cost of unnecessary signatures](../bench/history/2026_12_14_recursive_where/README.md),
keep direct inference when the body has no token matching an ordinary
name. Charge the scan per token. Mixfix calls can omit the holes, so
always declare their signature. A token hit only selects the checker
path. Normal name resolution and termination checks still apply.

Agda 2.8.0 with `--safe --double-check` and all four Ag2O evaluators check
the base and step laws in `declarations.agda` and examples with captured
arguments, a prefix operator and an instance field. Controls reject
nondecreasing direct and indirect recursion, a looping operator, recursion
in a let, an ill-typed branch, incomplete coverage and an unsolved hole.
The native tests exercise these checks.

At default budgets the pinned
[standard-library-classes](https://github.com/agda/agda-stdlib-classes/tree/a21d7b5ed8326cbe2f10ac13bd3c6cbee12d2caf)
files `Class.Traversable.Instances` and `Class.Measurable` check with 15
and 29 definitions respectively.
