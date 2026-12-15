# Erased fields and definitions never reach runtime values

`Context.Quantities` in
[`context.agda`](../../agda-oxide/semantics/elab/scope/context.agda) proves
noninterference for erased variables of natural-number type. Programs also
hide data in an erased constructor or record field, behind an erased
definition, or behind a function's erased parameter, and `heads.ml`
reports a runtime use of any of them as `VariableIsErased` or
`DefinitionIsErased`. This record extends the model to those forms and
adds a differential test of the check against pinned Agda 2.8.0.

## What is proved

Module `ErasedFields` of
[`heads.agda`](../../agda-oxide/semantics/elab/expressions/heads.agda) has values
that are numbers or pairs whose first field is erased. Pairs model
`w : @0 ℕ → ℕ → W` and a record with an `@0` field. Its expressions add
pairs, both projections, a match that binds the erased field as an erased
variable, global definitions with a quantity, and the application of a
lambda whose binder is erased or not. `Uses` allows runtime code to project
only the kept field, to call only runtime definitions, and to put anything
in an erased field or an erased argument.

- `sound`: erasing a checked program (erased fields and arguments become
  0, and so does a projection of an erased field, which only erased code
  contains) computes the source program's value up to erased fields
  (`Same`), on any environment and definition table that agree on runtime
  parts.
- `noninterference`: a checked runtime program whose value is a number
  has the same number when erased variables, erased fields, or erased
  definitions change.
- Examples refuse `g (w a b) = a`, a runtime `hidden (r 1 2)`, and a runtime
  call of an erased definition. They accept reading the kept field and
  passing the erased field to an erased parameter.

This is a specification proof about the model. It does not model types,
`with`, splitting on an erased argument, module parameters, or
`--erased-matches`, and it is not a refinement proof of `heads.ml`.

## What is tested

The "erasure differential" cases in
[`heads_test.ml`](../../agda-oxide/semantics/elab/expressions/heads_test.ml)
generate 3,000 modules from seed 2 under `--erasure`. Each has a data type
`W` with an erased constructor field, a record `R` with an `@0` field, a
function `g` that matches on `W` and sometimes returns the erased field,
and one to four functions over `ℕ`. A function's parameters are erased at
random, and the function itself is sometimes erased. Function bodies use
variables in runtime and erased positions: arguments to earlier functions,
both fields of `W` and `R`, the index of an equation, and the argument of a
lambda with an erased binder. Half of the modules put the functions inside
`module M (@0 p : ℕ) (q : ℕ)` and call one from outside. A quarter of the
functions split on their first parameter, which Agda refuses when that
parameter is erased.

Pinned Agda 2.8.0 accepts 631 and rejects 2,369, each with
`VariableIsErased` or `DefinitionIsErased`. agx agrees on every case. An
earlier run of 1,500 cases from seed 1, without modules or splits, also
agreed on every case. The test pins the verdicts and the digest of the
sources. It is executable conformance evidence on generated inputs; it
does not cover with-abstraction, instance arguments, or erased matches.
