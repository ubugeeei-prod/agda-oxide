# Give application arguments their own operand type

[`1329_threaded_proof_operands`](1329_threaded_proof_operands.md) proposes
suspended operands. These are arguments that are evaluated only when they
are observed. They are needed for `Cubical.Data.Nat.Root`, for
`100000 * v ≡ 100000 * v` and for the proofs that recursions pass along.
A suspension in a position typed `value` would be misread by every
`_ ->` arm that matches values. So the first step separates the type of the
positions that may later hold a suspension from the type of an observed
value. This step changes no behaviour.

## Decision

Stage 1 covers the argument of an application elimination:

```ocaml
and elim = EApp of operand | EProj of int * int
and operand = { unforced : value } [@@unboxed]
```

The record is unboxed, so an operand has exactly the representation of its
value, and building or reading one costs nothing. Every former
`EApp x` is now `EApp { unforced = x }`. That form is valid both as an
expression and as a pattern, so the rewrite was mechanical and keeps every
pattern match as it was. `EApp _` stays as a wildcard. A tool rewrote all
1,027 sites in 29 files, including tests, the JIT and `hir_dump`, and
the tree then built without further edits.

Each read of an operand is now spelled `unforced`. When suspensions arrive,
a suspended operand must not reach any pattern of the form
`EApp { unforced = <constructor pattern> }`, because such a pattern would
silently fail to match it. Each of those patterns must first force the
operand or handle the suspension. `grep unforced` lists them. The next
stages give the same treatment to closure environments and constructor
fields. The representation then changes to one that can hold a
suspension, and every remaining `unforced` read is audited at that point.

## Staging

1. Application arguments, here, across the whole tree. The rewrite is
   mechanical, so it touches files beyond `term.ml` and `eval.ml`. The
   type change cannot compile in parts.
2. Closure environments (`closure.env`), which `eval.ml` and `unify.ml`
   read through `Term.lookup` and a few direct patterns.
3. Constructor fields (`VCon`), whose patterns in `elab` need a file list
   for the freeze.
4. The suspended representation, forcing at each audited read, and the
   creation rule of `1329`.

## Evidence

See the [measurements](../bench/history/2026_12_14_operand_type/README.md).

## Stage 2

Closure environments, the evaluator's environment parameter and
`Context.env` in the elaborator now hold operands. `Eval.read_cell` reads a
cell, and `Eval.push_fields` replaces `fields @ env`. Building an operand
list costs the same allocation as building the value list it replaces. The
only addition is one cons cell when a unary direct call starts, because the
environment and the argument list can no longer share one list. The
[measurements](../bench/history/2026_12_14_operand_environments/README.md)
show no change beyond noise. Stage 3, constructor fields, remains.

## Stage 3

Constructor fields are now operands: `VCon of int * operand list`. The
same rewrite applies, so `VCon (c, [ { unforced = x } ])` matches and
builds exactly what `VCon (c, [ x ])` did. Code that walked fields as a
value list now uses small helpers in `Eval`. `rev_values` and
`rev_operands` replace `List.rev` and `List.rev_append` where a field list
meets a value list. `exists_value`, `for_all_values`, `iter_values` and
`combine_values` replace the standard functions over fields.
`path_constructor` now returns its fields, with the interval arguments
in front, as operands. Each helper allocates exactly what the function it
replaces did. The [measurements](../bench/history/2026_12_15_operand_fields/README.md)
show no change beyond noise and an equal `__TEXT` segment. The Agda
specifications do not model the operand type, so none changed.

Every position that stage 4 may suspend now has the operand type:
application arguments, environment cells and constructor fields. Stage 4
changes the representation and audits each `unforced` read.

## Stage 4, step 1: one way to observe an operand

The field is renamed from `unforced` to `operand_raw`, so the compiler
reported every read and every pattern. A rewriting tool built on
compiler-libs handled most of them, and the compiler found the rest:

- A pattern that bound the value of an operand, `{ unforced = x }`, now
  binds the operand itself. The guard and body of its case, or the body of
  its function, start with `let x = Eval.force_operand st x in`. Where the
  bound value is only passed on to another operand position, this forces
  more eagerly than needed; step 3 revisits those sites.
- A field read is now `Eval.force_operand st operand`.
- `Eval.read_cell`, `rev_values`, `exists_value`, `for_all_values`,
  `iter_values`, `combine_values`, `arguments_of`,
  `Session.arguments_of_spine` and `Context.slot_value` take the store,
  and so do a few helpers of the evaluator, the elaborator and quotation
  that did not have it.
- Besides `force_operand` itself, eight reads use `operand_raw` on
  purpose. Five are recognisers that treat any other value as no match:
  `Term`'s check for a closure that uses its argument,
  `Unify.same_rigid_capture`, the display names of a context and
  `Context.meta_term`. The other three are in `hir_dump`, which prints
  operands as they are stored. Each read has a comment saying so.
- 148 constructor patterns still look through an operand at `operand_raw`.
  `grep -rnE "operand_raw = (\(?)(Term|Core)\.V" --include='*.ml'
  agda-oxide` lists them together with the constructions of operands.
  `Eval.observed`, `observed_spine` and `observed_fields` are in place for
  them: a pattern that looks through an operand must match a value whose
  operands were forced this way.

`force_operand` and the `observed` functions return their argument, so
this step changes no behaviour. See the
[measurements](../bench/history/2026_12_15_operand_forcing/README.md).

The remaining steps, each measured on its own:

2. Wrap each of the 148 scrutinees in an `observed` function, or record why
   no match is the conservative answer at that site.
3. Make the evaluator's argument lists operand lists: `apply_all`,
   `apply_from`, `run`, the argument collectors and `arguments_of`. A
   suspended argument that the callee only passes on must reach the
   callee's environment without being forced. Step 1 forces it where an
   argument list is built.
4. Add `VThunk` with its environment, term and memoized result. Make
   `force`, `force_operand` and the `observed` functions evaluate it. Audit
   structural hashing and equality on values, and the `@ portable` inputs
   of parallel imports. Create thunks in plain evaluation for applications
   of defined functions that are arguments or constructor fields.
   Memoize only outside unification trials, and charge the forcing steps
   once.

