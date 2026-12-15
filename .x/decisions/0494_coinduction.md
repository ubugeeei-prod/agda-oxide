# Coinduction

## Decision

Check coinductive records, definitions by copatterns of records without eta,
and Agda's guardedness, the way Agda 2.8.0 does.

- A `coinductive` record has no eta-equality. Agda ignores `eta-equality` on
  it with the `CoinductiveEtaRecord` warning; the `ETA` pragma turns eta on,
  and `--safe` refuses the pragma. No clause matches on a coinductive record
  (`Pattern matching on coinductive types is not allowed`).
- A definition by copatterns of a record without eta installs a new case-tree
  leaf, `Copattern { record; fields }`, after the binders of its arguments.
  Evaluation leaves the application stuck (`VBlocked` with the rigid
  blocker). Projecting field `i` of the stuck application runs
  `fields.(i)`, the function that the clauses of that field define, on the
  same arguments. Nothing else unfolds it, so conversion never expands an
  infinite value, and without eta two such values are equal only when they
  are the same application. A record that clauses can match on without eta
  (one declared with `pattern`, or a recursive one without a directive)
  refuses copatterns with Agda's message
  `Copattern matching is disabled for record R`.
- Termination checking adds Agda's guardedness parameter to every call
  matrix of a group that contains a field function under at least one
  recursive coinductive projection, and only under `--guardedness`. The
  corner of the matrix is `decr (projsCaller - projsCallee)`: the recursive
  coinductive projections that define the caller, less those that eliminate
  the call. A call in an argument of a function or a variable gets
  `Unknown`, as do all calls of a function whose type does not end in a
  datatype or record under `--without-K`. A call to a definition by
  copatterns is a call to each of its field functions, with the arguments
  in the same positions, as Agda's clauses for the fields are clauses of
  one function. The projections of coinductive records are opaque in
  structural comparison.

## Rationale

Agda's `TermCheck.compareArgs` computes the guardedness from projection
patterns, and `TermCheck.function` makes a call under a constructor count as
guarded only for a call to a record type (issue #5823); a call under a
coinductive record constructor is therefore not guarded, as the owned case
`ch42_coinduction/ex09_cons_not_guarding` shows. With the default cut-off of
0, `Order.decr` maps a positive difference to `Lt`, zero to `Le`, and a
negative one to `Unknown`, so agx's three orders represent the parameter
exactly. Without `--guardedness`, `withOrWithoutDotPatterns` does not accept
termination whose only evidence is guardedness, which is the same as leaving
the parameter out.

Agda's `isCoinductiveProjection True` counts a projection only when its
field type mentions a name of the record's mutual block. agx finds the block
by following the constructor types of datatypes and records from the field
type back to the record. Agda's occurrence graph also passes through
functions, so agx counts a subset of Agda's recursive projections: it can
reject a guarded definition that Agda accepts, never the other way.

Agda compares a projection elimination of a call with a projection pattern
of the caller (`compareProj`). agx leaves projection positions out of both
the rows and the columns. The remaining arguments keep their positions,
because every clause of a definition by copatterns takes all arguments of
the function before its projection; the only evidence lost is an earlier
field counting as smaller, which can only reject more.

A copattern leaf, rather than Agda's clauses with projection patterns,
keeps the existing case-tree compiler: each field is still compiled as a
function of its own by `Copatterns.plan`. Records with eta keep their
translation to the constructor applied to the field functions, which is
the same function there.

## Evidence

- Owned feature cases: `ch42_coinduction` ex01–ex15 except ex11 agree with
  Agda 2.8.0. ex11 (a copattern-matching lambda) is refused as before.
  `ch09_recordtypes/ex32_reject_copatterns_on_matchable` is no longer a
  wrong acceptance. `ch24_copatterns/ex12–13`,
  `ch23_withabstraction/ex14`, `ch43_sized_types/ex15`,
  `ch33_safe_agda/ex11`, and `ch09_recordtypes/ex33–35` now agree with Agda.
- Unit cases in `copatterns_test.ml` and `records_test.ml`: projection
  reduces and a value stays stuck otherwise; unguarded, re-projected, and
  argument calls are rejected; a non-recursive coinductive projection does
  not guard; a guarded mutual call through an ordinary function is
  accepted.

## Musical coinduction

`Agda.Builtin.Coinduction` is embedded with the other builtin modules. Its
header keeps upstream's `--safe` and `--guardedness` and leaves out
`--level-universe`, which agx refuses; agx allows the postulates of an
embedded builtin module under `--safe`, as Agda allows postulates that a
BUILTIN pragma then binds. As in `Rules.Builtin.Coinduction`, binding SHARP
turns the postulate `∞` into a coinductive record without eta whose
constructor is `♯_`, with both arguments strictly positive (Agda's
`defArgOccurrences = [Unused, StrictPos]`), and binding FLAT makes `♭` its
one projection, so `♭ (♯ x)` reduces to `x`.

`♯ e` checked against `∞ A` follows `checkSharpApplication`: a fresh
definition `♯-n` over the context whose one copattern clause is
`♭ (♯-n Γ) = e`, added to the termination group of the definition being
checked. `♭` always counts as a guarding projection
(`isCoinductiveProjection`). Each suspension is a different function, so two
suspensions of the same term are not definitionally equal, as the manual
warns. `♯_` without exactly one explicit argument, and `♯ e` where the
expected type is not yet `∞ A`, are refused as unsupported: Agda then checks
`♯_` as a constructor, which agx would evaluate eagerly.

## Copattern-matching lambdas

A pattern-matching lambda whose clauses project the result
(`λ where .hd → …`) is checked by the same copattern path as a function,
for records with eta too. The lambda's clauses run inside the enclosing
clause, whose termination group is still open, so its calls are checked
with the enclosing definition.

## Productivity model

Module `Productivity` of
[`termination.agda`](../../agda-oxide/semantics/elab/datatypes/termination.agda)
models a stream by its elements, `ℕ → A`, so every stream in the model is
total. A corecursive equation `xs = F xs` is guarded when F is contractive:
streams that agree on their first n elements are sent to streams that agree
on their first n + 1. It proves:

- `Fix.fixed`: over an inhabited A, a guarded equation has a solution,
  `solution`, whose element i is settled after i + 1 unfoldings.
- `Fix.unique`: any two solutions agree everywhere. So a guarded
  corecursive definition denotes exactly one total stream.
- `Nats`: `nats = 0 ∷ map suc nats` is guarded, and its solution has 3 at
  index 3.
- `Unguarded`: `xs = 0 ∷ tail xs` has the two solutions `0, 0, 0, …` and
  `0, 1, 1, …`, so it is not guarded.
- `Delay`: with ∞ as a record without eta, `♭ (♯ x)` reduces to x.

The `pragmas_test.ml` case "should check corecursion as the productivity
model" checks four programs with musical streams. `from n = cons n (♯ from
(suc n))` is accepted. `bad = cons 0 (♯ tail bad)`, unguarded in the model,
is rejected by the termination checker. `nats = cons 0 (♯ map suc nats)` is
guarded in the model but also rejected, because the call is an argument of
`map`: the syntactic check is incomplete with respect to the model.
`♯ (♭ t) ≡ t` is rejected, as each suspension is a fresh function. Pinned
Agda 2.8.0 gives the same four answers.

The model does not prove that a definition the termination checker accepts
is contractive. It omits the call matrices and guardedness parameter,
dependent and indexed coinductive types, copatterns, and sizes. It is a
specification proof about the stream model, and the test is a conformance
test on four programs, not a refinement proof about `termination.ml`.

## Open questions

- `INLINE` on a coinductive constructor turns a clause returning it into
  copattern clauses in Agda. agx refuses the pragma on such a constructor.
- A `let` definition used in a clause is substituted by Agda, possibly in a
  guarded position; agx counts its calls as unguarded.
