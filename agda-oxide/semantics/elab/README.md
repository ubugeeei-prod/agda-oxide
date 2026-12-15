# Elaboration

Turn concrete syntax into checked kernel terms. Elaboration resolves names and
mixfix operators, infers implicit arguments, compiles clauses to case trees,
and publishes a definition only after every check for it has passed.

## Source areas

Each directory holds the implementation, Agda models, and named tests for
its part of elaboration. The Dune library and test declarations are collected
in this directory.

| Directory | Responsibility |
| --- | --- |
| [Scope](scope/) | Context slots, name resolutions, module interfaces, sessions, and imports |
| [Options](options/) | Checker options, diagnostic warnings, and warning triggers |
| [Notations](notations/) | Mixfix operators, written syntax, and pattern synonyms |
| [Expressions](expressions/) | Name heads, bidirectional checking, binders, telescopes, and auxiliary functions |
| [Constraints](constraints/) | Kernel checks, metavariables, sizes, instances, indices, and generalization |
| [Clauses](clauses/) | Patterns, case trees, copatterns, abstraction, and definition bodies |
| [Datatypes](datatypes/) | Datatype and record declarations, positivity, and termination |
| [Declarations](declarations/) | Pragmas, rewriting, declaration blocks, and module applications |
| [Reflection](reflection/) | Quotation, reflected declarations, and metaprogram execution |
| [Driver](driver/) | Elaboration entry point, session orchestration, and proof controls |

## Modules

Each module is its own library with a safe model and named cases beside it.
A module depends only on those above it; later stages reach earlier ones
through a record of hooks in the elaboration state, never through global
references, so separate states share nothing mutable. The compiler checks
this: the interface of the checker is declared portable, which a module that
reads or writes shared mutable state cannot satisfy.

| Module | Responsibility |
| --- | --- |
| `context` | Slots, their names and values, refinement, hiding, closing |
| `interface` | What a checked module gives its importers, and whether its check saw anything else |
| `resolutions` | What written names resolve to, recorded for editor navigation |
| `session` | Elaboration state, scope entities, diagnostics, declaring names |
| `operators` | Mixfix resolution of raw applications, literals, sort subscripts |
| `indices` | Index unification for one constructor of a split |
| `sizes` | Sized types: size comparisons, subtyping by polarity, the size constraint solver |
| `metas` | Typed metavariables, level obligations, finishing a declaration |
| `instances` | Registration of instance candidates by their class, and instance search |
| `kernel` | A checker for kernel terms: generated types and goal candidates |
| `synonyms` | Pattern synonyms: matching arguments to parameters, expansion |
| `metaprograms` | `unquote`, tactic arguments, and macros: the TC interpreter and unquoting of reflected terms |
| `quotation` | `quoteTerm`: checked terms as reflected `Term` values |
| `heads` | What a name refers to, constructor overloading, sorts, record expressions, postfix projections |
| `synonym_terms` | Pattern synonyms read as terms |
| `binders` | Pattern binders: names for the fields of a bound record |
| `imports` | Opening modules, `using`/`hiding`/`renaming`, re-export |
| `notations` | `syntax` declarations: notations in scope under their operator name |
| `applied_modules` | Modules applied to arguments: a definition for each name |
| `expression` | Bidirectional checking, application, lambdas, function types, let |
| `patterns` | Patterns as constraints, clause heads, clause grouping |
| `clauses` | Clause compilation to case trees and coverage |
| `copatterns` | Definitions by the fields of a record result |
| `positivity` | Strict positivity of datatypes and records |
| `termination` | Call matrices from case trees for `lib/size_change` |
| `generalization` | Generalizable variables as metavariables, hidden and instance arguments |
| `telescopes` | Parameters of modules, datatypes, and records: generalized variables, patterns, openings |
| `definitions` | Signatures, function definitions, postulates |
| `datatypes` | Datatype headers, parameters, constructors, universe fit |
| `records` | Fields, projections, eta, record modules |
| `pragmas` | `OPTIONS` and `BUILTIN`, with verified arithmetic builtins |
| `display_forms` | Scope, variable use and recursion checks for supported `DISPLAY` forms |
| `rewriting` | `BUILTIN REWRITE` relations and checked `REWRITE` rules |
| `abstraction` | Abstracting a value out of a goal and context (`with`) |
| `auxiliary` | `with` and `rewrite` clauses as auxiliary functions |
| `declarations` | Declaration blocks, modules, mutual blocks, local blocks |
| `elab` | The session's module table and the entry point |

## Expressions

Checking is bidirectional. Hidden arguments are inserted as metavariables when
a function with hidden parameters is applied, and hidden lambdas are inserted
when the expected type has a hidden domain. An inserted metavariable remembers
the type its position requires; once solved, the type of the solution must
agree, which is what determines universe levels. Constructors take their
parameters from the expected datatype, so overloaded constructor names resolve
by type.

[Generalizable variables](../../../.x/decisions/0736_variable_modalities.md)
are checked in the preceding scope even if no signature uses them. At
each use, dependencies are fresh. An ordinary variable becomes a hidden
argument and an instance stays an instance. Both preserve erasure and
relevance.

[Instance search](../../../.x/decisions/0483_instance_search.md) follows
Agda's: the candidates of the goal's class are the context's instance
variables and the instance fields of its record variables, local and
visible global instances. Each is compared with the goal in an undone trial;
a sole survivor is used and its instance arguments are searched for in
turn, several wait until the goal is known better, and the overlap pragmas
and the search depth bound apply. Within an application the search waits
until the application has been checked. An irrelevant instance argument
still requires evidence before erasure.

An operator section, `(_+ 1)` or `(1 +_)`, is the function of the operand that
is left open. With the last operand open it is the operator applied to the
others; with the first open it is a lambda, checked against the expected
function type when there is one so that its result type still chooses between
overloaded constructors. In a pattern a name such as `_+` is only ever a
variable.

A `syntax` declaration puts a notation in scope under an operator name made
of its parts, with the fixity of the name it is declared for, and it is
imported, hidden, and renamed with that name. Using it applies the name to
the holes in the order of the name's arguments; a hole that the declaration
puts under a λ binds its name in the hole it is bound in, as `x` in
`Σ[ x ∈ A ] B`.

## Irrelevance

A binder written with a dot, `.(x : A)` or `.A → B`, and a record field
declared `.f : A`, are irrelevant. An irrelevant argument is checked like any
other and then replaced by one canonical value, so all irrelevant arguments are
convertible. An irrelevant variable can only be used inside another irrelevant
argument. Projecting an irrelevant field requires the unsafe
[`--irrelevant-projections` option](../../../.x/decisions/0734_irrelevant_projections_and_with.md)
at the use site, including for an imported field. The projection is allowed
inside an irrelevant definition or argument. The kernel stores the
canonical value in the field, so eta-equality does not compare it.
Clauses cannot match on an irrelevant
argument, except in the clauses that define an irrelevant field of the result.

## Clauses

A definition's clauses are elaborated together into one case tree. Patterns are
constraints of a pattern against a slot. The first clause decides the next
step: split a variable that a constructor pattern constrains, introduce the
next argument, or finish with that clause's right-hand side. A split unifies
the datatype's indices with each constructor's; a conflict rules the
constructor out, a solution refines the context, and an undecidable equation is
an error. A case that no clause covers is accepted only when a variable there
has no possible constructor. Clauses that no case reaches are rejected, because
they were not checked. With `--without-K`, reflexive index equations are not
eliminated.

Refinement never rewrites terms. A split or a solved index gives a slot a
definition and re-evaluates the values that mention it, so a leaf's body is a
term over every slot the tree bound.

`with` and `rewrite` move the rest of a clause into an auxiliary function. The
abstracted value is replaced in the goal and in the types of the clause's own
variables; variables it depends on come first, the rest follow it. The
generated type is checked again by a small checker for kernel terms before it
is used. With-clauses are clauses of the auxiliary function, matched against
the parent's arguments, so ellipses and repeated patterns need no special
case. `where` blocks and `let` definitions are lifted over the whole context.
Pattern-matching lambdas are checked in that context, then omit unused
captures when their checked type and decision tree can be strengthened.

## Declarations

Signatures, postulates (outside `--safe`), datatypes with parameters and
indices, records with constructors, fields and eta, nested and parameterized
modules, imports with `using`/`hiding`/`renaming`/`public`, `private`,
`mutual`, fixities, generalizable variables, and the `BUILTIN` and `OPTIONS`
pragmas the embedded library uses.

Record updates preserve the original type, including its parameters. The
elaborator checks fields in declaration order, projects omitted explicit
fields from the original value, and infers omitted hidden and instance
fields against the updated telescope.

A datatype must be strictly positive and its constructors must fit its
universe. With `--without-K` or `--cubical-compatible`, the type of each of
its indices must fit there too. A datatype in `Prop ℓ` is compared as
`Set ℓ`. Positivity is checked over a whole mutual group, including
forward declarations, records, and the functions the group defines: a
datatype is rejected when a path of occurrences from it back to itself
passes a position that is not strictly positive. A group of functions must pass size-change termination checking over
structural orderings before anything else may depend on it. Call arguments are
compared as written: variables, constructors, and solved metavariables are
looked through, and nothing is reduced. With `--without-K`, the only
parameters that count are those whose type, under its own arguments, is a
datatype or a record. Missing definitions, duplicate
definitions, unsolved metavariables, unsolved constraints, and goals are
errors. A module with `--allow-unsolved-metas` must still solve every
goal. The flag affects warning settings and conflicts with `--safe`.
See [decision 0818](../../../.x/decisions/0818_closed_solutions.md).

A `mutual` block declares every signature and datatype header in source order
before it checks any body. A `data` or `record` signature alone must be
followed by its definition in the same block, and a second signature for it is
a duplicate. Outside `let`, a definition cannot take the name of a variable
bound around it, such as a pattern variable of the clause that owns a `where`
block or a parameter of the enclosing module. A function's clauses may solve
metavariables its signature left open; a postulate's must be solved by the
signature alone.

The [implicit import of `Agda.Primitive`](../../../.x/decisions/0512_primitive_sort_scope.md)
opens `Set`, [`Prop` under `--prop`](../../../.x/decisions/0528_prop.md),
and `SSet` under `--two-level`. With `--no-import-sorts` the source must
import the sorts it uses. An explicit open can also bring `Setω` and
`LevelUniv` into scope. Numeric suffixes such as `Setω₁` and `Setω1`
resolve through the same scope as the base name.

`--level-universe` gives `Level` the dedicated sort `LevelUniv`. Among small
universes, a function into `LevelUniv` can quantify over `LevelUniv` only.
Without the option, `LevelUniv` reduces to `Set`. The option is coinfective,
so a module that enables it also requires it on its imports.

## Builtin bindings

A function is bound to an arithmetic builtin only if it has the builtin's
type and its clauses
satisfy the builtin's defining equations on open terms, because the kernel
then computes it on literals by machine arithmetic.

As in Agda, a builtin is bound at most once among a module and everything its
imports bring, so an import that binds a builtin differently is refused too.
Each datatype builtin must have Agda's shape, universe, and constructor count
before it is bound. Rewriting and `with … in` additionally need the
`EQUALITY` of `Agda.Builtin.Equality`; other relations that Agda accepts as
`EQUALITY` are refused there as unsupported.
[Builtin bindings](../../../.x/decisions/0457_builtin_bindings.md)

## Abstract and opaque definitions

An `abstract` definition unfolds only in the clauses of abstract definitions
of its module and of its submodules. An `opaque` definition unfolds only in
the clauses of the opaque blocks that unfold its block, directly, through a
parent block, or through an `unfolding` clause. Type signatures unfold
neither. Outside its scope, a sealed function withholds its case tree, so its
applications are stuck for good, and a sealed datatype hides its
constructors and its eta-equality. Switching scope discloses and withholds
the definitions; evaluation does not ask.
[Abstract and opaque definitions](../../../.x/decisions/0486_abstract_and_opaque_definitions.md)

## Coinduction

A `coinductive` record has no eta-equality: Agda ignores `eta-equality` on it,
and only the unsafe `ETA` pragma turns eta on. No clause can match on its
constructor. A function defined by the fields of a record without eta,
coinductive or not, is a `Copattern` leaf in the case tree: it stays stuck
until it is projected, and the projection runs the function of that field.
A record that clauses can match on without eta refuses such definitions, as
Agda does.

Termination checking follows Agda's guardedness. Each call matrix gets one
more parameter: the number of recursive coinductive projections that define
the caller less those that eliminate the call. A call in an argument of a
function or a variable is not guarded at all, and a call to a definition by
copatterns is a call to each function of its fields. The extra parameter is
evidence of termination only under `--guardedness`. Forcing a coinductive
value does not make it structurally smaller.

A pattern-matching lambda whose clauses project the result is defined by
copatterns like a function. Musical coinduction binds `∞`, `♯_`, and `♭` from
`Agda.Builtin.Coinduction`: `∞` becomes a coinductive record whose
constructor is `♯_` and whose field is `♭`. As in Agda, `♯ e` checked against
`∞ A` is a fresh definition by copatterns over the context, `♭ (♯-n Γ) = e`,
in the termination group of the definition that contains it, so `e` is not
evaluated until it is forced and a call in it is guarded by `♭`. Two
suspensions are equal only when they are the same one.
[Coinduction](../../../.x/decisions/0494_coinduction.md)

## Sized types

Under `--sized-types`, sizes are postulates that only comparisons relate.
Checking a term against its expected type is a subtyping check: function
domains are contravariant, a type former's size arguments are compared by
their polarity, `Size< u` is below `Size`, and a size `v` has type `Size< u`
when `↑ v ≤ u`. A size comparison that needs a metavariable waits until the
declaration is finished, when the size constraint solver of
`lib/size_solver` solves them under the bounds of the context and sets the
size metavariables left open to `∞`. Termination checking counts `↑_` as a
constructor and a variable of type `Size< u` as below `u` only where Agda
does: when a constructor pattern binds it or a coinductive projection
precedes it.
[Sized types](../../../.x/decisions/0535_sized_types.md) ·
[Size decrease in termination](../../../.x/decisions/0549_size_decrease_in_termination.md)

## Compatibility boundaries

The [feature matrix](../../../.x/fixtures/owned/features/README.md) compares
individual programs with pinned Agda. Check the examples when extending a
feature whose syntax is already accepted.

- [Run-time irrelevance](../../../.x/fixtures/owned/features/ch35_runtime_irrelevance/README.md)
  includes erased arguments and matching restrictions. The `@0` annotation
  requires [`--erasure`](../../../.x/decisions/0533_erasure.md).
- [Reflection](../../../.x/fixtures/owned/features/ch49_reflection/README.md)
  includes quoted names and terms. Generating a datatype with
  `unquoteDecl data` remains unsupported.
- [Rewriting](../../../.x/fixtures/owned/features/ch40_rewriting/README.md)
  includes linear rules. Both `--confluence-check` and
  `--local-confluence-check` are unsupported.
- [Cubical](../../../.x/fixtures/owned/features/ch45_cubical/README.md)
  covers paths and selected Glue computations. The circle and torus example
  reaches an unsupported path constructor.

Decimal and exponent literals require the active `FLOAT` builtin.
[Binary64 reduction](../../../.x/decisions/0775_float_literals.md) covers
ordinary arithmetic, comparisons, rounding and selected conversions.
Other unsupported cases include `INLINE` on a
coinductive constructor, and nested mixed projection clauses.

The [without-K cases](../../../.x/fixtures/owned/features/ch32_without_k/README.md)
exercise reflexive equations and ordinary constructor injectivity.
[Linear index fields](../../../.x/decisions/0210_linear_constructor_indices.md)
let a split skip equations already determined by the indices. The
[nested equality probes](../../../.x/decisions/0742_health_index_injectivity.md)
show why a split must also account for index generalization.

## Evidence

Each safe model proves laws of a small model of its module: for example
soundness of a bidirectional checker for simple types, that abstracting a
value and putting it back restores a goal, and that grouping with-clauses
loses none. None of them proves that this elaborator is sound or complete for
Agda. The named cases compare outcomes on sources; every rejection is asserted
together with its reason.
