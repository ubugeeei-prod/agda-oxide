# Core terms and conversion

Own the core term language, its values, evaluation, conversion, and the
metavariable store. Elaboration produces these terms; nothing here reads
source syntax.

| Module | Responsibility |
| --- | --- |
| [`term`](term/) | Terms, values, case trees, the state and its stores, limits |
| [`eval`](eval/) | Evaluation, case-tree matching, level normal forms, quoting |
| [`rename`](rename/) | Pattern spines: the positions of a metavariable's arguments, and renaming a value into a solution |
| [`unify`](unify/) | Conversion, pattern unification, postponement, sort comparison |
| [`print`](print/) | Terms as text for diagnostics |
| [`core`](core.ml) | Compatibility interface for clients of the original combined module |

## Following a call

Start at the qualifier in the calling file. In
[`unify_conversion.ml`](unify/unify_conversion.ml), the binding
`module Spines = Unify_spines` points to [`unify_spines.ml`](unify/unify_spines.ml).
Likewise, [`eval_identity.ml`](eval/eval_identity.ml) calls
`Operands.force_operand` from [`eval_operands.ml`](eval/eval_operands.ml).
The map from a short name to its source is local to the caller.

Across domains, use `Term`, `Eval`, `Rename`, `Unify` or `Print` directly.
For example, the term for `f x y` is `Term.App (Term.App (f, x), y)`.
The prefix `V` marks an evaluated value. A `Term.Lam` has a body in
the syntax tree, while a `Term.VLam` holds a closure with an environment.

## Representation

Terms use de Bruijn indices. Values use levels, shared closures, and reversed
elimination spines. Constructors do not store datatype parameters. Functions
defined by clauses evaluate through a case tree: `Bind` takes an argument,
`Split` branches on a slot's constructor, `Bound` defines a slot, and `Body`
is a term over all slots. A lambda applied to several arguments at once
takes each further argument directly into its environment when its body is
another lambda, without building the intermediate closures. A match on a
neutral value stays stuck; a match
blocked on a metavariable or an undefined function is retried when that
blocker is resolved. A stuck value records what it waits for, also when the
wait is inherited from a stuck argument, so it is never run again while
nothing has changed, and every retry costs a step. A split on an eta record never blocks: fields are bound
to projections.

Rewrite rules apply where an application stays stuck: for a postulate, a
function without clauses, and each stuck exit of a case tree, the rules of
the head are tried newest first. A rule matches first-order linear patterns
and waits for a metavariable it needs. Forcing a constructor also consults
[linear constructor rules](../../../.x/decisions/0658_linear_constructor_rewrite_heads.md)
when present. A rule can be admitted yet fail to reduce if the matcher lacks
the [erased parameter bindings](../../../.x/decisions/0662_check_constructor_rewrite_parameters.md)
needed for a complete substitution.

Naturals have one representation. After the `NATURAL` builtin is bound, `zero`
evaluates to a literal and `suc` of a literal folds. Arithmetic builtins take a
literal fast path and otherwise fall back to their clauses. Overflow of machine
integers is refused as a resource limit, never wrapped.

Universe levels are maxima of atoms with offsets. `_⊔_`, `lsuc`, and `lzero`
evaluate to this normal form, so level equality is structural. A function type
whose codomain level depends on its bound variable lives in `Setω`.

Conversion starts with an untyped structural comparison, with eta for
functions and for records that have eta. When this fails on checked types,
`Unify.equate_types` can use a common head's telescope to
[compare arguments at their domains](../../../.x/decisions/0586_compare_neutral_spines_at_their_types.md).
This lets `refl` establish `g x ≡ g y` for a variable `g : ⊤ → Bool` and
variables `x y : ⊤`. The [singleton test](../../../.x/decisions/0235_eta_for_nested_singleton_records.md)
also follows relevant fields of nested eta records.

Unification solves pattern equations for metavariables and
postpones equations it cannot decide; it never guesses. The arguments of a
pattern are distinct variables, and a projection of a variable counts as a
variable of its own, so a family applied to `fst p` and `snd p` is determined
as a function of two arguments. Postponed equations are
retried until none makes progress, and a definite failure reports the equation.

Evaluation steps, recursion depth, globals, and metavariables are bounded.
Exhaustion raises `Resource_exhausted`, distinct from `Mismatch`.

## Evaluator modes

`ag2o check --eval-mode reference|cached|native|projection FILE` selects
how the checker evaluates terms. The default is `reference`. The
`cached` and `native` modes share evaluator and unifier optimizations,
including [partial argument comparison](../../../.x/decisions/1010_partial_spine_replay.md).

Both modes recognize Boolean case trees whose leaves
return global types. On the eighth concrete call to an eligible cached
plan, `native` attempts to generate a [word selector](../../../lib/word_select/word_select.mli)
for the two IDs. If generation is unavailable, cached selection still
works. [The evaluator](eval/eval.ml) verifies the proposed ID against the
current leaf before evaluating the target in its current environment.
Open, blocked, opaque and rewrite-sensitive applications follow the
ordinary evaluator. Every accepted shortcut charges the reference
body step. See [the selector guards](../../../.x/decisions/0955_installed_family_calls.md).

Projection mode specializes an applied case tree that splits on a concrete
constructor and returns a local variable. It resolves variable aliases when
preparing the plan, then reads the selected value directly from the current
arguments or constructor fields. Builtin Nat literals can supply the predecessor.
Partial and extra applications, blocked heads, active constructor rewrites, and
computed aliases use the reference evaluator. The same body step and depth
check apply. This mode interprets the plan inside the kernel.

The [experimental EvalJIT compiler](../../jit/eval/README.md) has its own
driver. Selecting `native` in the installed checker does not load the
experimental compiler. [RuntimeJIT](../../jit/runtime/README.md) runs checked
programs after checking succeeds.

## Pattern inverse ownership

The inverse of a metavariable's argument spine is borrowed scratch. `invert`
returns it in the caller's local region, and `rename` accepts it locally. The
interface prevents the inverse from escaping into the persistent term or
metavariable store. Binder extensions are also stack allocated. Rename into a
persistent term before installation, so no installation callback is needed.
Persistent solution terms remain on the GC heap.

Position lookup returns `int or_null`: misses and found positions need no option
wrapper. Lookup, membership, and full-context recognition carry checked
`zero_alloc strict` contracts. An allocation regression exercises 100,000
inversions and lookups over a reversed context. It covers raw rigid arguments;
forcing arbitrary semantic values can still allocate. Local scratch still uses
memory, reclaimed on region exit, and is not a total process-memory bound.

The signed-key lookup proof establishes equivalence with boxed lookup for all
tables, including duplicate and negative keys, proves that a reported position
comes from a matching entry, and bounds visits by table length. These are
algorithm-level theorems, not automatic refinement of native source or a proof
of the whole solver. The full-context identity path is linear. A raw rigid
spine with 32 to 4,096 arguments can use a dense local inverse when its
context addresses at most four slots per argument and at most 4,096 slots
overall. Initialization is linear in the context and spine sizes. Each
subsequent rigid lookup takes constant time. Projections, forced arguments,
and out-of-range contexts use the general association-table inversion.
The dense cell model proves agreement with the association table, including
duplicates and absent levels. See the
[allocation and timing evidence](../../../.x/bench/history/2026_12_10_dense_inverse/README.md).

The safe model proves the laws of `⊔` that the level normal form assumes. It
does not prove this evaluator, conversion checker, or solver sound for Agda's
type theory.
