# 1071. Compute transported identity proofs at closed endpoints

The winding tests in Cubical.Data.Equality.S1 eliminate a transported
reflexivity proof. The eliminator needs the corrected index, even for
a loop. Agda 2.8.0 rejects both the raw path shortcut for a cast and
the raw path shortcut for conversion back to a path.

Follow defineConClause in Agda.TypeChecking.Rules.Data and the clauses
printed by Agda.TypeChecking.Coverage.Cubical with
`-v tc.cover.trxcon:20`. Limit the reduction to extent zero, a fixed
carrier with identity transport, and a homogeneous identity family.
Check the full level and type telescope and the single nullary constructor.
A datatype with a Boolean tag in place of the level has the same indices
but cannot supply the level of a composition.

Use the checked signature and the first split of the case tree. The
endpoints must be the same closed point or type constant. In particular,
an arbitrary blocked function need not bind endpoints immediately before
its proof argument. Verify this position before comparing values.
Do not reduce sealed definitions or use this rule with active rewriting.

## Index correction

For a loop p at b, correct p at i by composing from b with walls
`~i ↦ b` and `i ↦ p j` along j. Conversion back to a path performs
the correction twice. Casting u in a family P first transports u in
the constant type P b, then transports along P of the corrected index.
Tests keep P neutral so that dropping either transport is observable.

For symmetry, compose from the reversed corrected path with both walls
at b. For transitivity the incoming proof must move backwards before
the result moves forwards. Sliding a previous index k along the constant
line composes from b with walls `~i ↦ k (~ j)` and `i ↦ b`. Each such
transport adds an empty composition. A previous empty composition on the
left adds three more operations, transporting the right argument in,
the result out and composing. Thus m outer compositions on the left
and n on the right produce 3m + n + 2. In particular, the twofold and
left-associated threefold examples produce two and eight.

Inspect at most eight nested calls and retain at most sixteen empty
compositions. Only discharge those compositions on concrete point
constructors of ordinary unparameterized, unindexed datatypes with
no fields or natural literal fields. Other targets stay neutral.
General indexed datatypes, variable endpoints, arbitrary motives and
general composition on datatype fields remain open.

See [the checks and timings](../bench/history/2026_12_13_index_transport/README.md).
