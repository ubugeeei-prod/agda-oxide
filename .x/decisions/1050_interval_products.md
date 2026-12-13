# Preserve shared arguments and enumerate interval products once

The [measurements](../bench/history/2026_12_13_interval_products/README.md)
cover three costs in ordinary checking. The motivating case is
`isWeaklyExtensional≺` in Cubical's Woset.Simulation. After
[composition recovery](1042_composition_objects.md) the enclosing conversion
still retries. At 100 million steps 405,181 transport comparisons at the
selected origin used 22,152 pairs of substitutions under the observer's
identity criterion. Comparing the syntax of their bodies gave just 42
pairs among 405,178 completed observations. A table keyed by the original
body objects loses this distinction. Even a repeated body and substitution
do not establish a judgment about the whole transport. Its universe, face,
base, scope and solver effects still matter.

Keep the rules in the common evaluator. These results require no runtime
profile, CPU selection or EvalJIT state. Follow Dependent JIT Language
Specification v0.1 §§6.2, 6.4 and 9.4–9.5 and
[the conversion conditions](1006_woset_conversion.md). There is no cache
of comparison outcomes, pending constraints or solver actions here.

## Keep interval work proportional to what is demanded

Keep the [free De Morgan model](0498_interval_conversion.md). First push
negations inward while building sums and products with an explicit work
stack. In a second walk keep the unfinished product and pending alternatives.
Emit completed clauses in left-major order. A branch of a sum can share
the prefix built before the choice. Keep duplicate occurrences, the
empty clause and the empty form distinct. The two-literal case emits
its answer directly. Charge visits and copied output. Distribution can
still require exponential output and exhaust the budget.

For sufficiently large rigid forms, index each right clause under one of its
least frequent signed literals. Every covering left clause must contain that
literal. Mark the literals of each left clause once, then check all the
literals of candidate right clauses against its stamp. A stamp never escapes
this comparison. Use separate entries for positive and negative occurrences,
even if both occur in one clause. Keep the existing comparison on small
forms, general atoms, rewrite rules and captured operands. An empty right
clause always covers. The existing decisions on postponement and mismatch
are unchanged.

Allocate a dense index for at most 65,536 levels, bounded also by the
number of input literals. A balanced map handles sparse levels. The same
bound applies when building a face assignment. Preserve the reverse order
of first occurrences. Only an endpoint assignment can drop a conjunction
with opposing signs. Retain the caller's distinct policies for blocked
atoms and check all blockers before filtering kernel face maps.

Indexing one long rigid clause and matching disjoint singleton clauses are
linear on dense levels. Sparse lookups take logarithmic time. When many
right clauses have the same pivot, comparison can still require many
candidate checks. Every attempted membership test consumes a step.

## Preserve sharing through three consumers

1. Extend the [constructor solution read](1025_constructor_solutions.md)
   to applied definitions. Only a full identity inverse in a Cubical check
   with no active rewriting or operand capture can use it. A completed
   subterm at one level can be reused for the same value at that level,
   within this one read. The scope and occurrence checks stay active.
   Restore depth on an inconclusive read and let renaming decide whether
   the equation can be solved. Depth and fuel failures propagate.
2. For a binary definition call, the same application object can occupy
   both argument positions. It is evaluated twice consecutively under
   precisely the same environment. Evaluate it once and pass the same
   value twice. Do not share across calls or different environments.
   Keep the original paths under rewriting and operand capture.
3. A predicate looking for calls or pending metas may revisit the same
   child after eight primary probes with identical hashes. Keep the most
   recent rejected insertion for this one traversal. The entry requires
   both physical identity and binder level. Only completed negative reads
   can be reused by the predicate. Use the same policy for ordinary
   Cubical quotation outside capture and rewriting. Keep the existing
   [wider overflow](0985_face_collisions.md) for sibling faces.

On a shared type argument, each of these consumers could independently
recreate the cost of a tree. Track their work separately from fuel and
cumulative allocation. The measuring patch stays outside the production
dependency graph. The executable regressions bound fuel, heap allocation
and visits and check negative cases. They do not establish implementation
refinement of the Agda interval model.

## Open questions

Which fresh instantiations account for most of the repeated partial
application checks? Compare the arguments of equivImplicitΠCod-fst and
isom-fun, particularly the base and projected record line. Preserve the
difference between an inspection, a solving comparison and an obligation
to revisit an equation. Woset still runs out of steps, and live bytes at a
single interruption cannot predict peak memory or completion time.
