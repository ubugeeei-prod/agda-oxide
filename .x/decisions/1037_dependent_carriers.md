# Pass declared carriers and compare captured graphs

Follow the [argument experiment](1028_woset_arguments.md) in the
ordinary elaborator and evaluator. The [measurements](../bench/history/2026_12_13_dependent_carriers/README.md)
separate initial construction, subsequent conversion and the next
postponed equation. No EvalJIT artifact, source location or workload
name selects a reduction.

## Avoid two type holes and their levels

In the embedded Cubical signature, the four arguments of the equivalence
type give the two levels and two carriers needed by equivFun. For a
named producer applied to two visible arguments after leading ordinary
hidden parameters, or a unary local function with rigid captures,
inspect the result of its Pi telescope before expansion. Limit the
global telescope to 16 binders, local captures to 32 and the template
to 128 visits. Require the actual builtin heads. A user-defined family
can discard its parameters. Equal heads alone do not justify inversion.

Check the producer arguments and its Kan conditions. Substitute their
syntax into the declared parameters. Evaluate those parameters in the
same environment used for the producer's result. Compare the two
telescope domains in order and check the operand against the resulting
domain in the ordinary application checker. If the domain test fails,
keep the checked operand and let ordinary implicit insertion run.
No inferred solution or conversion result is published by the shortcut.
The original argument obligations, including unsolved goals, still
belong to the checker.

This uses the declaration as typing evidence. The template scan checks
scope and eligibility. It does not establish the absence of indirect
dependencies. An argument can itself have outstanding obligations.
There is no dependency scan through the local q or the unfinished Iso
body for the omitted holes because these holes never exist. Actual
assignments still use the usual scope, occurrence and type checks.
The retained application uses ordinary syntax with shared argument
subterms. It has no pointer back to the temporary semantic environment.

Move open levels on lambda binders with the template, including when
lifting an argument beneath a binder. Applying this to reflected syntax
as well failed at Displayed.Record:227 on a withheld reflection.
Opt in only for the checked carrier substitution. Leave rewriting,
operand capture, generalization, erasure checking and sized types on
their original paths.

## Avoid opening equal copies

A second comparison can have two separately evaluated copies of a
large dependent argument. Before opening lambdas with identical binder
and code objects, establish reflexivity by comparing their environments
as graphs. Require the same constructors, rigid and flexible heads,
blockers, projection identities, levels and recursively identical
captures. Use the entire environment. A free-slot mask alone does not
describe arbitrary binder annotations. No solution lookup, reduction
or erased-argument comparison contributes to a hit.

Use the existing Cubical conversion scope and its entry-state guard.
Start after 4,096 steps. Delay another attempt by 256 steps after a
miss. Charge each traversed edge or nonidentical value. Stop the
attempt at 65,536 steps or 256 nested values, respecting remaining
depth. After 96 steps, use 2,048 buckets of up to 16 completed pairs
each. Keep only subgraphs costing at least eight child steps. Require
both identities even after a hash match. A miss resumes ordinary
conversion. Exhausting the actual resource budget propagates. Clear
all pairs on return or exception. A fork starts empty. The table
stores immutable structural facts only, never solver judgments.

## Next boundary

The Dependent JIT Language Specification v0.1 §§4.4, 6.2, 6.4, 9.4,
9.5 and 14.7 motivate the separation between observing a head, solving
a typed hole and reusing temporary inputs. The next Woset retry needs
the endpoints and intermediate object of a composition. Can the
checked projections determine these parameters without inverting an
arbitrary defined relation? The explicit-argument controls locate this
cost. They give no license to guess a missing object or to admit an
unfinished declaration.
