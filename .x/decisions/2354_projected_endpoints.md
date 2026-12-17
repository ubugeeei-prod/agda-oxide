# Prepare projected records for path endpoint comparison

[Measuring postponed equations](2352_transport_prefix.md) found
2,147,112 outstanding equations in Woset Simulation. Searching for
equal entries in the last 32 items could match only 1.52% by identity.
Most of the work had already happened by the time a comparison could
be postponed.

## Decision

When checking the result of an application against a path, look at
the inferred and expected endpoints together before subtyping. Follow
matching heads and projections in the existing operands. A projection
can hide arguments earlier in the spine. Stopping at that projection
missed the four relevant records in the first comparison.

An occurrence of `?m Γ .p` opposite `x .p` requests the
[existing typed expansion](0497_projected_record_metavariables.md).
Require the same field index and projection name. The metavariable
must have been created during this application, have its origin and
still be open. The nearest obligation must have the same token. Use
unique inference outside solution trials, operand capture and rewriting.
The type obligation must identify the record that owns the field.
The existing expansion checks the declaration and eta flag and
protects frozen and retained metavariables.

Only the constructor and fresh field obligations come from expansion.
In particular, nothing assigns `x` to `?m` from the matching projection.
The original subtype check must establish the path, including both
endpoints. There is no change to postponement, retry or result caching.
The elaborator has the necessary type information before conversion.
This works in all four ordinary modes and requires no runtime profile,
EvalJIT plan or RuntimeJIT change.

Charge the search to the module. Inspect raw operands without forcing
them, to depth five. Each endpoint has 64 visits shared between values
and projection steps, with up to four attempts to find the owning
obligation. Each attempt examines at most 32 recent obligations. These
bounds cover discovery. Checking the type and constructing fields
still pay the normal evaluator and elaborator costs. Exhausting a
search bound leaves the remaining work to conversion.

## Evidence and open question

The [measurements](../bench/history/2026_12_17_projected_endpoints/README.md)
show the first comparison returning in 43,489 steps with no equations
pending. The original had spent 48,765,232 steps just to enqueue the
first 2,097,152 equations. Short examples pay extra search steps.
The completed Cubical controls also show small instruction increases.

[ProjectedMap.check-endpoints](../../agda-oxide/semantics/elab/constraints/metas.agda)
transfers evidence for a predicate on two reconstructed packages to
the original packages by record eta. It assumes that evidence and does
not verify the implementation. The [executable cases](../../agda-oxide/semantics/elab/constraints/metas_endpoint_types_test.ml)
check the step boundary, missing eta, an unconstrained field and
inconsistent projections and dependent fields with unrelated carriers.

Simulation still runs out of fuel. Of 198 stack samples after assignment
65,296, 196 include renaming and 97 show a variable bound computation
inside renaming. In all 83 samples where the assignment frame is
visible, it calls the full-context renamer. A diagnostic reuse of
[the sparse table](1424_reopened_variables.md) there gets to the
first large quotation 9,766,846 steps earlier. Even with a budget of
600 million steps the assignment does not return. Keep this experiment
in the benchmark archive. What is being built after the last quotation
marker, and can it be avoided without weakening scope or occurs checks?
