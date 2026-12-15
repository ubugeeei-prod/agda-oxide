# Instance search does not depend on the order of the table

Agda solves an instance goal with the one candidate that fits. When several
fit, it drops each candidate that an overlap rule lets a more specific
candidate beat, such as an `OVERLAPPING` instance with a more specific
type. It also treats candidates that are the same instance as one. Any
other remainder is an ambiguity error. The instance table follows
declarations and imports, so a rule that depends on its order makes the
answer depend on how a program is arranged. This record states an
order-independent rule and lists where Agda and agx differ from it.

Module `InstanceChoice` of
[`instances.agda`](../../agda-oxide/semantics/elab/constraints/instances.agda) takes
three parameters: whether a candidate fits the goal, whether one candidate
beats another, and whether two candidates are the same. Sameness must be an
equivalence. A candidate survives when it fits and no fitting candidate
beats it. `search` answers none, the unique survivor up to sameness, or
ambiguous. The module proves:

- `search-unique`: a unique answer fits, is not beaten, and is the same as
  every other survivor.
- `search-none`: when the answer is none, no candidate survives.
- `search-ambiguous`: two survivors that are not the same give an
  ambiguity.
- `order-independent`: two tables with the same candidates, in any order
  and with any repetition, give agreeing answers: both none, both
  ambiguous, or the same candidate up to sameness.

`InstanceExamples` evaluates the rule. Two fitting candidates are
ambiguous. An overlapping candidate wins in either order, but does not
settle a third candidate it does not beat. One candidate reached twice is
unique, and a candidate that does not fit is ignored.

The model omits how fitting is decided, including unification,
postponement on unsolved metavariables, and nested instance goals. It also
omits the `INCOHERENT` pragma and the exact specificity test behind
`beats`. This is a specification proof about the model, not a proof about
`instances.ml`.

## Differences from Agda and agx

The overlap rules landed in `0418b737`
([0483_instance_search](0483_instance_search.md)), shortly before this
record. The first version of this record said that they were still in
progress. The instance lane reports that Agda's `dropSameCandidates` and
`resolveInstanceOverlap` work incrementally and are not fully independent
of order, and that `instances.ml` follows them:

- `dropSameCandidates` keeps the first survivor and drops only the run of
  candidates equal to it. Because any candidate that is not equal to the
  first makes the result ambiguous, this gives the same outcome as
  `classify` here, which requires every survivor to be the same as the
  first. The two can differ only in which equal candidate is chosen, or
  when Agda's equality test is not transitive.
- The overlap rules are applied while candidates are inserted one at a
  time. If a candidate is dropped before it can eliminate another one, the
  result can depend on order when the overlap relation is not transitive.
  This model instead drops a candidate whenever any fitting candidate
  beats it.
- An irrelevant goal takes the first survivor without checking for
  ambiguity. The model does not cover irrelevant goals.

These differences were reported by the instance lane and come from its
reading of Agda's source. This record has not reproduced them with pinned
Agda. [Decision 0502](0502_overlap_insertion_order.md) proves that a
transcription of Agda's procedure is order-independent when its overlap
relation is transitive, and gives a counterexample otherwise. So `order-independent` is a property
of the model's rule, not a guarantee about Agda or agx.

## Conformance test

The `instances_test.ml` case "should choose instances as the instance
choice model in either order" uses only cases where the two rules agree.
An `OVERLAPPABLE` general instance loses to a specific one whichever is
declared first. A second specific instance makes the goal ambiguous,
since the rule does not settle two specific candidates. Pinned Agda 2.8.0
accepts the first two programs and rejects the third with unsolved
constraints. This is a conformance test on three programs, not a
refinement proof about `instances.ml`.

agx rejected one form that pinned Agda 2.8.0 accepts. In a parameterized
module it could not infer the type of `none ≡ ambiguous` from the
constructors of a datatype declared in that module. The proof writes
`_≡_ {A = Result}`.
