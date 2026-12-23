# EvalJIT for checker operations

Link `agx-jit.eval` and use [`Eval_jit`](eval_jit.mli) in the driver
that owns the checker. A caller working directly with `Term` or `Eval`
also declares `agx-semantics.term` or `agx-semantics.eval`. See the
[package overview](../README.md) for the split from program execution.

## Execution path

```text
live operation → prepare a plan → interpret at its original site
                       │                      │
                       │                      └─ bounded feedback → guarded version
                       └─ price selected schedules → emit → compile and load
                                                           │
current solution and environment → guard → interpret or enter shared code
                                     └─ miss → ordinary evaluation
```

The caller chooses the execution tier independently of specialization.
A plan can use a guarded version in the interpreter. The same plan can
also become a function in a compiled batch. Neither an observation nor
a decision to compile validates an invocation.

The [Woset driver](../../../.x/bench/history/2026_12_15_eval_jit_edges/README.md)
observes solutions and owns the decision to compile, load and run
the emitted OxCaml in a private process. Each invocation reads the
current open environment. The [installed checker](../../semantics/core/README.md#evaluator-modes)
has a separate Boolean selector and no dependency on this library.

Use the reference evaluator to check reductions, including blocked
outcomes and resource failures. Direct adoption of generated results
in these trials uses TrustedEval. Its compiler and loader enter the
logical trusted computing base. Differential tests exercise that trust
boundary. They do not implement CertificateEval.

### Components and ownership

| Stage | Component | Lifetime |
| --- | --- | --- |
| Recognize a head and arity | [`Rules`](rules.mli) | A worker's bounded directory for one preparation batch |
| Validate the solution and bind a schedule | [`prepare`, `interpret`](eval_jit.mli) | One original site, with fresh inputs on every call |
| Observe how an argument is used | [`Edge`](#observe-the-producer-of-one-argument) | One bounded window per site, then at most one specialized alternative |
| Skip repeated construction of a Glue line | [`Glue`](#skip-a-repeated-glue-opening) | Three openings per active evaluation or conversion |
| Open a path against a rigid Glue face | [`Glue_opening`](#open-the-left-path-of-a-glue-comparison) | One opening and up to two path functions per inspection |
| Elide unused projection inputs | [`Projection_inputs`](#specialize-the-inputs-of-a-projection) | 32 syntax entries per read-only scope |
| Reuse the quoted body of a projected face | [`Glue_readback`](#read-back-a-projected-face) | Four slots per inspection with weak references to the inputs |
| Reuse a private fresh-level search | [`Transport_bound`](#reuse-a-private-transport-bound) | Up to 96 versions in one record-line scope after solving |
| Reuse a transport comparison prefix | [`Transport_prefix`](#specialize-repeated-transport-comparisons) | One counter per inspection, up to 20 versions after admission |
| Fuse a datatype opening with conversion | [`Projected_family`](#fuse-a-projected-family-opening-with-conversion) | One five-integer version per inspection |
| Reuse a successful partial comparison | [`Partial_spines`](#reuse-a-successful-partial-application-comparison) | Up to 64 weak argument pairs in one read-only inspection |
| Price residual dispatches | [`Residual`](#price-the-work-left-by-earlier-versions) | Up to two windows per rule, inspection and set of earlier versions |
| Select sites, shared schedules and whole bodies | [`Admission`](admission.mli), [`Demand`](demand.mli) | Per-worker costs and budgets, separate from the evidence for a reduction |
| Emit straight-line OxCaml | [`Batch`](eval_jit.mli) | A batch of functions paired with their plans by the driver |
| Specialize rigid levels | [`Rigid_level`](rigid_level.mli), [`Rigid_maximum`](rigid_maximum.mli) | Observed input patterns, with bindings local to one activation |

At a prepared full-slice site the driver supplies a continuation for
the ordinary evaluator. A site miss leaves checker state untouched.

```ocaml
let run_site plan st supplied ~ordinary =
  match Eval_jit.interpret plan st supplied with
  | This value -> value
  | Null -> ordinary ()
```

Here `ordinary` resumes the original operation without re-entering the
hook. A local shape miss inside a valid plan uses the ordinary
application at that point. A blocked value is a result. A resource
exception propagates with the state at exhaustion. Retrying either as
a site miss would repeat work.

## From an observation to a call

1. Create one `Eval_jit.Rules.cubical st` per compilation batch. This
   binds the current PathP and transport IDs. Other heads may opt into
   an existing operation with `Rules.register`. A missing binding,
   duplicate or unsupported key never displaces another declaration.
2. At a full slice `?m v(n-1) … v0`, give `prepare` the observed solution
   object, the meta ID and the actual environment length. The compiler
   rechecks that object and follows the lambda binders. It accepts
   lengths 2 through 32 and requires an empty closure environment.
   For a global head, its ID and operand count select at most one action.
   The current definition must independently justify that action.
3. Keep the returned plan with that exact site. Drop the rule index
   after preparing the batch. `interpret` guards and executes the plan.
   `Null` requests ordinary evaluation with untouched state.
4. For the native experiment, compile `emit plan` and pass the resulting
   function the checker, the current environment and `operands plan`.
   The caller must check site identity and `valid plan st ~arity` before
   execution, with the actual length and exclusive evaluator access.
   Keep code and its operand table paired. Invalidate the pair when
   leaving that evaluator. Direct adoption requires TrustedEval. A
   failed compilation or guard uses ordinary evaluation.

## Apply functions from the current environment

Pass `~slot_calls:true` to `prepare` to also consider solved bodies like
`f x` and `f (g x)`. Every function and the final argument must be a
variable in the applied slice. Reject captures, projections, other
residual syntax and chains longer than eight applications. This rule
is separate from the directory of global heads.

For `f (g x)` a plan keeps the slot of `f` as its site parameter. Its
shared instructions contain the slots of `g` and `x`. The evaluator
reads `x`, calls the current `g`, then calls the current `f`. All
applications go through `Eval.apply`, including any blocking or resource
failure. No expression can capture the copied slice, so both execution
paths read the caller's cells directly. The solution identity and
scope guards still apply. A change of function value needs no new code.

Price `Rules.Apply` separately from global applications. Two sites with
different outer functions and equal remaining instructions can pay for
one shared function. The [Woset measurements](../../../.x/bench/history/2026_12_15_eval_jit_slot_calls/README.md)
separate these savings from recording, dispatch, compilation and loading.

## Observe the producer of one argument

Use `Edge.create` on a prepared `f x` or `f (g x)` plan. Keep the
profile in that worker's site slot. Call `Edge.record` before evaluation
until it returns true, then stop sampling. It spends one visit on every
attempt, even when a guard misses or no fuel would be charged. A fixed
three-by-three table counts the possible transitions at entry.

| Producer | Identity consumer | Capturing consumer | Other consumer |
| --- | --- | --- | --- |
| Read a slot | Forward its value | Skip the read | Ordinary plan |
| Extend a rigid, axiom or datatype spine | Forward the extension | Skip the extension and its argument read | Ordinary plan |
| Apply any other function | Forward its result | Ordinary plan | Ordinary plan |

A capturing consumer here has body `Var k` for positive `k`.
`Edge.select` prices a strict majority with `Admission.estimate` against
the existing interpreter. Supply measured incremental prices and a
forecast in whole observation windows. A tie or an unfinished window
keeps the original plan. A selected plan uses the same interpreter and
batch interfaces. Shared code distinguishes ordinary, forwarding and
discarding schedules even for identical slot numbers.

On each invocation, first recheck the site. A test on the live outer
closure establishes how its successor uses the argument. The slot
cells and closure body are immutable. Only a read or a verified pure
extension can disappear. For an identity, run the producer first and
check entry depth before returning its result. On a local guard miss,
execute the ordinary applications once. Never reuse a captured value
from another call. See the [Woset trial](../../../.x/bench/history/2026_12_15_eval_jit_edges/README.md).

## Skip a repeated Glue opening

Use [`Glue`](glue.mli) for a zero-extent transport in one
`Eval.with_record_lines` activation. This interpreted version crosses
several evaluation sites. It is independent of the full-slice compiler.
On Woset, different solved metas create fresh lambdas over the same
operands. Opening one of them builds a dependent Glue type. Its consumer
sometimes needs only two branch bodies and inputs already in the caller.

1. Keep one `Glue.create ()` per active scope and worker. Discard it
   on return or exception. A fork starts empty. Keep the scope's
   fixed globals and original solution state. An equal solved count
   in a later scope cannot validate an earlier plan.
2. Run the ordinary face and family selection, record lookup and
   fresh-variable bound first. On the zero face with no further
   arguments, try `Glue.run` at the opening. A hit completes transport.
3. On `Null`, call `Glue.observe` once. It performs the original
   application and force. Continue ordinary classification with the
   returned line regardless of whether an observation was installed.
   The driver must veto a stateful opening. The
   [private driver](../../../.x/bench/history/2026_12_15_eval_jit_glue/trial.patch)
   watches access to nested lines, variable bounds, family promotion,
   demand discovery and flexible scrutinee recording.
4. Only a literal pair of endpoint faces, a checked forward projection,
   a shared partial union and constant captured level and base type
   qualify. Retain the source syntax, guarded operands, branch bodies
   and binding locations. Discard the opened line and transport result.

Keep one entry for a path passed in a variable and two for other
openings. A lookup checks one class, at most two guards. Each guard
visits up to 48 syntax nodes, 16 environment cells and eight path
arguments. It requires the same fresh point, scope, solution stamp,
modes, primitive evidence and demand state.

### Route a computed path after a miss

If the driver has a second rule for nested openings, call
`Glue.dispatch` in place of `Glue.run` at the same zero-extent site.
It returns the transport result and an optional argument from the
existing direct-path test in an unboxed pair.

- A hit completes the transport. A direct path or an unrecognized
  wrapper yields no hint. In those cases skip the second rule.
- On `#(Null, This path)`, the driver can pass the live syntax to
  [`Glue_opening.projected_candidate`](glue_opening.mli) without
  reopening the family. It tests the shape `((r.1 x y).0) w` in
  constant work and reads no environment cells. Count survivors
  before the trial's dynamic guards.
- Check the current family, primitive, operands and eligibility
  before any specialized operation. A decline resumes the ordinary
  opening once. After entering a nested call, retain its result
  and resume from that point. Discard the hint at this opening.

The [dispatch experiment](../../../.x/bench/history/2026_12_16_glue_dispatch/README.md)
keeps this selector off the general record-line path. The driver owns
the trial and its admission policy. The installed checker is unchanged.

### Which inputs can change

Start with all source reads and every cell used to rebuild a branch.
Omitting a syntactically unused cell is safe only if the continuation
also has no use for it. At a successful `f (PathP.apply … path i)`
opening with an identity lambda `f` and a fresh interior point, the
path reduced before the evaluator needed the level, family or endpoints.
A stuck application would have retained the eliminator. The guard can
therefore check the identity body and the path's dependencies, subject
to the ordinary `Eval.glue_inputs` capture requirements.

- A computed path still needs its live cells. For a copattern receiver
  used only by a head projection, allow a fresh rigid wrapper around
  the same single bare rigid argument and the same checked head.
- A directly supplied, partially applied function may have a fresh
  wrapper and list. Check its head and every application operand by
  identity. Use this route only when those arguments supply the entire
  branch environment in order. Read them from the current spine.
- Otherwise use the ordinary slot guard. Unavailable bindings decline
  installation. Matching branch inputs alone cannot establish which
  reduction produced them or what it cost.

### Charging and resumption

Require the observed opening fuel and at least the original available
depth. A driver that measures the full nested peak during observation
may instead supply `peak_depth`. Then the required headroom is the
peak minus the entry depth. On insufficient headroom the ordinary
path determines the failure site.

Charge the exact opening cost. The ordinary continuation rebuilds
fresh branch bindings and runs the kernel's endpoint selections, forward
map, base transport and centre projection. The [opening model](glue.agda)
derives agreement of reconstructed inputs from agreement on the
selected slots. It assumes a chargeable prefix. See the [opening tests](glue_test.ml)
and [input measurements](../../../.x/bench/history/2026_12_15_eval_jit_inputs/README.md).

### Specialize both endpoints

At installation, [Glue_centre](glue_centre.ml) checks whether the right
endpoint returns the transported value for **every** current base. It
follows the checked bodies and solved metas available in this activation.
All captured values start opaque. The argument to the fibre proof gets
a distinct marker. The analysis must find that marker after projecting
the first field twice. It accounts for discarded fields as well. It
stops at 256 visits across the expansion, with at most eight arguments
per call. An unfamiliar operation, case split, unobserved demand site
or unresolved meta leaves the ordinary continuation in place.

A successful analysis supplies a tick count and a conservative depth
bound. `Glue.endpoint_plans` counts resident openings with this evidence.
The evidence supports two levels of specialization.

- With the centre alone, execute the ordinary left branch and transport.
  If the remaining budget covers the right branch, charge its exact
  cost and return the transported value.
- With a left pair of variables, a captured two-field equivalence and an
  applied record as the constant type, the checked projection identifies
  the forward function. Apply it to the **current** base at the ordinary
  depth. Build the neutral transport directly with fresh level and type
  lines and a fresh application spine. Reuse no previous result.

A low budget before an operation takes its ordinary path. If the forward
call consumes too much fuel for the right endpoint, resume just that
endpoint. A blocker remains part of the live value and any failure of
the forward call propagates. Never restart a hit.

The [centre model](glue_centre.agda) proves the projection and charge
step given the symbolic result. The [tests](glue_centre_test.ml) and
[workload comparison](../../../.x/bench/history/2026_12_15_eval_jit_endpoints/README.md)
exercise the recognizer and resource exits. The installed checker has
no observation hook.

## Specialize repeated transport comparisons

A neutral record transport can survive several partial applications.
Each comparison can open its universe and type families before it
reaches the changing base. The [private driver](../../../.x/bench/history/2026_12_15_eval_jit_warmup/warmup.patch)
considers pairs of unprojected transports with lambda families during
a long read-only inspection.

Start each inspection at [`Transport_prefix.Warmup.cold`](transport_prefix.mli).
On an eligible visit, compare the levels and then the families as
usual. Feed the fuel difference to `completed` once, excluding the
faces and bases. Ignore nested candidates. A failure or a cost outside
1 to 64 ticks resets the run. This needs one integer and retains no
operands. After 32 consecutive short comparisons, create an empty
table on the next eligible visit. No warmup sample can become a hit.

For the rest of the inspection, call `Transport_prefix.read` with the
ordinary comparison. A miss runs it exactly once. On either path, still
compare the current faces and bases in order. A completed prefix can
specialize later visits at the same level with the same ordered operands.
A closure can be rebuilt around the same binder, body and environment.
A fresh singleton list must hold the original cell. The two sides must
also preserve the physical equality shortcuts.

If either lambda body is a variable, use the same four-entry ring at
every binder level. Otherwise select one of two eight-entry rings by
level parity. These selectors only choose where to look. Check the full
key, including the exact level, on every hit. Each version keeps four
operand references whose reachable graphs may be large. Lookup never
traverses those graphs.

Start at the newest installation and stop at the first empty slot or
after a full turn. A miss can replace the oldest entry only after a
successful observation. Hits never move entries. This keeps at most
80 direct operand references per admitted inspection.

Only a completed read of 1 to 64 ticks with a trusted depth bound can
install. Count the headroom required by bounded syntax and capture
walks too. A failed capture test temporarily suspends graph comparisons.
Do not install across that transition or charge a prefix when the
policy would change during the read. Reject stateful observations.
A hit spends the recorded ticks. A tight budget takes the ordinary path.

The read-only inspection retains any prior request for a solving
replay. Discard all versions before leaving that inspection. Solving,
standalone reads and other evaluator modes keep their ordinary paths.
The [specification](transport_prefix.agda) assumes a stable key and
a completed read. It also models the remaining warmup samples and
fallback at any search limit.
[Native tests](transport_prefix_test.ml) and
[workload comparisons](../../../.x/bench/history/2026_12_15_eval_jit_retention/README.md)
exercise the guards. This remains a private TrustedEval experiment.

## Fuse a projected family opening with conversion

Use [`Projected_family.read`](projected_family.mli) in a stable, read-only
inspection to defer a datatype application on the right. The
[original Woset trial](../../../.x/bench/history/2026_12_15_projected_family/README.md)
calls it after choosing the fresh value in `Unify.unify_lambdas`.

For either direction, call `select ~left ~right` only when the enclosing
[projection scope](#project-a-path-before-building-the-lambda-environment) has a body
candidate. This constant-time hint prefers the right side. On `Null`
take the ordinary path without allocating a profile. Otherwise pass
the selected side, both original closures and the same fresh value
to `read_on`. Supply `Unify.same_projected_relation_under` and the current
inspection's conversion at the next binder level. Keep its replay flag
live. The [Simulation trial](../../../.x/bench/history/2026_12_16_projection_consumers/README.md)
runs this dispatch after the earlier Glue rules.

Both directions share one window of 32 eligible visits. Reserve each
visit before recursing. Eight matching single-step successes identify
the datatype, field index, projection and two rigid levels. Retain
only those five integers and the counters until the inspection ends.
Never retain a closure, environment or equality result.

The selected body must be `D u u (r.field) (λ x → body)`. Check the
live datatype, scope and inputs on every call. Require an unsealed
datatype in native, unique inference without rewriting, demand or
operand capture. The captured receiver and parameter have indices
`0 < r < u ≤ 32` in the body. Walk the environment once and peek at
only those two cells. A short environment or unavailable input
declines before opening anything.

Once a version is ready and the selected input passes, try the same
bounded syntax and input guards on the partner. Both applications must
match the same five observations. A miss keeps the one-sided rule. A
hit can defer both openings without a second profile.

All readers use the same `relation_guard`. It receives the selected
body and original environment, the point and the checked receiver.
The partner is an unboxed triple of body, environment and optional
point. `Null` describes an already opened closure. `This fresh` leaves
the point unbound. `deferred_left` keeps the original comparison order.

For each deferred relation, slot 1 names the point. Other captures at
index `n` read the original environment at offset `n − 2`. A positive
receiver index `r + 1` allows the guard to reuse the checked rigid
value. If the deferred applications use different receiver positions,
pass zero to disable reuse in both environments. An opened closure
always uses its own list. The [kernel rule](../../semantics/core/unify/unify_spines.ml)
checks rigid values and projection aliases and restricts captures to 1–32.

- `Ordinary` opens right then left. A failed child always propagates.
- `Fused` checks the relation once and charges one conversion step.
  The live opening supplies the required depth slot. If both openings
  are deferred, enter and leave one frame to record the same depth
  bound. Omit the spine, projected argument, inner closure and list
  extension for each deferred application.
- `Resumed` constructs each deferred value from its own inputs and
  compares once, left against right. With exhausted fuel, keep the
  ordinary conversion failure. Never retry a completed opening.

The [capture model](../../semantics/core/unify/unify_spines.agda)
checks the shifted indices given a valid saved receiver. The
[experiment](../../../.x/bench/history/2026_12_16_family_captures/README.md)
compares each decision with the previous materialized guard.
The [Agda model](projected_family.agda) assumes the kernel rule on
live inputs and an inert opening. [Native tests](projected_family_test.ml)
and [paired cases](projected_family_pair_test.ml) check the evaluator,
argument order and failures. The [paired experiment](../../../.x/bench/history/2026_12_16_relation_residual/README.md)
reopens every deferred pair and checks the ordinary judgment. The
private drivers use TrustedEval. The normal checker stays independent of EvalJIT.

## Reuse a successful partial application comparison

The experimental Woset driver uses [`Partial_spines`](partial_spines.mli)
inside an existing read-only conversion inspection. When two occurrences
of the same definition still await an argument, comparison may descend
through both spines and their captured environments several times. Keep
a successful read for the rest of this inspection. Resume the current
continuation on a hit. A miss runs the ordinary comparison once and
keeps its mismatch handling.

1. Allocate the owner lazily after field observation has started. Bypass
   solving, requests for replay, live nested observers and changes to
   the evaluation context. An observer already disqualified by an effect
   cannot publish its own evidence. The driver can reuse a read under
   that observer if it propagates the peak within the hard depth limit.
   Discard the owner on exit or rollback.
2. Publish only completed reads costing at least 196,608 steps after
   ordinary lambda reuse and earlier specializations. Require unchanged
   effects, solutions, pending work and balanced depth. Admit up to 32
   eliminations per side. Four entries share each of 16 buckets. New
   observations evict the oldest collision. Keep both argument lists
   weakly so the table alone cannot keep their environments alive.
   Collection of either key turns that entry into a miss.
3. Match the definition, binder level and **both** ordered argument
   graphs, including closure code and captures. Give the caller's graph
   check 512 steps per side. Decline on uncertainty or an unobserved
   operand. Check the saved price and depth margin before a probe.
   Charge the probes plus one step on success and propagate the
   translated depth bound. Remaining fuel can differ.

The [measurements after scoping depth peaks](../../../.x/bench/history/2026_12_17_inspection_peaks/README.md)
separate ordinary reuse from the remaining benefit of this table.
Garbage collection can change hit counts and fuel consumption.

The [Agda model](partial_spines.agda) fixes the interpretation of the
inputs and proves that a matching successful read preserves the
continuation under that assumption. The private TrustedEval driver
owns the graph comparison and evidence for a read without effects.
The [original experiment](../../../.x/bench/history/2026_12_17_partial_spines/README.md)
checks those obligations by replaying each hit in a separate inspection.
The installed checker does not install this hook.

## Reuse a path before building its arguments

The [TrustedEval experiment](../../../.x/bench/history/2026_12_17_argument_cost/README.md)
installs [`Path_sources`](path_sources.mli) on the selected right path
during a projected family inspection. The existing `Path_calls` table
starts empty on each opening. A source table spans those openings and
ends with the inspection. The normal evaluator and RuntimeJIT have no
dependency on this experiment.

1. Force the point and dispatch the endpoints as usual. At an interior
   point, try the selected path expression once before evaluating any
   of its arguments. Always resume forcing, point application and
   projection with the current point.
2. For `((r.f x y).g z)`, peek at the four live values and compare
   both field numbers and both projection identifiers. This allows
   differently placed binders. Try the forwarding rule below for
   applications. The fallback requires the same syntax object and
   every environment cell. Require physical identity
   except for bare rigid variables at equal levels. Limit each walk
   to 32 cells and never force a suspended operand for a key.
3. Run a miss once under a depth mark. The driver must veto effects,
   dependencies outside the fixed inspection, and incomplete marks.
   Only performance scratch may vary. Require unchanged solver,
   definition and evaluator guards, balanced depth and unchanged
   line count. Keep four completed observations per kind in insertion
   order, each costing at least 256 ticks.
4. Require fuel for the recorded cost and space for the relative
   depth rise. Merge the translated peak and charge one lookup tick.
   Earlier scratch reuse changes the cost of recomputation. In
   particular, a hit can change progress under a fixed step limit.
   The experiment does not promise identical exhaustion points.

### Follow solved inputs through one function

For an environment `vs` of width `n`, recognize
`f v(n-1) … v1 (m vs) (k vs) vj`, where each meta receives all
variables in descending order. Check both solutions at lookup. Each
must reduce by taking exactly the supplied lambdas and selecting a
variable in positions 1 through `n-1`. Require the same range for
`j`. Compare the callee, width, ordered slot numbers and outer inputs.
Neither the two meta numbers nor the fresh `v0` affect this call.

Only after an expensive successful observation, inspect the callee.
Require exactly `n-1` plain bindings, a single function application
with at most eight arguments and no call retention or demand sites.
Each argument must directly read a binding or select it through a
solved meta. Compute a mask over the outer inputs and add all three
surplus arguments. Stop before opening the next function. If any
check fails, compare every outer input. Both cases borrow the same
environment tail for the lifetime of the entry. The
[measurements](../../../.x/bench/history/2026_12_17_path_inputs/README.md)
compare copying selected inputs and keeping separate plans.

[The Agda laws](path_sources.agda) cover the four projected reads
and agreement on a set of live positions under fixed pure operations.
The driver separately replays hits in a diagnostic build.

## Reuse a completed call inside a path opening

The private TrustedEval driver can use [`Path_calls`](path_calls.mli)
when a projected family still needs an ordinary right opening.
Keep one profile for an inspection. Enter `within` only for a computed
path with a live projection consumer. Each opening starts without
results, even if the previous opening selected the same callees.

1. During the first opening in each group of 128, try every eligible
   case-tree body without surplus arguments. Record a completed call
   at two ticks or more, or at one tick for an application. Applying a
   neutral function can build a full spine within the body tick. A plain
   variable read at that price stays with the evaluator. Only an actual
   second use promotes the callee for the remaining openings.
2. On a later opening, check the selected number before reading any
   operands. The first matching call still has to run. To reuse its
   result, require the same owner, solution count, callee, physical
   body, demand depth and identical values in all environment cells.
   Peek at most 32 cells. Decline suspension, capture, rewriting, line
   reading and inference modes other than `Unique`.
3. On the second opening, observe projections after the case hints
   take effect. Projecting a rigid blocked record can involve forcing
   it, reversing its spine, building arguments and entering a field
   helper. Reuse that sequence only
   for the identical record, field, projection and demand depth with
   the same evaluator guards. Require 1–32 ready application cells
   and a positive charge. Record identity lets a hit skip the
   spine traversal after checking the shape on capture.
4. Estimate the extra benefit from the reversed list cells. A tick
   may already belong to a reused case body. In the sample, credit the
   spine length on a hit and debit three list cells per installation
   for a nine-word entry. Saturate the balance at ±256 and select
   positive balances. Check the number before building the observer.
5. The driver supplies an exact peak and vetoes observations that
   consulted mutable state. A veto also reaches enclosing calls. Keep
   this signal independent of the Glue observer so that training does
   not disable an earlier specialization. While a transport prefix is
   recording, let it observe the ordinary call. After a veto, the
   prefix still blocks nested prefix samples. A path may then reuse
   its own completed children. Preserve the veto and the enclosing
   depth mark on both exits.
6. On reuse, debit the original fuel and translate the peak to the
   current depth. Update the block bound and propagate the peak.
   Insufficient headroom or fuel leaves the failure to ordinary
   evaluation. Release the 32 case slots and 16 projection slots
   on either exit. Only integer hints survive between openings.

A case hit needs O(environment width) identity checks. A projection
hit takes constant work. The [Agda model](path_calls.agda) assumes a fixed evaluator,
a completed pure result and equal inputs. It proves the value, remaining
fuel and translated peak under the two budget witnesses. It also
models the maximum mark on return to a vetoed prefix and shows that
one combined charge preserves exhaustion and remaining fuel. [Native cases](path_calls_test.ml)
exercise the guards and resource failures separately. This version
requires explicit activation in a checker driver.

## Open the left path of a Glue comparison

Use [`Glue_opening`](glue_opening.mli) inside a read-only lambda
comparison. Open the right closure first, as in the evaluator. An ordinary
successful comparison of two six-argument Glue types can teach the
driver a left body of this form, with `v0` the fresh point.

```text
vk (pathApply l A a b (f vn … v1 (m vn … v0) (m' vn … v0) vw) v0)
```

1. Call `observe` with the left closure and both results. It recognizes a
   straight sequence of binds ending in a body and two solved projections.
   Save a single plan in the inspection. It references syntax and the case
   tree, with no captured operands, previous result or cost trace.
2. On a later candidate pass the current point, left closure and already
   opened right to `run`. Check the code, tree, primitive definitions,
   solution bodies, scope and consumer again. The prefix has at most
   32 captured slots. Use `Eval.peek_operand` to reject a suspended
   cell before spending fuel. Today all operands are ready.
3. On `Null`, instantiate the left once. On `This x`, continue conversion
   with `x` even when it is stuck or has a different head. Propagate
   exceptions. Discard the plan on rollback, a change of earlier rules
   or exit from the inspection.

On a hit, read the witness and projected slots in evaluator order and
bind the captured prefix directly. This skips two spine walks, collection
of the prefix into a temporary argument list and dispatch through the
bind nodes. The fresh binding list and live path body still cost O(n)
plus the work of the body. Keep the original depth and fuel operations.
Run bound searches, nested transports, forcing, path application and the
consumer on the current state. Only the stuck continuation builds the
level, family and endpoints.

The [model](glue_opening.agda) proves slot selection through a common
continuation. [Differential tests](glue_opening_test.ml) cover live
changes and resource boundaries. The driver still has to price the
candidate on all reached dispatches, including negative guards.

### Dispatch from a variable head

The kernel checks for projected relations before opening two lambdas.
When the left application has a variable head, use
[`Glue_opening.candidate`](glue_opening.mli) in that same match.
It recognizes `vk (f v0)` against `g (λ x → body)`. It inspects only
the outer syntax, allocates nothing and establishes no equality.
Keep the existing capture checks, warmup and completed comparisons.
Reserve a residual ticket for each remaining visit to this branch
before inspecting observers, testing a plan or running either side.
Measure the cost of the shared match separately over the whole check.

An installed plan can also handle the following right body when
the fresh point is rigid.

```text
primGlue vu vu A (max (neg v0) v0) (λ p → T) (λ p → e)
```

Try `open_right` before ordinary right instantiation. Check the live
primitive definitions and the repeated level slot. A suspended level
declines before charging. On a hit, build the two closures with the
current environment, spend two steps on the neutral interval operations,
evaluate `A` normally and assemble the retained spines directly.
This avoids three temporary argument lists. Work outside the base is
bounded by one lookup in the first 32 captured slots and fixed syntax.

On `Null`, instantiate the right once. Pass the resulting value to
`run` and keep it through a left miss. The ordinary comparison still
owns the answer. The trial credits only a normally completed left hit,
even when both openings succeed. A decision to drop bypasses both.
The [right-side model](glue_opening.agda) checks spine order and fuel
for an arbitrary base and comparison. The experiment keeps the
installed checker independent of EvalJIT.

### Apply a partial path to the current point

An opening can yield different partially applied functions. The caller
can give `run_with_paths` a single `Glue_opening.paths ()` for the
inspection. Share it across replacements of the opening, within the
same earlier rules. Passing `Null` leaves path application with the
ordinary evaluator.

After a successful application returning Glue, keep at most one target
for an identity consumer and one for a projection. Check the current
function, case tree and consumer again. Bind at most 32 ready arguments
directly from the spine and supply the current point last. A guard
failure resumes at path application with the path already evaluated.

For an identity, run the leaf as usual. For a projection of a saturated
two-field constructor with no demand sites, run the second and first
operands in that order and return the requested field. This saves the
pair and its immediate elimination. Both operands, their exceptions,
and bound searches remain live. Revisit this rule if constructor
arguments can be suspended. The [tests](glue_opening_test.ml) vary
inputs, projection, demand sites, case tree, fuel and depth.

### Read back a projected face

After a left hit, let conversion check the prefix and choose the face
as usual. A driver can use [`Glue_readback`](glue_readback.mli) where
the kernel would quote a projected branch, evaluate it in an endpoint
environment, and apply it to erased evidence.

1. Own one table in that read-only inspection. Select one slot by
   endpoint and field. Require the current fresh variable at the
   expected level, the same branch code, projection and four live
   captures. Inspect cells with `Eval.peek_operand`. A cleared weak
   reference is a miss.
2. On a miss the observer performs ordinary quotation once. Veto
   recording on any effect, external dependency or unknown depth.
   Publish a lambda body only after the application returns. Limit the
   source and residual bodies to 256 nodes each, counting open levels
   on binders. Limit the observed quotation to 64 steps.
3. On a hit check the remaining depth and fuel, charge the original
   quotation and instantiate the residual body in the **current**
   environment. The caller compares both endpoint images in the
   original mode, including any request to replay with solving enabled.
   Discard the table on rollback, an inspection or rule change, or a
   change to globals or solutions.

The [model](glue_readback.agda) assumes a valid observation and proves
resumption and projection under those premises. The [tests](glue_readback_test.ml)
exercise the guards, collection and resource exits. In the
[Woset experiment](../../../.x/bench/history/2026_12_15_glue_path/README.md)
these two options are independent. Only the existing left opening
earns residual credit.

## Specialize the inputs of a projection

A path consumer can select the first field and still depend on the
effects of evaluating the second. Look inside both evaluations for
calls whose checked projection uses only its record. The useful
runtime information is the current code of each solved metavariable
supplying the projection parameters.

Call [`Projection_inputs.dispatch`](projection_inputs.mli) at the
ordinary application entry with the four-argument head, its environment
and the already evaluated record. Require an empty surplus. On `Null`,
continue with the same record. Count `Hit` only after a projection
returns. Discard the worker's table at the end of the inspection.

In the Cubical driver, wait until the existing projected Glue dispatch
has prepared a path in this inspection before creating any projection
history. A prepared path predicts repeated work elsewhere in the same
scope. It never certifies a field call. The driver can bypass the hook
entirely while waiting. No new per-call history is required to decide.

The index uses the last parameter's meta number. A collision replaces
one entry. The first visit observes the source and a second visit can
prepare it. Each parameter must apply a solved meta to slots `n−1 … 0`
with `2 ≤ n ≤ 32`. Recheck the source, current field tree, evaluation
mode, all four solution bodies and readiness of the longest prefix
before executing anything. No plan keeps a record, closure environment
or result. The meta bodies read only the slice. A function found there
can read its own live captures.

Two recent indices let the worker avoid walking the four applications
and the last parameter slice on a repeated call. Consult the current
table at each index and require physical identity of the whole head
with a prepared source. This recovers the global number and table slot
in constant time. A miss uses the original lookup. Update the indices
after the live guards pass and before executing a potentially nested
call. A collision or invalidation immediately replaces what that index
can find.

The [routing experiment](../../../.x/bench/history/2026_12_16_projection_guards/README.md)
found repeated plans with different environments. Keep checking the
current global, mode, solutions and operands on both routes. The
readiness walk remains linear in the widest slice.

* Drop unused pure constructions, including lambdas and products with a
  variable domain. They spend no steps. The next live body or the field
  itself must perform the same depth check.
* Evaluate supported applications and projections right to left on
  current slots. Preserve their frames, observer effects and failures.
  No accepted live body can capture the caller's binding cells.
* Enter the field frame, pay its tick and project the current record.
  A resource exit propagates immediately.

The [schedule model](projection_inputs.agda) assumes this classification
and proves the order, slot reads and depth checks agree. The
[tests](projection_inputs_test.ml) exercise the native guards and
resource exits. The [Cubical experiment](../../../.x/bench/history/2026_12_16_projection_inputs/README.md)
installs the hook only in a disposable TrustedEval driver.

### Discard the result of a live call

The [follow-up experiment](../../../.x/bench/history/2026_12_16_live_inputs/README.md)
specializes the remaining work inside an accepted projection. The
current function or primitive determines what can be omitted.

* Enter a variable lambda and read the current capture if it selects
  one. A lambda returning another lambda still needs its depth check,
  but the fresh closure cannot escape. Use ordinary application for
  other bodies, including captures beyond the 32-slot bound.
* Recheck each global definition. A successor on a bare rigid only
  constructs an unused level. Skip a maximum only when
  [`Rigid_level.holds`](rigid_level.mli) finds the same bare rigid
  object on both sides. Distinct bare rigids with equal identifiers
  still cost two ticks per maximum, one for the membership test and
  one for insertion. Preserve forcing on every miss.

Preparation recognizes two schedules with exactly two live inputs.
Adjacent functions on a common ready argument can share the two
frame entries if both bodies select variables. Read the right
capture first and propagate any failure inside the lambda frame.
Two syntactically identical maxima can share one successful guard.
If a group fails its guard, execute the individual operations once
each in their original order. No new table or cross-call result
cache is needed.

### Project a path before building the lambda environment

Use [`Projection_inputs.has_body_candidate`](projection_inputs.mli)
to select the closure entry once per evaluation scope. Start with ordinary
instantiation. After each `Prepared` event, check the hint until it becomes
true. The table sets it on the first plan for adjacent calls with both
functions in the tail and room for the path arguments. It stays set until
the table is discarded. A replacement can make an offer fruitless, so the
entry still checks both recent slots and every current operand.

The experimental driver tries [`instantiate`](projection_inputs.mli) on
single closure applications in that scope. It leaves general lambda
application alone. On `Null`, use ordinary instantiation with exactly the
same closure and point. No frame was entered. On a hit, the specialization
enters and releases the lambda frame. An evaluator already inside a lambda
can instead call [`resume_body`](projection_inputs.mli) before binding the
point. That caller owns the frame and any surplus applications. Both
entries propagate resource failures without retrying.

Use the two recent indices from field dispatch. Only a matching plan
for adjacent calls can qualify. Check the current solutions, both
variable closures and their selected captures in the unextended tail.
The fresh point must be a bare rigid. The same tail can recur with
many different points. Keep no reference to it between entries.

The record argument must be a saturated path application. Check the
current primitives, the level maximum, lambda family and endpoint
variables. Distinct singleton levels can share one bare rigid atom.
In that case forcing and both comparisons are free even when the
offsets differ. The path must have three ready arguments and a current
four-bind tree returning variable one. Applying the point therefore
selects the most recent saved argument.

Pay the path tick, enter and charge the selector, check both input
frames and project the selected record with the current field. This
avoids the point binding, level result, family closure, argument lists
and selector bindings. The [schedule model](projection_inputs.agda)
covers this order given the guard assumptions. The [native tests](projection_inputs_test.ml)
also exercise failed guards, capture changes and resource exits.

## Reuse a private transport bound

A transport chooses a fresh point above every live rigid level in its
family. A solve inside a record-line scope disables the shared bound
table. Each subsequent search starts with empty private scratch.
[`Transport_bound`](transport_bound.mli) specializes a completed search
only in that interval. An active shared table has observable reads and
writes that affect the cost of later searches.

1. Keep one owner in that scope with fixed globals and evaluator.
   Invalidate the ordinary observer before dispatch. Exclude trials,
   rewriting, operand capture and nested observations. Discard the
   owner on exit, rollback or any change to the fixed context.
2. On a miss run the ordinary search once. Supply a conservative peak
   depth. Veto any unaccounted force, effect or dependency. A clean
   search costing at least 256 ticks may install a version with its
   answer, fuel, depth margin and solution, meta and demand counters.
3. Look up the body in eight buckets of twelve versions. Check body
   identity, binder policy and live captures with weak references and
   `Eval.peek_operand`. Check all captures when the evaluator does.
   Bound each recorded environment or argument list to 16 slots.
4. The private table ignores the first 256 visits. Only the root
   lambda and its first live child may match rebuilt wrappers. Accept
   a rigid point at the same level, a lambda with the same code and
   live inputs, or the same definition with at least three ordinary
   arguments. Require identity for descendants and later siblings.
   Their sharing can change the number of ticks even for equal values.
   For each rebuilt closure also guard the index of the first live cell
   that ended the walk at a [shared identity suffix](../../../.x/decisions/2439_identity_environments.md).
   Copying the list can keep every operand identical while changing that
   index. Store the index or an absence marker, never the environment.
5. On a hit check fuel and depth, spend the observed ticks and return
   the level. Continue opening the current family with the live base.
   Any failed guard leaves the entire search to the evaluator.

The [model](transport_bound.agda) relates two early visits under an
explicit observation premise. The [tests](transport_bound_test.ml)
exercise aliasing, eviction, collection and budget boundaries. The
[trial driver](../../../.x/bench/history/2026_12_15_glue_bounds/README.md)
checks these observations against ordinary evaluation independently of
the existing admission rules.

## Price the work left by earlier versions

Use [`Residual`](residual.mli) when an interpreted rule can
already run behind its ordinary guards. Its trial measures the additional
work the rule actually removes with the preceding versions in place.
[Demand](demand.mli) still owns the decision to generate new code.

1. Price a fixed number of dispatches once per rule. Include the cost
   of checking the rule in the saving per successful use. Price all
   other reached dispatches at their marginal overhead. Reserve a
   setup allowance for the trial and activation. Use one work unit.
2. Start a tracker for one inspection and one set of earlier versions.
   Reserve a ticket with `enter` before testing the candidate. An
   operation skipped by a previous hit never enters. An operation
   reaching this dispatch that fails a cheap filter is a miss.
3. On `Observe`, try the guarded rule. Use `credit` on the same tracker
   once, only after completing a real saving. A guard match by itself,
   an exception or a fallback earns nothing. A nested entry invalidates
   the enclosing ticket. Charge only the work removed by this rule.
4. On `Drop`, release the candidate and detach the hook. On `Keep`,
   stop counting and continue checking every semantic guard. Replace
   the whole trial on a change of earlier versions. End the lifetime
   with the inspection, including on failure.

A driver with a prior recording can first use `Residual.forecast`
to price the entire rule before attaching a tracker. Use only a full
observation for the same workload, configuration and earlier rules.
Include all nonempty starts and restarts. The observation must continue
trying the rule even where a local trial would have stopped.

```text
offer = credited × saving_per_hit − (reached − credited) × extra_per_miss
        − starts × setup
```

Only strictly positive offers can enter `Admission.select`. The
shared fee still belongs to that selection. Use local trials for
the selected rules. Discard old observations on policy or input
changes. The [Woset experiment](../../../.x/bench/history/2026_12_15_residual_admission/README.md)
compares local decisions with this optional first step.

For a window of width `w`, the first profitable hit count `h` satisfies

```text
h × saving_per_hit > (w − h) × extra_per_miss + setup
```

Pricing uses a binary search over the existing one-window estimate.
Reject unrepresentable counters and products before searching. The
window just completed settles on the next entry, allowing the last
ticket to earn credit. The first loss ends observation. Continuing
requires two full windows above break-even, a conservative forecast
for one more window. Incomplete windows never grant continued use.
Pricing is O(log w) once. Tracking costs O(1) space and constant
work per dispatch for at most two windows. No comparison operands
or evaluation results enter the tracker.

For [`Projected_family.Trial`](projected_family.mli), count each
lambda comparison reaching the dispatch after the inspection delay.
Call `Trial.skip` for a rejected shape or a busy observer. Otherwise
call `Trial.read` with the same inputs as `Projected_family.read`.
Only `Fused` can earn credit. A ready shape can still be unprofitable.
When transport starts observing prefixes, replace the family trial,
including its shape profile. This policy neither alters conversion
fuel nor creates evidence for equality.

### Collect a prior in the current pass

Use [`Residual_sample`](residual_sample.mli) to observe the same population while the checker
already has work to do. Keep one stream per worker, rule and configuration
of earlier hooks. Do not mix histories from different inputs or settings.

1. Call `Residual_sample.enter` on every residual dispatch, before any cheap filter.
   Set `first` at each nonempty start, including when a preceding version
   becomes active. Starting a new profile does not rewind the stream.
2. Use a single guarded execution for the current trial and any due probe.
   Credit only a completed direct saving on the current ticket. Continue
   probing after a drop. A prefix truncated at rejection cannot represent
   the suffix.
3. On normal completion call `Residual_sample.review`. Use `Try offer` to enter
   selection for a later comparable run and `Withhold` to leave the rule
   detached. For `Undecided` use the usual policy without a prior. Discard
   the stream on failure, cancellation or rollback. The report contains
   scheduling information only.

Stride one is a census. At a power-of-two stride `s` up to 1,024 the
stream picks one position in each block of `s` entries. Even and odd
blocks move their offsets by +5 and −7 respectively between pairs. Each
visits all residues once in `s` pairs. The seed sets the initial position.
The two projections multiply each lane's hits in complete pairs by
`2 × s`. For the lower projection charge every remaining entry as a miss.
For the higher projection credit the whole tail. Price all restarts in
both. Require at least 32 pairs and a full rotation for sparse decisions.
Only strictly positive lower projections can offer a rule. A nonpositive
higher projection withholds it. These are heuristics. Correlated inputs
can fool both lanes.

The stream has nine integer fields. Entry and credit allocate no heap
blocks. The number of scheduled probes is at most `ceil(reached / s)`.
The dispatch count still costs constant work per entry.

For projected families create `Projected_family.Sampled` with
`~trial:(Some policy)` to collect during a local trial or with
`~trial:None` to probe a withheld version. Call `Sampled.enter` once,
then call `Sampled.read` only if `ticket.#attempt` and the usual outer
guards hold. Otherwise use ordinary comparison. Always train the bounded
shape profile on the initial eligible openings, even between probes.
Retain that profile for the current inspection after a drop. Discard it
at restart and on both exits. No closures, values or comparison results
survive in the stream.

### Share history across indexed alternatives

Use `Residual_sample.Shared` at a dispatch with a bounded
index that can select at most one matching candidate. Keep the order
of up to `Admission.max_sites` slots fixed. One dispatch reaches a
prefix of that order. Earlier hooks that eliminate the whole dispatch
create no entry. Use separate streams for unrelated populations.

* Call `enter` once with the selected slot or `skip` once on an index
  miss. Set `first` at the first dispatch of each phase. Initially
  charge all slots. A nested dispatch makes the previous entry a full
  miss, so a delayed return cannot retract work across recursion.
* Keep the original guards and execute the selected candidate at most
  once. If collecting for an inactive candidate, allow its bounded
  training and probe whenever `due` requests it. Either the group or
  the selected slot can request a probe. A direct hit earns credit
  only on schedules that actually selected it.
* Call `finish` on **every** direct saving, including unsampled ones.
  The inclusive `last` index is the winner if the hit bypasses all
  later work. Use the final index for a common population. On a
  fallback or resumed comparison leave the full miss in place.
* Use `review` to price a slot or `review_group` to price a single
  dispatch shared by all slots. For the group, supply the total
  startup allowance per phase and the cost of one lookup per dispatch.
  This counts a common hit once. The group offer overlaps its members.
  Never pass both to a selector that assumes independent savings.

Two bounded Fenwick trees count short dispatches and short phases by
the last slot reached. For slot `i`, subtract stops before `i` from the
global count. This recovers its own sample position even when earlier
alternatives shortened the stream. For setup fees, count a phase
according to the highest slot reached by any dispatch in it. The
current phase contributes to the report without closing it.

For `k` slots, preparation and storage are O(k). Index misses and
common arrivals take O(1) work. A short exit, a phase ending early or
a selected slot affected by previous exits takes at most O(log k).
No hot operation scans the slot array or allocates on the heap.
Reviewing one slot takes O(log k) at most. The group review takes
O(1). For one candidate use the simpler `Residual_sample` stream.

`Projected_family.Indexed` tries this protocol on 31 receiver offsets.
A receiver at de Bruijn index `k` selects environment slot `k − 1`.
The index only selects a bounded profile. All guards in the original
family reader still apply. Keep one `history` per recording, use
`start` on each inspection and restart, and call either `skip` or
`read` on every reached comparison. Discard each profile on exit
and use the same completion rules as for a single candidate.

## Decide which sites to compile

Call `Admission.estimate` once per observed plan at preparation. Choose a
bounded recording window and count eligible hits and failed guards on
the same workload. Use measurements from the same evaluator, compiler
settings and code shape. Supply all prices in one integer unit of work,
such as retired instructions. For a hit, subtract the guarded native
cost from the cost of ordinary evaluation. For a
miss, charge only the work added before or during ordinary fallback.
For each candidate compute

```text
gain per window = hits × saving per hit − misses × extra cost per miss
site saving = future windows × gain per window − site setup
```

A positive offer gives its net saving and the first profitable number
of whole windows. No offer means the site stays on the ordinary path.
Pass no offer when measurements or a forecast are unavailable. Prices
and forecasts are local policy inputs. A bad forecast can waste work
but cannot authorize an invalid reduction.

For standalone compilation use `Batch.emit_selected ~limit ~fixed`.
It takes at most 512 (plan, offer) pairs. Each site costs one slot.
With independent prices it picks the highest positive savings, using
earlier sites to break ties. When embedding a leaf in a body already
chosen for compilation, the offer for that leaf alone can gate `emit`.

For shared code, pass `~schedule_cost` to the same operation. The
callback receives the rule and the ordered input instructions once
per distinct schedule with positive offers. Charge only marginal site
work in `setup`. Put the cost of generating each function in
`schedule_cost` and common compilation and loading costs in `fixed`.
The site break-even window excludes the latter two charges.

```text
schedule saving = sum of selected site savings − cost of this function
batch saving = sum of selected schedule savings − fixed cost
```

The selector maximizes the saving under the slot limit and emits only
with a strictly positive batch saving. Two sites worth 6 and 7 can
jointly cover a function costing 10 and a fixed cost of 2. Either site
alone would decline. Unknown site costs can withhold the offer. A
negative schedule price declines the entire batch. An inaccurate
forecast never relaxes a guard or changes evaluator fuel.

The priced path scans all candidates, then sorts only positive sites
by action and input instructions. It reuses this ordering to emit
code. When slots suffice, each profitable group can be accepted in
full. Under contention, try the highest gains first. Subtract the
highest excluded gain from each chosen site. If the remaining savings
still cover each selected group's charge, the choice is optimal.
Otherwise compare combinations of ranked prefixes, including skipping
a group. Singletons pay their charges before ranking.

For `n` candidates, `p` positive sites and `L` slots, admission and
grouping take O(n + p log p) work for the bounded operand count. The
exact fallback adds at most O(p L) work and O(g L) scratch for `g`
competing groups. All counts are bounded by 512. Dispatch has no
pricing step.

A successful batch returns original site indices and a compact source
table. Pair code slot `j` with the plan at `Iarray.get indices j`
during installation. Leave skipped sites uninstalled. Discard the
prices, ranking and indices after installation. Guards and the ordinary
fallback still apply. See the [site pricing experiment](../../../.x/bench/history/2026_12_14_eval_jit_admission/README.md)
and [shared schedule measurements](../../../.x/bench/history/2026_12_14_eval_jit_schedules/README.md).

## Share one compilation across whole bodies

Once guarded plans exist, use `Admission.select_bodies` to choose which
plans to compile together. Give each candidate a positive operation
count and an offer computed against interpreting that same plan. Use
`None` for missing prices. Include each body's marginal generation work
in its offer. Put the common compiler and loader cost in `fixed` once.
Prices must be independent after removing this shared cost. In particular,
do not add the same leaf saving to two nested bodies or charge an
already paid schedule again.

The concrete caller owns both the operation count and the bound on
source and artifact bytes. The selector accepts up to 512 candidates
and a budget of 1 to 512 operations. It picks indivisible bodies and
returns their input indices in order if the total strictly beats the
fee. Unselected plans can still be interpreted. Selected bodies use
the original guards, evaluator state and failure handling. Store the
code slot at installation so dispatch does no ranking or search.

Let `n` be the input count, `p` the number of eligible bodies that fit
individually, `W` their combined width and `B` the budget. Declining an
insufficient total or accepting all fitting bodies takes O(n) work.
Equal widths under contention use the ranked site selector. For mixed
widths with `W > B`, compute the best totals by remaining capacity.
After considering a prefix of width `w`, no suffix can consume more
than `W − w` operations. Only capacities from `max(0, w − (W − B))`
through `min(w, B)` matter. With `D = 1 + min(B, W − B)`, the work
is O(n + B + p D). Scratch holds O(B) score words and at most
`ceil(n / Sys.int_size) × D` words of choices. A one-operation excess
takes linear work even for 512 competing bodies.

See the [Woset batch experiment](../../../.x/bench/history/2026_12_14_eval_jit_batch/README.md)
for counter intervals, calibration and the limits of prediction.

## Decide when to compile during evaluation

Use [Demand](demand.mli) when the number of future entries is unknown.
It observes the guarded plan interpreter. A price describes a complete
body's width, saving per successful entry and marginal setup in the same
units as the common fee. Keep the slot order fixed from plan installation
to publication. Skip missing prices with `None`. Only use this policy
when a miss does the same work in both tiers.

1. Create one tracker per worker and candidate batch with `Demand.create`.
   Choose the first window, the maximum window, the operation budget and
   the common fee. Keep the mapping from dense slots to plans outside it.
2. After a successful guard call `Demand.record` once, including for
   unpriced slots. Count actual entries only. Exclude probes, comparisons
   and replays. A false result needs no other work.
3. On true, call `Demand.decide` before the next observation. Pass an
   upper bound on further entries. In the [whole-body trial](../../../.x/bench/history/2026_12_14_eval_jit_demand/README.md)
   every entry consumes a tick, so remaining fuel minus the triggering
   tick bounds the next entries. [Slot calls](../../../.x/bench/history/2026_12_15_eval_jit_contexts/README.md)
   can cost zero ticks. Bound observation separately. Only use an entry
   budget as `remaining` if it also bounds future uses of the candidate.
   A cap on profiling alone cannot establish that bound.
4. On `Continue`, keep interpreting. On `Stop` detach the observer.
   On `Compile indices`, detach it and generate one compact batch in the
   given order. Finish the triggering activation using its original plan.
   Publish only complete code behind the existing guards on later entries.
   Retain the interpreter on failure. A new evaluator or a different batch
   needs a fresh tracker.
5. After successful publication, optionally call `Demand.follow_up` once.
   Supply prices in the original order, accounting for selected callees.
   Use a new common fee for the additional publication. If the remaining
   candidates still require a shared artifact, account for it once. Drop
   the original tracker whether the call succeeds or fails.

At each decision the first and second halves of the observed prefix
have the same width `w`. The forecast for a slot with counts `a` and
`b` is `min(a, b)` over the next `w` entries. If fewer than `w` entries
remain possible, multiply by `remaining / w` and round down. Use the
result once in `Admission.estimate`. The forecast is a heuristic. A
workload may end or change immediately. Guards carry all semantic
obligations independently of the forecast.

After deferral, merge the two halves and clear the newer counters for
a window twice as large. The tracker uses two fixed counter arrays,
O(n) retained space for n slots and O(1) work with zero heap allocation
per hit. Starting at width `s` and stopping at `L` permits at most
`1 + floor(log₂(L / s))` decisions. Each costs one linear pass plus
whole-body selection. After a terminal decision no monitoring is needed.
See [the Woset replay](../../../.x/bench/history/2026_12_14_eval_jit_demand/README.md)
for measured costs and predictions compared with future visits.

### Observe the remaining plans

The follow-up subtracts the selected widths from the operation budget.
It keeps only previously priced, unselected bodies of unchanged width
with a new price that fits. Confirm the identity of each plan externally.
For each dense index `j`, route the original slot `Iarray.get slots j`
to this tracker and map a winning `j` back the same way. Already
published bodies do no further counting. Keep the earlier code active
even if a later compilation fails.

Both counters restart at zero with the original initial width. All
windows now count only remaining eligible hits. Set `windows` to 1 for
the original forecast. With a longer horizon, project the common rate
onto `min(remaining, limit, windows * w)` entries and round down per
body. A larger value risks compiling too early when demand falls.
A second publication ends observation. The extra setup takes O(n)
work and space once, with the same bounds on hit and decision work.

### Confirm a follow-up with bounded sampling

If only the original per-body prices are available, pass them to
`Demand.follow_up` with the new fee. Use `Demand.Sampling.review` on
the follow-up at every decision boundary. Keep the first publication
active throughout. A provisional selection authorizes no generation.

* `All` requests three pairs per provisional winner. `Pivotal` requests
  them only when removing that winner alone would leave the selected
  batch at or below the fee. To test all winners in O(n), compute the
  exact total margin once and compare it to each net gain. This tests
  the current selection. Several individually small errors can still
  combine, and another subset might have done better.
* `Defer` keeps counting. `Decline` ends the attempt. `Ready` authorizes
  the unmodified selection when no probes are needed. On `Measure`
  replace the counter with the returned survey. Call `Sampling.next`
  on each real eligible hit. Keep every triggering activation on its
  original plan. Skip hits outside the requested subset.
* On a request, compare the same guarded plan on isolated inputs in
  the indicated order. Interpret nested calls in one copy and use the
  first publication in the other. Bound both evaluations, check result
  and resource agreement, and exclude both from demand counters.
  Discard incomplete or invalid trials. Supply the work of each path
  and the full cost of the pair to `Sampling.record`.
* On `Finish`, call `Sampling.finish` once with the remaining entry
  bound. It subtracts elapsed hits, adds all measured costs to the fee,
  and reprices only the provisional winners. The final indices are
  still in the follow-up's dense order. A failed or incomplete survey
  leaves the original plans and first publication in place.

Each pair caps the prior by multiplying it by the smaller of one and
the active-to-baseline cost ratio. The median of three rounded estimates
limits a single outlier. This heuristic assumes that the opportunity
for savings scales with total work. If a callee gets cheaper while
the parent's dispatch cost stays constant, it can underprice the parent.
The library owns only bounded counters and arithmetic. The caller owns
isolation, validation and metering. No platform counter or evaluator
copy is required on an ordinary hit.

## Share code across active sites

For a standalone batch, pass an immutable array of 1 to 512 plans to
`Batch.emit`. Compile the expression as an immutable array of
`Batch.code`. Keep both arrays private to this evaluator. At site
`i`, use `Batch.run (Iarray.get plans i) (Iarray.get code i) st env`.
A miss returns `Null`. A resource failure after entry propagates.
The same site identity, ownership and trust requirements apply.

During compilation the emitter sorts site indices by action and operand
instructions, emits one function per distinct sequence and restores
the original site order in the code array. Selecting code takes one
array access. The guard, current head and residual syntax belong to
the individual site. Once the guard passes, the generated function
receives the head and operands. This keeps the code independent of the
solution identities and terms. If a new action embeds another constant
in shared code, include that constant in the comparison key or pass it
through the guarded plan.

## Specialize level primitives on live rigid inputs

Use `Rigid_level.plan` for one straight-line checker body with up to
512 instructions. Pass the ordered input slots of each already
resolved `Level_max` or `Level_suc`, and `Other` elsewhere. The
enclosing compiler guards the solution chain, primitive, definition
visibility, available depth, evaluation mode and immutable input
layout. `Rigid_level.observe` retains only bare rigid identifiers in
de Bruijn order from at most 32 slots. Neither the observations nor
a previous guard outcome authorize a reduction on a later invocation.

Group both operations in one traversal. Price each candidate maximum
once per unordered slot pair and each successor once per slot. A
diagonal maximum has a different result and fee from a successor on
the same slot. Both callbacks receive the group's use count. Charge
for all branches and fallbacks. A rejected group stays ordinary.
`Rigid_maximum.plan` still accepts the original maximum-only format
without intermediate instruction conversions.

### Maximum

Use `Rigid_level.emit_guard` to bind the boolean at `first` and
read that binding by `guard` for the rest of the activation. On
success return the left input. For the very same bare rigid block,
forcing is inert and both atom comparisons take the identity branch.
Even two separate blocks with equal identifiers cost two comparisons
with fuel. The interpreter checks the live operands with
`Rigid_level.holds`.

### Successor

Write `Rigid_level.emit_binding` immediately before each selected
instruction. It emits a binding only at the first use. Call
`Rigid_level.emit_successor` with the ordinary expression, including
its nesting, for every use. For a live bare rigid `x` a shift by one
constructs `VLevel (0, [(x, 1)])` without forcing another value or
spending fuel. Only the immutable pair can be shared. Each occurrence
needs a fresh singleton list and outer value because
`Unify.matching_captures` skips a charged comparison at either shared
boundary. The emitted expression uses `Sys.opaque_identity` on the
pair at each construction. Interpreters can obtain the same guarded
element from `Rigid_level.successor_atom`.

For either primitive, execute **every** missed instruction in its
original order and nesting. A meta can be solved between uses. No
earlier result or fuel count is replayed. Bindings last for one
activation only.

The [maximum model](rigid_maximum.agda) covers atom comparisons and
intervening fuel changes. The [successor model](rigid_level.agda)
covers the observable sharing boundaries and allocation count.
Native tests check the evaluator, capture matcher, admission and
bounds. The [Woset trial](../../../.x/bench/history/2026_12_14_eval_jit_successor/README.md)
checks emitted code and measures whole-checker work.

## Extending the compiler

Register a new head under an existing operation when possible. The
index has 1,024 directory entries and allocates one 512-byte page on
first use of a group of 64 IDs. Each head has eight operand counts.
Lookup uses two bounded indices. Keys outside these bounds decline.
The table belongs to preparation. Repeated evaluation reads neither
the table nor other sites' guards.

For a new global operation, add an action and its encoding in
`rules.ml`, the admission evidence in `prepare` and matching interpreted
and emitted behavior. Keep the shared operand schedule. It evaluates
right to left and constructs application arguments in source order.
Only a variable can bypass evaluation. If any operand can capture a
binding, allocate the ordinary fresh slice once per call. Transport
still runs the kernel's primitive implementation. No result is reused.

Add negative guard tests and compare live results, blockers, fuel and
depth with ordinary evaluation. The Agda models cover slot separation,
duplicate registration, operand order with failure and resolving a
shared schedule with each site's own operand table. The slot-call model
assumes the original and copied environments agree at every read. Under
this assumption the inside-out order preserves both success and failure,
including the final state. The models do not prove
the OCaml compiler or the native loader correct.
