# Delivery and acceptance

The compatibility target covers all user-facing Agda features. Track the
[language reference](https://agda.readthedocs.io/en/v2.8.0/language/index.html)
and the [tools manual](https://agda.readthedocs.io/en/v2.8.0/tools/index.html),
including features outside the pinned packages, compiler backends and FFI,
interactive operations, library management, and document generation.

Target at least a tenfold speedup over upstream Agda on equivalent large
workloads. Measure cold checking, checking with retained state, and edits
independently across increasing project and dependency-graph sizes. Report
wall time together with CPU, allocation, and peak RSS where available.

## Phase 1: compatibility

1. Establish pinned developer tools, deterministic test discovery, a source and
   syntax foundation, and colocated safe Agda proofs.
2. Vendor pinned forks/snapshots under `.x/fixtures/git/`; keep project-authored
   positive and negative cases under `.x/fixtures/owned/`. Preserve licenses,
   provenance, upstream revisions, entrypoints, options, and dependency versions.
3. Implement Agda syntax and layout, imports, dependent elaboration, conversion,
   unification, universe solving, coverage, positivity, termination, records,
   modules, instances, rewriting, reflection, and the cubical features required by
   the selected corpus. Unsupported features are diagnostics, never silent passes.
4. Implement formatting and native lowering using shared infrastructure. Test
   formatting for idempotence, comments, layout, and preservation of meaning.
5. Complete `ag2o check`, `build`, `run`, `fmt`, `test`, `bench`, and project/package
   workflows; provide standalone platform releases and installation integrity checks.
6. Pass the full pinned corpus with matching upstream outcomes, run executable
   behavior comparisons, and measure cold/warm/edit performance and memory.

An upstream-Agda pass establishes the oracle baseline only. Tokenization,
formatting, or parsing a package does not mean Ag2O supports that package. Each
stage records its own result; missing stages fail the completion gate.

### Native compilation

See [EvalJIT and RuntimeJIT](README.md#evaljit-and-runtimejit) for the
two consumers of generated code. Track their acceptance separately.

#### EvalJIT

- [x] Generate Boolean type selectors in the [checker](semantics/core/README.md#evaluator-modes)
  and check each proposed target against the current leaf.
- [x] Compile and compare [solved applications](semantics/jit/eval/README.md)
  in private experiments. The installed checker has no dependency on this library.
- [x] Measure [slot transitions](../.x/bench/history/2026_12_15_eval_jit_edges/README.md),
  repeated callees and discardable spine extensions with a separate visit bound.
- [x] Propagate the use of one argument through a guarded slot plan. Check
  blockers, rollback, depth, fuel and the generic continuation.
- [x] Compare the same guarded schedules in the interpreter and baseline
  compiler, including observation, misses, generation and loading. The
  Woset sample did not recover the cost of compilation.
- [ ] Revisit copy-and-patch if execution savings justify a cheaper generator.
  See the [experiment criteria](../.x/decisions/1390_jit_responsibilities.md).

#### RuntimeJIT

- [x] Execute [checked unary entries](semantics/jit/runtime/README.md#compiling-a-natural-function-at-runtime)
  through a reusable native handle or the portable version of the same plan.
  The separate scalar path interprets Boolean residuals.
- [x] Compare [retired instructions](../.x/bench/history/2026_12_15_runtime_jit_calls/README.md)
  for preparation, first calls, batches and retained handles across branch
  distributions. Check outputs and failure cases against portable execution.
- [x] Exercise old and new unary handles after editing a checked helper
  without changing its entry number.
- [ ] For general publication, validate checked dependencies, guards,
  layouts and ABI together. Pin the originating environment while an
  entry is live and test publication across revisions.

#### Program lowering and AOT

- [x] Emit Cranelift objects with verification enabled in release builds.
  Colocated tests execute native calls and branches, link an object
  independently, and check resource and ownership failures.
  See [the native adapter](aot/README.md).
- [x] Exact direct Cranelift pins, a locked transitive dependency graph, retained
  license grants, and automated comparisons with source notices.
- [x] Lower bounded, closed Boolean definitions and single-split selectors from
  checked HIR into one verified, loop-free Cranelift function.
- [x] Run supported Bool and Nat entries through `ag2o run`, or link them into
  standalone host executables with `ag2o build -o OUTPUT FILE`.
- [x] Compile [unary natural functions](aot/README.md#runtime-natural-inputs)
  with nested zero and successor cases for JIT batches and reusable host
  executables. Inspect the host object computation with `ag2o dump clif --nat`.
- [x] Specialize [decreasing recursive calls](../.x/decisions/1179_natural_descent.md)
  from a closed natural entry, including functions with leading accumulators.
- [x] Compile [bounded tail calls and primitive recursion](semantics/jit/runtime/README.md#runtime-tail-calls)
  over runtime natural inputs, including [fixed parameters](semantics/jit/runtime/README.md#fixed-parameters).
  Both backends check overflow on the selected path and enforce a per-input step limit.
- [x] Use [increasing and decreasing strides](semantics/jit/runtime/README.md#advancing-parameters) on non-tail calls
  and [one or both preceding answers](semantics/jit/runtime/README.md#two-preceding-answers) with fixed parameters.
- [x] Carry [Booleans](semantics/jit/runtime/README.md#booleans) as words through natural helpers,
  splits and comparisons, including splits inside primitive recursion, and
  return them from `Nat → Bool` entries.
- [x] Lower [enumerations](semantics/jit/runtime/README.md#enumerations) to odd words, the first
  slice of [inductive data](../.x/decisions/1338_native_inductive_data.md).
- [x] Allocate [lists and other data](semantics/jit/runtime/README.md#lists-and-other-data) in a
  bounded arena per input and walk them in tail loops.
- [ ] Fold over list spines with an explicit stack, and print data results.
- [x] Lower [small records](semantics/jit/runtime/README.md#small-records) in inlined helpers to
  tuples of words, including `Σ` and products, carry record arguments through
  loops and return records from tail loops and [one-seed folds](../.x/decisions/1377_record_folds.md).
- [x] [Divide naturals](semantics/jit/runtime/README.md#division) through the checked
  `div-helper` and `mod-helper` builtins in both natural backends.
- [ ] Support general nested recursive case trees and other non-tail argument updates.
- [ ] Lower general checked terms and case trees with justified erasure,
  runtime representation and execution budgets. Preserve exact natural
  arithmetic beyond the current bounded subset.
- [ ] Complete `ag2o build` and `ag2o run` for general programs, with upstream
  behavior comparisons. Backend tests alone do not establish these.

### Where the standard library fixture stands

The [standard library run at `014ef8eb`](../.x/bench/history/2026_12_13_package_coverage_014ef8eb/standard_library.json)
accepted all 1,187 modules with their imports.
[Upstream Agda](../.x/bench/history/2026_12_12_package_coverage_9cc34da5/upstream.md)
also accepted every module. The [last four changes](../.x/bench/history/2026_12_13_package_coverage_6271f06f/README.md#standard-library-v24)
address nested copatterns, arrow scope, inferred index universes
and generalized predicates in pattern lambdas.
[Internal checks on dependencies](../.x/bench/history/2026_12_13_package_coverage_b15d08d6/README.md#source-checks-against-agda-280)
and equivalence of elaborated terms remain open.

### Cubical compatibility

We track upstream Cubical at f92da774. The checker now accepts
[SmashProduct.Base](../.x/bench/history/2026_12_14_smash_product/README.md)
including its associativity cube. [Connected and four dependent modules](../.x/bench/history/2026_12_14_connected/README.md)
also pass. [Ordinal.Base](../.x/bench/history/2026_12_14_ordinal_base/README.md)
checks its well-ordering construction. GroupPath and BlakersMassey still
reach the work limit.
See the [package table](../README.md#pinned-package-coverage) for current totals.

The [v0.9 comparison](../.x/bench/history/2026_12_14_function_lines/README.md#cubical-v09)
checks the original release. All 919 remaining failures first reach
`Equiv.Properties:195:74`. Agda 2.8.0 accepts the module in ordinary
mode but its [internal check detects a corner mismatch](../.x/decisions/0705_square_endpoint_oracle.md).
Upstream Cubical corrected that corner. The [corner model](../.x/decisions/0837_square_corner_conversion.md)
distinguishes the endpoints.

[Individual checks](../.x/bench/history/2026_12_13_abgroup_readback/README.md#independent-checks)
of Algebra.AbGroup.Base, Instances.DirectProduct and Instances.Hom
finished within 30 seconds each.
[Woset.Simulation](../.x/decisions/0939_woset_projection.md) is also open.

- [x] Operator sections, notations from `syntax` declarations, instance
  arguments that are passed explicitly, `rewrite` followed by `with`, the
  universe of untyped binders, pattern binders in function types, other names
  for a module, projections of a variable as pattern arguments, and
  generalizable variables in parameter telescopes. See decisions 0076 to
  0082.
- [x] Definitions by the fields of a record result, postfix projections,
  idiom brackets, absurd patterns for records with an empty field, and
  irrelevant fields that eta-equality does not compare. See decisions 0083
  to 0086.
- [x] Constructor parameters as hidden arguments, and sections with a hole
  between two parts left open. See decisions 0087 and 0088.
- [x] The result of an application compared before its arguments,
  metavariables of record type expanded by eta, and a variable given twice
  to a metavariable. See decisions 0090 to 0092.
- [x] Pattern synonyms, and modules of one name looked up together. See
  decisions 0094 and 0095.
- [x] Declarations after the fields of a record, and record fields left to
  be inferred. See decision 0096.
- [x] Modules applied to arguments, names in directives that take their
  module along, and obligations settled after late equations. See decisions
  0097 to 0099.
- [x] Signatures whose level depends on a level they bind. See decision
  0100.
- [x] Metavariables restricted by equations that repeat a variable, and
  levels left open by a generalizable variable's type. See decisions 0101
  and 0102.
- [x] Names that are also parts of operators. See decision 0103.
- [x] Generalizable variables as metavariables: each variable with its own
  nested variables. See decision 0104.
- [x] Patterns and openings in a module's telescope. See decision 0105.
- [x] A function applied to a metavariable compared with the same function
  stuck. See decision 0106.
- [x] Indices that determine a variable bound around the definition. See
  decision 0109.
- [x] Openings, module names, and simple definitions before a record's last
  field. See decision 0096.
- [x] A declaration is refused when its name is already in scope. See
  decision 0110.
- [x] A name that openings bring twice is ambiguous where it is used, and a
  public opening exports a name once. See decision 0111.
- [x] Binary relation inference from a polymorphic operand, and qualified
  access to the members of a selectively opened module alias. See decisions
  0130 and 0131.
- [x] Capture lexical module parameters in generalized types and support the
  two strictness primitives. See decisions 0132 and 0133.
- [x] Character, string, integer, and bounded `Word64` builtins with their
  literals, display, conversions, and literal patterns. See decisions 0258,
  0259, 0261 to 0265, 0289, and 0348.
- [x] Check natural arithmetic through 128 bits, including the 2⁶⁴ modulus
  and every product of two Word64 values. See
  [decision 0768](../.x/decisions/0768_bounded_naturals.md).
- [x] Check natural literals and arithmetic up to 2³²⁷⁶⁸ with
  arbitrary-precision naturals. Larger results exhaust the literal budget.
  See [decision 1303](../.x/decisions/1303_arbitrary_precision_naturals.md).
- [x] Ordinary record updates and record patterns matched by field name. In
  `do` blocks, pattern binds, `where` alternatives, and `let` statements.
  See decisions 0358, 0378, 0382, and 0407.
- [x] Lambda binder forms: hidden arguments bound by name, as-patterns, and
  absurd lambdas after binders. See decisions 0380, 0406, 0408, and 0417.
- [x] Operator sections with several inner holes or outer holes, notations
  declared before their targets, ASCII idiom brackets, and constructor
  operators in patterns. See decisions 0375, 0385, 0394, 0395
  (`sections_with_outer_holes`), and 0399.
- [x] `INLINE` functions seen through in termination checking, projections
  of fields copied by module application, and clauses that split a no-eta
  record only with the `pattern` directive, as Agda requires. See decisions
  0411, 0424 (`project_applied_fields`), and 0437.
- [ ] The rows of the table, in order.

### Language gaps

The [owned feature matrix](../.x/fixtures/owned/features/README.md) records
accepted and rejected cases, unsupported constructs, and resource outcomes
against the pinned oracle. Examples of remaining work include general
Glue transport, cumulativity, higher inductive types, constructor-headed
rewrite rules and confluence checking, guarded type theory, and
transcendental floating-point operations. The matrix links
each chapter's inputs and diagnostics.

### Open soundness fixes

The [owned feature matrix](../.x/fixtures/owned/features/README.md#wrongly-accepted-known)
tracks known wrong acceptances in its suite. Selected historical fixes have
implementation and regression evidence.

- [x] Pin all twelve [upstream rejection disagreements](../.x/decisions/0773_proof_rejection_oracle.md)
  and verify them with the Agda 2.8.0 oracle.
- [ ] Investigate the [additional Agda double-checking failures](../.x/decisions/0795_settle_rewrite_arguments.md)
  in Haskell.Law.Functor.Def and Haskell.Law.List.

- [x] Retain the shape of an inferred recursive argument when opening
  its solution closure. The [Issue2403 regression](../.x/decisions/0750_inferred_recursion.md)
  covers a predecessor inferred from the type of a proof.
- [x] Check [indexed constructor injectivity without K](../.x/decisions/0743_indexed_injectivity.md),
  including [closed constructor patterns](../.x/decisions/0748_empty_linear_index_patterns.md).
- [x] Check [positive occurrences in path endpoints](../.x/decisions/0745_cubical_positivity.md)
  and exclude [forced higher constructors](../.x/decisions/0746_forced_higher_constructors.md)
  from structural descent.
- [x] Include [applied module definitions](../.x/decisions/0747_applied_module_termination.md)
  in termination groups.

- [x] Positivity across a mutual block. Decision 0444 states the cycle rule.
  Decisions 0492 and 0572 record whole-group checking and differential cases.
- [x] The occurs check for index equations. A cycle is reported only for a
  strongly rigid occurrence, so `n = suc (pred n)` stays undecided. Decision
  0442 states the rule and decision 0469 records the fix.
- [x] Variable types after `with` abstraction. A variable whose type
  mentions the abstracted scrutinee takes its abstracted type. Decision 0454
  states which variables must be retyped and decision 0477 records the fix.
- [x] Disallow the non-pattern metavariable shortcuts covered by decision
  0488. Decision 0446 models spine inversion.
- [x] Validation of every `BUILTIN` binding against the shape Agda expects.
  Decision 0457 records the fix, and decision 0460 proves on a model that
  the datatype shapes do not depend on the order of the constructors.
- [x] Check `--safe` across direct imports. Decision 0461 records the
  transitivity model and the tests that check the blamed import.
- [x] Enforce the index sort bound without K. Decision 0465 models the level
  order and decision 0484 records the implementation and conformance cases.

The Agda theorems in these records establish properties of specification
models. Executable conformance comes from the checker cases and owned
fixtures, including the seeded differential runner.

### Performance TODOs

- [x] Collect the initial CLI, checking-stage, same-revision, and single-edit
  benchmarks on owned inputs. See [performance measurements](../.x/bench/README.md).
- [x] Compare Ag2O with upstream Agda on the colocated specifications, with the
  same outcome on every file. See the
  [comparison](../.x/bench/history/2026_12_10_self_check/README.md); the inputs
  are small and it is not a package benchmark.
- [x] Lex by byte class into packed token buffers, and check the files of one
  request on several domains. See the measurements for the
  [lexer](../.x/bench/history/2026_12_10_lexer/README.md) and for
  [parallel checking](../.x/bench/history/2026_12_10_parallel_check/README.md).
- [ ] Add selected pinned Agda packages after Ag2O can check them. Record
  equivalent upstream outcomes separately. Measure cold and warm project runs,
  retained workspace memory, and recomputation across document dependencies.
- [ ] Design performance targets after measuring the baseline. Set budgets for
  cold checking, tail latency after edits, and memory on each reference
  platform. Identify the hot functions that need compile-time `[@zero_alloc]`
  contracts. Set regression tolerances using measured run-to-run variation.

## Phase 2: specification self-hosting

Check every colocated Agda specification with agx. Retain independent upstream
checking, negative soundness cases, and implementation correspondence evidence.
Do not bootstrap by allowing unresolved goals or trusting saved interfaces.

- [x] `./x check` runs Ag2O over every colocated specification and the owned
  fixtures, in addition to upstream Agda. The negative fixture must be rejected
  for the reason the oracle reports.
- [x] Owned negative cases cover typing, coverage, termination, positivity,
  universes, and `--without-K` reflexive equations.
- [x] Run selected upstream failing tests and check their rejection reasons
  with both Ag2O and pinned Agda. See the
  [upstream rejection suite](../.x/fixtures/README.md).
- [x] The upstream rejection suite runs selected cases with local supporting
  modules and the supported upstream `.flags` options.
- [ ] Extend upstream rejection coverage beyond the selected cases and flags.
- [ ] Establish implementation refinement beyond the executable
  conformance cases colocated with the specifications.

## Phase 3: measured optimization

Optimize the established workloads with allocation control, compact arenas,
sharing, lazy conversion, incremental queries, SWAR/SIMD, parallel scheduling,
and I/O improvements. Preserve soundness, compatibility, deterministic diagnostics,
and public runtime behavior. Every optimization needs a reproducer, a relevant
proof/equivalence argument, and raw before/after measurements.

Performance-sensitive data structures and ownership are designed in Phase 1;
Phase 3 is not permission to defer them.
