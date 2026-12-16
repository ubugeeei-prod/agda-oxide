# Working agreements

- Write source, documentation, diagnostics, tests, and commit messages in English.
- Work directly on `main` with small commits and frequent pushes until the
  project owner changes this policy. Issues and pull requests are closed.
  Direct questions, bug reports and ideas to [GitHub Discussions](https://github.com/ubugeeei-prod/agda-oxide/discussions).
  Ask prospective developers to contact [@ubugeeei](https://github.com/ubugeeei).
- For parallel work, give each lane a bounded file scope and an observable
  verification target. Use short-lived worktrees from current `main` when
  builds or commits would interfere. Bring each verified increment back to
  `main` as soon as it is ready and check the combined head.
- Make small commits using Conventional Commits. Never prefix titles with `[codex]`.
- Record decisions, rationale, evidence, and open questions in `.x/decisions/`.
- Keep each handwritten implementation, test, proof and example at or below
  666 physical lines. This includes build rules and wrappers. Exclude generated
  output, external fixtures, data and documentation. Split by responsibility
  and preserve readable formatting, test coverage and proof obligations.
- Use lowercase `snake_case` for authored filenames, except standard names such
  as `README.md`, `AGENTS.md`, and tool-required names. Align module basenames:
  `source.ml`, `source.mli`, `source.agda`, and `source_test.ml`.
- Name components by their concrete responsibility, such as
  `agda-oxide/semantics/typing`. Use the responsibility of an owned library
  to choose its name and cite external inspirations in the decision record.
- Keep Agda specifications and proofs beside the implementation they describe.
  Do not create a root-level proof directory.
- Keep language-independent libraries under `lib/`, including reusable development
  libraries and low-level primitives. Extract operations as their inputs and
  contracts become independent of Agda and the repository. Group text primitives
  in `lib/text/`. Put the Agda-specific implementation in `agda-oxide/`, including
  its `bin/` entrypoint and shared syntax, semantics, and tooling libraries.
  Keep the browser-facing site workspace, including the documentation,
  playground, and editor, in `web/`.
  Generic libraries must not depend on the processor. Keep development-only
  libraries outside the production dependency graph. `.x/` owns project-specific
  task entrypoints, verification, workloads, decision records, and fixtures.
  Use short component names:
  `lex`, `alloc`, `intern`, `build`, `elab`, `fmt`, `lint`, and `prove`.
  Colocate documentation, unit tests, and allocation tests with implementations.
  Preserve external fixture filenames and licenses under `.x/fixtures/`.
- Organize code from purpose to detail. Lead interfaces and documentation with
  the operations a caller needs. Keep implementation details near their first use
  when the dependency order permits. Preserve allocation and inlining contracts
  when choosing where to define a helper.
- Use qualified names or list the exact imported names. In Agda, give every
  `open` and `open import` an explicit `using` list. In OxCaml, forbid file-wide
  `open` and local `let open … in`. Preserve external fixtures and input
  examples exercising the language's import syntax.
  Group ordinary, frequently used values as
  `let a, b = Module.(a, b)`. Qualify occasional references and constructors.
  Keep call-site qualification for layout-polymorphic functions and callees
  relied on by `[@zero_alloc]` checks.
- Keep module origins visible in the OCaml source. Use a short name within
  a domain and PascalCase for compound names. For example, bind
  `module Spines = Unify_spines` or `module ClauseHeads = Unify_clause_heads`
  in the consuming file. Limit an alias to its function when useful and
  check inferred exports before introducing a top-level alias. Prefer a
  typed parameter over qualifying every field of the same record. Refer
  to kernel operations through their defining module. Keep the same
  `snake_case` stem on colocated files, for example `int_option.ml`,
  `int_option.mli` and `int_option.agda`. In a client, bind
  `module IntOption = Int_option` when using that compound name repeatedly.
  Preserve compatibility for existing clients.
- Begin test files with `describe "…" @@ fun it ->` after imports and any
  essential shared setup. Register cases in reading order and put each
  `it "should …"` next to the code that exercises the behavior. Keep inputs,
  actions, and assertions in order, with case-specific setup inside the case.
  Use direct assertions such as `assert_eq ~expected actual` for structural equality.
  Keep shared fixtures short and preserve exhaustive boundary coverage. Store
  authored snapshot baselines in `.snap/` beside their test suites.
- Own performance-critical data structures and algorithms in this repository.
  Bound externally driven work, retained memory, collision chains, recursion,
  queues, and output. Treat resource exhaustion and cancellation as distinct from
  semantic errors; never cache an incomplete check as successful.
- Keep production OxCaml code free of third-party OCaml/opam dependencies. The
  bundled standard library and runtime are allowed. Tests may use the pinned
  test-only packages that `.x/decisions/0107_test_only_dependencies.md`
  admits; production libraries must never depend on them. Keep the Rust Cranelift bridge and
  developer-only executables distinct from the production runtime dependency graph.
- Keep development task logic and tests in OxCaml. Do not introduce a task-runner
  dependency or shell/Python task logic. The tracked `x` and owner-requested
  `x.ps1` are thin platform bootstrap entrypoints; keep task logic in OxCaml.
  Nix and CI invoke native commands.
- Preserve all source bytes, including trivia and malformed input, in syntax storage.
- Never accept unsupported syntax, unchecked declarations, or unresolved goals as success.
- Distinguish specification proofs, executable conformance tests, and end-to-end
  implementation refinement. Do not describe one as another.
- Run the checks relevant to each change. Follow CI after pushing to `main`.
  Resolve conflicts against the latest trunk, preserve teammates' changes and
  fix regressions in small follow-up commits. Verify the combined result.
- Prefix shell commands with `rtk`; use `rtk proxy` for unsupported commands.

See `/Users/nishimura/.codex/RTK.md` for the local shell convention.

## Run verification incrementally

- Use `./x check` for routine verification and `./x test` for native tests.
  Both wait for completion and return the verdict. On Unix, explicitly
  request `./x test --background` to detach and use `./x test --wait ID`
  with the printed run ID to confirm the result.
  Let Dune rerun test actions when their declared inputs change. Declare
  fixture inputs and transitive imports as dependencies so the sandbox and
  incremental build use the same inputs.
- Use Dune rules and aliases for file-driven checks. Generate rules from the
  workspace inventory with `dynamic_include` when adding an input should add
  its check automatically.
- Use `./x check --full` to rerun all native tests and upstream Agda proofs
  and write a full verification report. Use `./x check --full --no-cache`
  to reproduce the CI verification mode, which bypasses Agda proof stamps
  and Dune's shared build cache. Dune can reuse unchanged compilation
  artifacts in the local build directory.

## Own external effects at the root

- Keep production process I/O in `agda-oxide/bin/agx.ml` and the language
  server's streams and loopback server it delegates to `agx_serve.ml`. The entrypoint owns
  channels, files, environment, process and network operations, clocks, and
  ambient randomness. Close resources at the boundary that acquired them.
- Declare and handle production OCaml effects in `agda-oxide/bin/cli_io.ml`.
  The CLI calls those typed operations. Pass domain workers explicit portable
  capabilities from the root when they need external data.
- Give libraries values, owned in-memory state, or narrowly typed inputs and
  callbacks. Keep channel and OS handle types out of library APIs. Expose
  bytes or slices for output and pass seeds and other environmental inputs
  explicitly.
- Use JSON-RPC framing operations at the executable root and qualify the
  JSON-RPC data helpers elsewhere. Keep loader and transport callbacks scoped
  to the operation using them. Borrow LSP callbacks with `@ local` and keep
  callable fields out of retained elaboration, LSP, and workspace state.
- Use `Result` for expected boundary failures. Only a missing optional input
  continues a search. Keep resource exhaustion, protocol failures, I/O
  failures, and semantic diagnostics distinct through reporting.
- Run `dune build @lint` for the production I/O boundary audit. `./x check`
  includes the same incremental OxCaml AST checks. Developer tools and test
  fixtures can own their own process resources. Runtime synchronization and
  owned memory mutation remain available within libraries.

## Parse input into domain values

- Prefer [Parse, don't validate](https://lexi-lambda.github.io/blog/2019/11/05/parse-don-t-validate/)
  when designing input and library boundaries. Parse raw input into values
  whose types preserve the invariants the next stage relies on. Return
  structured errors for rejected inputs.
- Let downstream functions consume the parsed values. Check each invariant
  where the information needed to establish it becomes available. Keep raw
  source and recoverable syntax in the lossless representation, with checked
  values produced only after their corresponding checks succeed.
- In hot paths, prefer the faster implementation when measurements show
  that the more refined representation adds cost. Keep the optimized
  representation behind an interface that preserves the same invariants,
  failure behavior, and resource bounds. Record the comparison using the
  hot-path verification procedure below.

## Write OxCaml

- Before implementing or reviewing OxCaml code, read the relevant sections of
  the [official OxCaml documentation](https://oxcaml.org/documentation/).
  The [reading inventory and implementation notes](.x/decisions/0122_oxcaml_documentation_and_performance_contracts.md)
  link the guides for each area. Compile a small probe with the workspace's
  pinned OxCaml before relying on an unfamiliar extension or layout.
- Design hot paths around work, lifetime, and representation from the first
  implementation. Use the ownership and allocation contracts below in `.mli`
  files where callers rely on them.
- Verify hot-path changes on the pinned compiler with a representative workload
  through the affected entry point. Compare equivalent results and record the
  relevant time, allocation, peak memory, or scaling measurements in the
  [benchmark history](.x/bench/README.md). Include regressions and keep the
  corresponding correctness and resource-bound checks. Apply the same standard
  when assigning and integrating parallel work.
- Compare equal output and ownership when measuring a hot path. Include
  setup and reuse where the caller pays for both. An allocation check and
  elapsed time measure different properties. See the
  [article experiments](.x/decisions/0204_oxcaml_article_experiments.md).

### OxCaml cheat sheet

| Need | Feature and local example |
| --- | --- |
| Check a heap allocation budget | Publish `[@@zero_alloc]` in the `.mli` for callers. Use `strict` for exceptional paths and `-zero-alloc-check all` to check `opt` contracts. See [the cross-module check for `Source.equal_slice`](.x/decisions/0200_oxcaml_probes_contracts_and_functors.md#check-a-callers-allocation-contract). |
| Lend a value or a callback | `@ local` prevents escape. Use `borrow_ owner` for a temporary alias when the caller needs the owner's `unique` mode afterward. See [LSP transport](agda-oxide/lsp/lsp.mli) for ordinary `@ local` callbacks. |
| Allocate bounded scratch | `stack_` allocates in the current region. Keep it live with `[@nontail]` where needed, or use `exclave_` to build a local result in the caller's region. See the [JSON cursor](lib/json/json.ml) and [operand preparation](agda-oxide/semantics/elab/expressions/heads.ml). |
| Remove boxes | Use `#(…)` or `#{ … }` for a small product and `or_null` for an optional non-null value. Preserve the layout kind in abstract signatures, as in [`Inline.t`](lib/text_inline/inline.mli). |
| Build a dense table | Verify element layout and bounds. Use `Array.init` for simple known-size tables. Measure packed arrays and fixed-size comprehensions before adopting them. [Array examples](.x/decisions/0201_oxcaml_layouts_and_interfaces.md#measure-the-actual-buffer-and-construction). |
| Run work across domains | Pass `@ portable` workers and immutable inputs. Assign disjoint result slots and keep scratch in [`Parallel.map_with`](lib/parallel/parallel.mli) per worker. [Scheduler trial](.x/decisions/0209_capsule_scheduler_trial.md). |
| Reuse expensive work across domains | Reserve one producer per key with `Atomic` and publish a bounded immutable snapshot. Validate dependencies and charge budgets before restoring private worker state. Consider `Capsule` when workers need compound updates to shared mutable state. [Checked imports](.x/decisions/0216_parallel_checked_imports.md). |
| Scan many bytes at once | Start with the [scalar oracle and SWAR](lib/text_scan/README.md). For hardware SIMD, check intrinsic code generation on the target, fence full-width loads, and keep identical scalar tails and fallbacks. |
| Trace a native execution point | Check `ocamlopt -config-var probes` before using `[%probe "name" handler]`. Keep handlers observational and process I/O at the root. [Target checks and example](.x/decisions/0200_oxcaml_probes_contracts_and_functors.md#check-tracing-support-before-instrumenting). |
| Compose module interfaces | Put the inputs before `include functor F`. Use `S with M` when a view must keep the original module's type identity. [Functor example](.x/decisions/0200_oxcaml_probes_contracts_and_functors.md#derive-operations-from-the-enclosing-module) · [Type equality example](.x/decisions/0201_oxcaml_layouts_and_interfaces.md#check-interface-behavior). |

[OxCaml skill](https://github.com/mizchi/skills/tree/main/oxcaml) · [Practical OxCaml reference](https://github.com/mizchi/skills/blob/main/oxcaml/references/oxcaml.md)
