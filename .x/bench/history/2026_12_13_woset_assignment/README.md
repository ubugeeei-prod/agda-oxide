# Which operation keeps the Woset solution live?

The [previous peak](../2026_12_13_projected_demand/README.md#inventory-and-resource-limits)
of 3.50 GB in upstream Woset.Simulation occurred after the checker
reached a later declaration. The last registered name was q. The
expression that runs out of steps is an argument of Iso.sec on
line 694. This profile informs the [next experiments](../../../decisions/0998_woset_assignment.md).
No evaluation rule changes in this study.

## Follow the interrupted assignment

At c1f43862, check the complete Simulation.agda in a fresh release
process with one native worker. Stop at four different step limits.
At exhaustion, report the actual argument token, current conversion
origin and up to 192 physical stack frames. Report the enclosing
assignment when the exception reaches its caller. In all four runs
the operand is at 694:37 and the origin is at 694:48 in
`equivFun (WosetPath (B ↓ q) (B ↓ p))`.

The stack contains Heads.check_implicit, Unify.equate, Unify.solve,
Unify.assign and Rename.rename_full. Assignment begins after 5,182,138
steps in each run. The same local meta 69187, created at token 11773,
receives six plain context variables. Its right-hand side is headed by
Agda.Builtin.Sigma.Σ. In reverse spine order the inputs are a lambda,
another Σ and two rigid variables at level one. The solution counter
is 64,801 at assignment entry and at the limit. These identifiers are
local to the build and input. The observation locates a single active
attempt. It does not establish that it would eventually succeed.

## Measure lifetime separately from peak RSS

With WOSET_HEAP set, run a full major collection and read the major
heap live words immediately before raising the step exception. Repeat
after unwinding the renamer into the assignment handler, before logging
the right-hand side. The handler retains the state and the proposed
value. Convert words to bytes using the runtime word size.

| Step limit | Remaining at assignment | Live at limit, MB | Live after unwind, MB |
| ---: | ---: | ---: | ---: |
| 8,000,000 | 2,817,862 | 183.7 | 86.3 |
| 20,000,000 | 14,817,862 | 593.2 | 86.3 |
| 40,000,000 | 34,817,862 | 1,280.2 | 86.6 |
| 100,000,000 | 94,817,862 | 3,285.0 | 86.8 |

The [heap observations](heap.csv) show 3,198,255,128 fewer live bytes
after unwinding at 100M. This includes any temporaries held by nested
evaluation or conversion frames. We have no ownership breakdown between
partial syntax, environments, spines and temporary tables. The forced
collections and stack report perturb the process. Use these numbers for
lifetime analysis only. The separate peak RSS includes other memory.
All four processes returned resource status 3.

## Change one demand at the source

The [controls](controls.csv) run on copies of the entire file, with
the original library flags and imports. Only the first section proof
changes. The same frames were observed at 8M and 20M.

| Variant | Frame on the active stack |
| --- | --- |
| Original | Rename.rename_full |
| Give q the type ⟨ B ⟩ | Rename.rename_full |
| Supply only the result type B to equivFun | Rename.rename_full |
| Supply only the argument type A | Unify.same_spine |
| Supply both types | Unify.same_spine |
| Use .fst on the equivalence | Unify.prune_neutral_arguments at line 695 |

The argument type is `WosetEquiv (B ↓ q) (B ↓ p)`. The result type
is `(B ↓ q) ≡ (B ↓ p)`. These changes can affect implicit insertion,
checking order and sharing. They isolate demands. Every variant still
exits with resource status 3. None is a completed check or an equivalence
proof for a source rewrite.

## Replay

In a disposable checkout of c1f43862, use the pinned OxCaml 5.4.0+ox.
Set UPSTREAM to the Cubical checkout at
f92da774dd687f717fd0db4e095768e1b73c7a8f. Use the absolute path to
[observe.patch](observe.patch) from this directory as OBSERVER.
Use a fresh output directory D. The patch includes the OxCaml driver.

```sh
git apply "$OBSERVER"
dune build --profile release agda-oxide/bin/agx.exe
AGX=_build/default/agda-oxide/bin/agx.exe
FILE="$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
WOSET_HEAP=1 "$AGX" check --jobs 1 --eval-mode native --max-steps 8000000 --include "$UPSTREAM" "$FILE"
ocaml -I +unix unix.cma .tools/woset_controls.ml "$AGX" "$UPSTREAM" "$D/controls_8" 8000000
ocaml -I +unix unix.cma .tools/woset_controls.ml "$AGX" "$UPSTREAM" "$D/controls_20" 20000000
```

Repeat the single-file command with 20, 40 and 100 million steps.
Use the first operand line printed during unwinding for the innermost
observed argument. The two control runs leave WOSET_HEAP unset.
