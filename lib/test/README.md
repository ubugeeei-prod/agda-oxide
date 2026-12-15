# Named behavioral tests

Keep unit tests beside the implementation and specification. Start with the suite
and give each behavior a nearby setup, action, and assertion. Use explicit
expected values and narrow exception expectations. Keep large boundary matrices
inside a named property case.

```ocaml
let describe, assert_eq, same = Test.(describe, assert_eq, same)

let () =
  describe "text" @@ fun it ->
  it "should preserve embedded zero bytes" (fun () ->
      assert_eq ~expected:3 (String.length "a\000b"));
  it "should preserve object identity" (fun () ->
      let value = ref 1 in
      same value value)
```

The callback registers cases with `it`. Cases run in declaration order after
registration completes. `assert_eq ~expected actual` compares values
structurally. Supply `~show` to render both values on a mismatch, or use
`equal_int` and `equal_string` for built-in diagnostics. `same` checks object
identity. `require condition message` fails with the message unless the condition
holds. `raises ~expected ~matches` and `invalid_argument` expect an exception.
`contains text fragment` finds a fragment in captured output. `it` requires a
description starting with `should `.

`measure_allocation name ~iterations ~expected action` checks the result of the
action and rejects more than 512 bytes of allocation in the measured region.
The GC counters are included in that region, so the action must repeat enough
operations to tell constant overhead from allocation per call. The allocation
tests of the runtime libraries use it.

`./x test` starts a background run on Unix and prints its progress log.
`./x test --wait` follows that log and returns the test exit code.
`./x test --foreground` shows live counts on one terminal line.
`./x --output compact --color never test --foreground` keeps phase summaries.
All modes retain named behaviors in the full stdout and stderr logs under
`.tools/check_logs/`.

The runner adds the suite and case name to failures while preserving the original
backtrace. Unexpected infrastructure errors fail the suite. The safe Agda model
proves fail-closed outcome aggregation; it does not refine OS output or runtime
exception machinery. This package is test infrastructure, not a production runtime
dependency.
