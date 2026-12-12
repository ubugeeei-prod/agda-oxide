# Locate repeated comparisons in AbGroup

At 667b58ff, both Algebra.AbGroup.Base and
Relation.Binary.Order.Woset.Simulation in upstream Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f` still reached the default
100 million step limit. All three runs below exited with resource
status 3. Keep the evaluator and the limit unchanged. The
[earlier demand study](0989_dependent_demand.md) describes the
separate cost of constructing operands.

## Sample the call stack at charged steps

Use the development build on macOS arm64 with the pinned compiler.
In a disposable checkout only, insert the following observer at the
start of `Term.tick`, before the exhaustion check. Rebuild
`agda-oxide/bin/agx.exe` and run each command in a fresh process,
saving standard error separately. Set `d` to the upstream checkout.

```ocaml
  if st.fuel land 65535 = 0 then
    Printf.eprintf "SAMPLE %d\n%s%!" st.fuel
      (Printexc.raw_backtrace_to_string (Printexc.get_callstack 42));
```

```sh
agx check --include "$d" "$d/Cubical/Algebra/AbGroup/Base.agda"
agx check --eval-mode native --include "$d" "$d/Cubical/Algebra/AbGroup/Base.agda"
agx check --eval-mode native --include "$d" "$d/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

Discard the first 150 samples of each run to focus on work after
roughly ten million steps. Count each named frame at most once per
remaining sample, including inlined calls. A column counts stacks
containing that frame, so the columns overlap.

| Root and mode | Total | Retained | Eval.variable_bound.go | Unify.unify | Unify.same_spine |
| --- | ---: | ---: | ---: | ---: | ---: |
| AbGroup reference | 1,526 | 1,376 | 1,044 | 0 | 0 |
| AbGroup native | 1,524 | 1,374 | 176 | 1,141 | 1,075 |
| Woset native | 1,525 | 1,375 | 1,065 | 0 | 0 |

The interval samples individual ticks. Bulk charges can skip a sample.
Truncated stacks can omit enclosing calls and periodic sampling can
alias a loop. Counts say nothing about wall time, the position reached
at exhaustion or how many equal argument pairs could be reused.
Neither increasing the associativity of the scoped bound table nor
saving successful spine comparisons by list identity made either
native check finish. Both experiments were discarded.

For AbGroup in native mode, isolate the conversion of the first
expensive partial application. Distinguish an unequal spine followed
by eta expansion from a successful read-only comparison followed by
a solving pass. The latter can still collect erased evidence. Preserve
that behavior in any shortcut. For Woset, measure the work of many
small openings as well as the largest one. The early step limit of
the reference control alone cannot predict either native profile.
