# Specialize applications of observed environment functions on request

The [previous sampling study](1316_eval_jit_sampling.md) used a solver
state that no longer marks the same part of Woset Simulation. A fresh
survey found 32.1M reusable variable leaves, which the ordinary evaluator
already reads directly. A further 3.69M applications had variable heads.
The actual solved body and the remaining demand at its site become known
during checking. Follow `dependent-jit-language-spec-v0.1.md` §§14.5–14.7
and keep this experiment in EvalJIT.

## Retain the observed instruction order

Allow [preparation](../../agda-oxide/semantics/jit/eval/eval_jit.mli)
to recognize a closed solution with a fully applied slice of 2 to 32
slots. Accept up to eight applications such as `f (g x)` when every
leaf is a variable in that slice. This grammar lets both the interpreter
and the [compiled templates](1386_compiled_eval_applications.md) avoid
building a fresh environment. Read the current cells and use the kernel's
application operation from the innermost call out. Never retain the
values of the functions or the result of applying them.

At the original empty-tail site check the actual arity, evaluator mode,
unique inference, reusable opening and identity of the meta solution.
A miss returns control to the ordinary evaluator before any work is
charged. Global actions still check their own definitions. The new
action has no global head to look up. Its outer function slot is a site
parameter. Price equal inner schedules once per batch. For k applications
the plan performs k + 1 bounded slot reads and k kernel calls, independent
of the number of registered rules.

## Keep admission experimental

In the [Woset replay](../bench/history/2026_12_15_eval_jit_slot_calls/README.md)
the wider selection raised guarded hits from 1,082,127 to 3,342,987.
A five-site subset retained 2,619,493 hits. Interpreting that subset
saved 0.33% of total instructions at the median. Native code including
compilation cost 0.20% more than the dormant control. Neither comparison
covers a complete module. Leave `slot_calls` off by default. The private
replay owns observation and TrustedEval loading. The installed checker
and RuntimeJIT keep their current trust boundaries.

All 64 sampled visits agreed on value, fuel and depth. The Agda model
assumes equal slot reads and proves the order of calls preserves success,
failure and final state. Generated code is tested separately. How much
additional work can generation remove once an interpreted plan is
already active, and can that saving pay for shared emission, dispatch
and loading within the remaining lifetime of the solution?
