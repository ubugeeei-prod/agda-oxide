# Separate the execution tier, code generator and specialization policy

Use independent controls for the three decisions in EvalJIT. Keep the
[ordinary evaluator](../../agda-oxide/semantics/core/eval.ml) available
and compare the same observed operation across implementations. Retain
the [slot calls](1388_eval_jit_slot_calls.md) and the new shape probes
as experiments. No native backend is selected by this study.

## What transfers to the checker

| Decision | Example | Experiment for evaluator plans |
| --- | --- | --- |
| Which work belongs in a baseline tier? | [V8 Sparkplug](https://v8.dev/blog/sparkplug) directly lowers bytecode in order and delegates complex operations to builtins. Its frames match the interpreter. | Lower a bounded prepared schedule once. Let the evaluator own operations that can force, block, allocate or consume depth. Compare with the plan interpreter at the same entry. |
| What feedback survives execution? | [JavaScriptCore](https://docs.webkit.org/Deep%20Dive/JSC/JavaScriptCore.html) uses inline caches and profiles in the LLInt and baseline tiers to guide later optimization. | Keep a site-local descriptor with the current solution, validity checks, shape counts and an entry. Give a cold site a bounded observation window. |
| How is machine code produced? | [CPython 3.14](https://github.com/python/cpython/blob/3.14/Python/jit.c#L424-L505) lowers a micro-op trace with [stencils and relocations](https://github.com/python/cpython/blob/3.14/Tools/jit/_stencils.py). The [copy-and-patch technique](https://arxiv.org/abs/2011.13127) moves expensive compilation to the build. | First measure the same schedules linked in advance. This control skips online code generation. True copying still needs target-specific relocation, executable storage and safe integration with the host runtime. |
| Which paths deserve versions? | [Lazy basic block versioning](https://arxiv.org/abs/1411.0352) propagates known facts along executed edges. [CRuby YJIT](https://github.com/ruby/ruby/blob/v3_4_0/yjit/src/core.rs#L2201-L2293) searches for compatible block versions and can widen a context at the version limit. | First measure how often a guarded fact would remove a later test or construction. A single guarded call tests the value of a fact. Versioning requires carrying that fact into a successor. |

A baseline compiler can use copy-and-patch and also generate more than
one version of a hot block. The present compiler prints OxCaml and
the private driver invokes `ocamlopt` and Dynlink. Before copying even
a small fragment that calls back into OxCaml, account for live roots
and return addresses in the runtime's [frame descriptors](https://github.com/oxcaml/oxcaml/blob/5bf53c6e462638bc8af9268479ab5b6b47ae556b/runtime/caml/frame_descriptors.h#L29-L55).
The [linked controls](../bench/history/2026_12_15_eval_jit_contexts/README.md)
use ordinary compiler support for these obligations. They measure no
machine-code patching or executable-memory management.

## Start with the facts a successor could reuse

In the Woset prefix, two direct calls account for 72.9% of hits on the
five selected sites. Both usually apply a closure that returns one of
its captured bindings. The useful fact is the shape of the closure body.
Read its current environment at the current index on each hit. For an
outer identity in `f (g x)`, evaluate `g x` first. Check the outer depth
limit even if the application then returns its argument. A failed shape
test performs the original application at that point exactly once.
The ordinary evaluator already knows the variable-body reduction.
Any unconditional improvement to it belongs in the common evaluator.

For a follow-up, record pairs of adjacent evaluator operations and the
repeated tests they execute. Count eligible paths and the work removed,
including construction avoided across the boundary. Start with one
specialized alternative and a generic continuation per entry. Select
versions during preparation and dispatch by a bounded index. An
unstable site can remain generic. Keep solution identities and revision
checks local to the site. Share only code with the same instructions,
assumptions and calling convention. Discard facts that a solver update,
rollback or change of visibility can invalidate.

[Demand.price](../../agda-oxide/semantics/jit/eval/demand.mli) already
takes the incremental saving against a guarded interpreter. Use the
cheapest active path for each comparison. Include any extra misses,
recording and shared generation fees. The previous whole-body trial
could bound hits by fuel because each entry consumed a tick. Some slot
calls consume zero ticks. Bound observations separately for those sites.
Do enough repeated eliminations survive to pay for an additional block
version once the common evaluator and simple handlers are available?

This follows `dependent-jit-language-spec-v0.1.md` §§0.4, 14 and 22
and [the attribution rule](1014_jit_attribution.md). Entry replacement
needs no frame transfer in this experiment. Decisions about popularity
never establish an equality or make an unchecked user term admissible.
The native experiment uses private TrustedEval. The installed checker,
its trust settings and RuntimeJIT are unchanged.
