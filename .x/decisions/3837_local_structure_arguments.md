# Inspect the dependencies of shared structures with local parameters

While [the store check](3835_shared_structure_methods.md) was sufficient
for CounitalCopy, its importer Kleisli stopped at 26:25. The diagnostic
build found three frozen, kept parameters among 32 local slots. The
completed prefix was stable but the local segment did not consist
entirely of solutions. The checker then opened the monoidal laws in a
search for pending inputs.

Keep the fast check and its exact conditions. On failure use the
existing bounded dependency walk for the same structure. Inspect each
method body, its captures, the parameter spine and the arguments of
the completed call. Follow local definitions and solutions, observing
the current kept set. A cycle, unsupported form, pending input or
exhausted walk still requires ordinary readback. No new result survives
the inquiry. In a diagnostic run this walk finished the monoidal
structure in 22,765 checking steps.

The new test failed on de886bdd8. In all four modes it now accepts
a structure independent of a waiting slot and declines when that slot
is a call argument or a method capture. The slot remains open with no
new delay. The release suite passed 216 metas tests and the level
differential. The combined check passed 804 safe specifications and
9,015 native tests. The upstream acceptance and all four mode checks
are separate requirements for adding this root.

See the [control measurements](../bench/history/2026_12_24_local_structure_arguments/README.md).
