# Separate server rendering from agreement and error proofs

`ui.ssr_render Backend` holds first rendering, hydration, task handling
and streaming. Keep the proofs about named errors, the first response
and honest hosts in `ui.ssr Backend`, which explicitly re-exports the
rendering interface. Preserve the erased fault indices and every
implementation and proof body. The two files have 406 and 519 lines.

Import the renderer directly in the four UI compilation modules that
use it. This keeps them independent of the later agreement proofs and
avoids generated forwarding functions. The [keyed edit probe](../bench/history/2026_12_15_ui_ssr/README.md)
matched the original JavaScript after substituting the module name.
The process measurements include slower timings.

Agda 2.8.0 double-checked `ui.core_examples` with its imports under
`--safe --without-K --erasure`. Ag2O checked all 21 UI modules in
reference, cached, native and projection modes. The examples exercise
both the original public import and the compiled view.
