# UI runtime

`ag2o-ffi_ui` runs `ui.core` components in the browser. It is written in
Agda over the trusted DOM bindings of [`ag2o-ffi_js`](../ffi_js/README.md),
so it is a foreign library and omits `--safe`; it turns on `--erasure`
because `ui.core` does. Compiled with `ag2o build --target wasm`, the signal
graph, keyed reconciliation and handlers run in Wasm and only DOM calls
reach JavaScript. The JavaScript build runs the same module.
[Decision 1367](../../../.x/decisions/1367_agda_ui_runtime.md) records the
semantics and the remaining steps.

| Module | Contents |
| --- | --- |
| `ffi_ui.run` | `start id component`: cells, bindings, actions, keyed `for` |

```agda
{-# OPTIONS --without-K --erasure #-}
module counter_main where
open import Agda.Builtin.Unit using (⊤)
open import ffi_js.effect using (JS)
open import html_counter using (counter; Backend)
open import ffi_ui.run Backend using (start)

main : JS ⊤
main = start "html-app" counter
```
