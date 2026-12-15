# Edit a keyed item after reordering

[Decision 1671](../../../decisions/1671_ui_compile.md) keeps the public
`ui.compile Backend` module. The original and split sources used the same
compiler built from `4cfd3a262`, the same UI library inputs from
`15bb12022`, Node 24.22.2 and a shared Apple M5 Pro.

| Variant | JS bytes | JS functions | First edit (ms) | Next 60 edits (ms) | Peak RSS after 61 (KiB) |
| --- | ---: | ---: | ---: | ---: | ---: |
| before | 256,149 | 254 | 68.476 | 775.308 | 102,176 |
| after | 267,025 | 293 | 70.283 | 739.776 | 101,968 |

The [14 paired rounds](samples.csv) alternate process order. Times and
peak RSS above are medians per variant. First edits were slower in eight
pairs with a median paired difference of +0.354 ms. The following 60 edits
were slower in seven pairs with a median paired difference of +2.807 ms,
ranging from −393.020 to +340.381 ms. These data do not resolve a speed
difference. The generated module is 10,876 bytes larger. It includes
forwarders for parameterized imports such as `ui.compile.mount` and
`ui.compile.refresh`. Keeping public names preserves existing callers.

## Workload

Save this module as `todo_probe.agda` outside the library.

```agda
{-# OPTIONS --safe --without-K --erasure #-}

module todo_probe where

open import prelude.list using (List; []; _∷_)
open import prelude.string using (String)
open import ui.dom using (Node; text; element)
open import ui.core_examples using
  (Backend; todo-template; todo-store; todos-mounted; todo-text; no-tasks; reorder)
open import ui.core Backend using (set)
open import ui.compile Backend using (output; act)

last-item : List Node → String
last-item (element _ _ (_ ∷ _ ∷ element _ _ (text s ∷ []) ∷ []) ∷ []) = s
last-item _ = "unavailable"

edit : String → String
edit s = last-item (output todo-store todo-template
  (act todo-store todo-template no-tasks (set (todo-text 1) s)
    (act todo-store todo-template no-tasks reorder todos-mounted)))
```

Build each version with the same executable.

```sh
_build/default/agda-oxide/bin/ag2o.exe build --target js \
  --include lib/agda/prelude --include lib/agda/signals --include lib/agda/ui \
  --export edit -o todo.mjs todo_probe.agda
```

Start a fresh `node --stack-size=8000` for each sample. Import `edit`
before timing. Time one call with `"oat milk"` and then 60 calls cycling
through `"oat milk"`, `"maple syrup"`, `"🥖"` and `"緑茶"`. Check the result
equals the input on every call. Measure with `performance.now()` and
record `process.resourceUsage().maxRSS` after each interval. The first call
includes initialization. Each call reorders the original three mounted items,
edits the second item's cell and reads the final item's text from the DOM.
