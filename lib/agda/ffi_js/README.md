# JavaScript bindings

`ag2o-ffi_js` is a foreign library: its postulates are bound to JavaScript
with `{-# COMPILE JS #-}` pragmas, so it omits `--safe`. Ag2O and Agda still
check every module, but nothing proves the bindings; they are trusted, and
`ag2o build --target js` lists each one it uses in the header of its output.
No safe library may depend on a foreign library, and the inventory check
rejects one that does. [Decision 1342](../../../.x/decisions/1342_javascript_foreign_interface.md)
records the rules.

| Module | Contents |
| --- | --- |
| `ffi_js.effect` | `JS A`, a JavaScript action, with `pure`, `_>>=_`, `_>>_` and `map` |
| `ffi_js.console` | `log` and `error` |
| `ffi_js.hello` | A program that the backend's tests run under Node |

A program exports `main : JS ⊤`; the host calls `main()`.

```sh
ag2o build --target js --include lib/agda/ffi_js -o hello.mjs \
  lib/agda/ffi_js/ffi_js/hello.agda
node -e 'import("./hello.mjs").then(m => m.main())'
```
