;; Wasm GC has no separate local region. Preserve generic Array.make
;; semantics for local allocations using the same heap allocator.
(module
  (import "env" "caml_array_make"
    (func $make (param (ref eq) (ref eq)) (result (ref eq))))
  (func (export "caml_array_make_local")
    (param $length (ref eq)) (param $value (ref eq)) (result (ref eq))
    (call $make (local.get $length) (local.get $value))))
