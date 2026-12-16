val candidate : string -> bool
(** Whether the name has an extension that [ag2o build] writes: [.js], [.mjs],
    [.d.ts], [.d.mts] or [.wasm]. *)

val generated : string -> string -> bool
(** Whether a candidate file, given its name and first bytes, starts with the
    marker of an ag2o artifact. A JavaScript module starts with the
    generated-module line, possibly after a line of trusted bindings in an
    [.mjs] file; a declaration of WebAssembly glue starts with its fixed header;
    a WebAssembly module carries the CLI artifact section. *)
