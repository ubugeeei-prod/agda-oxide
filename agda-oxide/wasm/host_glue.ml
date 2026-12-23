(* {1 The host module}

   An ES module that builds a Wasm module's imports and instantiates it. *)

(* Instantiate with the [wasm:js-string] builtins, or, on an engine without
   them (such as Node 22), with the same functions and string constants as
   ordinary imports, which the builtins proposal defines as their polyfill.
   An engine that applies the builtins omits their imports from
   [WebAssembly.Module.imports]. *)
let instantiate =
  {|const $strings = (exports) => ({
  length: (s) => s.length,
  charCodeAt: (s, i) => s.charCodeAt(i),
  concat: (a, b) => a + b,
  substring: (s, start, end) => s.substring(start, end),
  equals: (a, b) => a === b,
  fromCharCodeArray: (array, start, end) => {
    let s = "";
    for (let i = start; i < end; i++) s += String.fromCharCode(exports().__unit_at(array, i));
    return s;
  },
});
export async function instantiate(bytes) {
  let instance;
  const exports = () => instance.exports;
  const module = await WebAssembly.compile(bytes, { builtins: ["js-string"], importedStringConstants: "'" });
  // An engine that applied the builtins no longer lists their imports.
  const imported = { ...imports(exports) };
  const constants = {};
  for (const { module: from, name } of WebAssembly.Module.imports(module)) {
    if (from === "wasm:js-string") imported[from] = $strings(exports);
    if (from === "'") constants[name] = name;
  }
  if (Object.keys(constants).length > 0) imported["'"] = constants;
  instance = await WebAssembly.instantiate(module, imported);
  return instance.exports;
}
|}

(* The host side of the bindings: an ES module function from the instance's
   exports to the import object. A callback becomes a JavaScript function
   that runs the effect the closure returns. *)
let host_entry b (key, binding) =
  match binding with
  | Foreign.Host { params; code; _ } ->
      let retained =
        List.filter (fun kind -> kind <> Foreign.K_erased) params
      in
      let names = List.mapi (fun i _ -> "a" ^ string_of_int i) retained in
      let passed =
        List.map2
          (fun name kind ->
            if kind = Foreign.K_callback then "$callback(" ^ name ^ ")"
            else name)
          names retained
      in
      Printf.bprintf b "    %S: ((f) => (%s) => f(%s))(%s),\n" key
        (String.concat ", " names)
        (String.concat ", " passed)
        code
  | Foreign.(
      Identity | Pure | Bind | Erased_binding | Ref_new | Ref_get | Ref_set) ->
      ()

let glue bindings =
  let b = Buffer.create 1024 in
  Buffer.add_string b
    "export function imports(exports) {\n\
    \  const $callback = (f) => (x) => { const e = exports(); \
     e.__run(e.__apply(f, x)); };\n\
    \  return { ffi: {\n";
  List.iter (host_entry b) bindings;
  Buffer.add_string b "  } };\n}\n";
  Buffer.add_string b instantiate;
  Buffer.contents b
