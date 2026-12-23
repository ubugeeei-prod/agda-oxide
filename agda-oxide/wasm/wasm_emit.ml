module HostGlue = Host_glue

let units_type, fields_type = Builder.(units_type, fields_type)
let closure_type = Builder.closure_type
let reserve, define, export = Builder.(reserve, define, export)
let i32_const = Builder.i32_const
let local_get = Builder.local_get
let call, cast = Builder.(call, cast)
let end_ = Builder.end_
let new_fn = Builder.new_fn
let finish = Builder.finish

type strings = Builder.strings = Js_strings | Owned_strings

type output = {
  bytes : string;
  records : (int * string array) list;
  strings : strings;
  uses_strings : bool;
  glue : string;
}

let has_cli_artifact_header = Builder.has_cli_artifact_header

(* {1 Literals and host functions} *)

let import_literals (ctx : Operands.context) texts =
  List.iter
    (fun text ->
      Hashtbl.replace ctx.literals text
        (Builder.import_global ctx.m ~module_name:"'" ~field:text
           Builder.Ref_extern))
    texts

let utf16 text =
  let out = Buffer.create (2 * String.length text) in
  let length = String.length text in
  let rec go index =
    if index < length then (
      let decoded = String.get_utf_8_uchar text index in
      Buffer.add_utf_16le_uchar out (Uchar.utf_decode_uchar decoded);
      go (index + Uchar.utf_decode_length decoded))
  in
  go 0;
  Buffer.contents out

(* Each text is a global that the start function fills with code units. *)
let store_literals (ctx : Operands.context) texts =
  List.iter
    (fun text ->
      let units = utf16 text in
      let global =
        Builder.global ctx.m (Builder.Ref_null units_type) (fun b ->
            Builder.ref_null b units_type)
      in
      Builder.fill_at_start ctx.m global ~array_type:units_type
        ~length:(String.length units / 2)
        units;
      Hashtbl.replace ctx.literals text global)
    texts

(* The foreign bindings by key, their host functions imported from [ffi]. *)
let bind_foreign (ctx : Operands.context) codes =
  List.mapi
    (fun position code ->
      let key = string_of_int position in
      let entry = (key, Foreign.bind ctx.m ~key code) in
      Hashtbl.replace ctx.foreign code entry;
      entry)
    codes

(* {1 Definitions} *)

(* A constant is computed once: the cache holds a one-element array after
   the first call, since the value itself may be [null]. *)
type cache = { global : int; initializer_ : int }

type reserved = {
  definition : Erase.definition;
  index : int;
  cache : cache option;  (** For a definition without parameters. *)
}

let reserve_definition (ctx : Operands.context) (d : Erase.definition) =
  let parameters = List.map (fun _ -> Builder.Any) d.parameters in
  let index = reserve ctx.m parameters [ Builder.Any ] in
  Hashtbl.replace ctx.indices d.id index;
  Hashtbl.replace ctx.m.names index d.agda_name;
  { definition = d; index; cache = None }

let reserve_cache m reserved =
  if reserved.definition.parameters <> [] then reserved
  else
    let global =
      Builder.global m (Builder.Ref_null fields_type) (fun b ->
          Builder.ref_null b fields_type)
    in
    let initializer_ = reserve m [] [ Builder.Any ] in
    { reserved with cache = Some { global; initializer_ } }

let definition_body ctx (d : Erase.definition) =
  let f = new_fn (List.map (fun _ -> Builder.Any) d.parameters) in
  let parameters =
    List.mapi
      (fun n index ->
        Hashtbl.replace f.ir index n;
        n)
      d.parameters
  in
  let b = f.code in
  if d.loops then (
    Builder.loop b;
    Lower.stmt ctx f { parameters; depth = 0 } d.body;
    end_ b)
  else Lower.stmt ctx f { parameters; depth = 0 } d.body;
  Builder.unreachable b;
  finish f

let read_cache { global; initializer_ } =
  let f = new_fn [] in
  let b = f.code in
  let result = Builder.local f Builder.Any in
  Builder.global_get b global;
  Builder.ref_is_null b;
  Builder.i32_eqz b;
  Builder.if_ b None;
  Builder.global_get b global;
  i32_const b 0;
  Builder.array_get b fields_type;
  Builder.return_ b;
  end_ b;
  call b initializer_;
  Builder.local_tee b result;
  Builder.array_new_fixed b fields_type 1;
  Builder.global_set b global;
  local_get b result;
  finish f

let define_definition (ctx : Operands.context) { definition; index; cache } =
  match cache with
  | None -> define ctx.m index (definition_body ctx definition)
  | Some cache ->
      define ctx.m index (read_cache cache);
      define ctx.m cache.initializer_ (definition_body ctx definition)

(* {1 Closures} *)

(* [apply closure argument] calls the closure's trampoline with its
   captured values and the argument. *)
let define_apply (m : Builder.module_) =
  let f = new_fn [ Builder.Any; Builder.Any ] in
  let b = f.code in
  (* An erased value, such as a proof applied to an argument, applies to
     itself, as the JavaScript sentinel does. *)
  local_get b 0;
  Builder.ref_is_null b;
  Builder.if_ b None;
  Builder.ref_null_any b;
  Builder.return_ b;
  end_ b;
  local_get b 0;
  cast b closure_type;
  Builder.struct_get b closure_type 1;
  local_get b 1;
  local_get b 0;
  cast b closure_type;
  Builder.struct_get b closure_type 0;
  Builder.call_indirect b
    (Builder.signature m [ Builder.Any; Builder.Any ] [ Builder.Any ]);
  define m m.apply (finish f)

type trampoline = { target : int; index : int }

let reserve_trampoline m target =
  let index = reserve m [ Builder.Any; Builder.Any ] [ Builder.Any ] in
  ignore (Builder.add_slot m index);
  { target; index }

(* A trampoline unpacks the captured values and calls the target. *)
let define_trampoline (ctx : Operands.context) { target; index } =
  let d = Hashtbl.find ctx.definitions target in
  let captured = List.length d.parameters - 1 in
  if captured < 0 then Builder.refuse "a closure of a constant";
  let f = new_fn [ Builder.Any; Builder.Any ] in
  let b = f.code in
  for i = 0 to captured - 1 do
    local_get b 0;
    cast b fields_type;
    i32_const b i;
    Builder.array_get b fields_type
  done;
  local_get b 1;
  call b (Hashtbl.find ctx.indices target);
  define ctx.m index (finish f)

(* {1 Modules} *)

(* What the host module calls besides the readers. *)
let export_host_entries (m : Builder.module_) ~js_strings =
  export m "__apply" m.apply;
  export m "__run"
    (Builder.helper m "run" [ Builder.Any ] [ Builder.Any ] (fun _ b ->
         local_get b 0;
         Builder.ref_null_any b;
         call b m.apply));
  if js_strings then
    export m "__unit_at"
      (Builder.helper m "unit at" [ Builder.Any; Builder.I32 ] [ Builder.I32 ]
         (fun _ b ->
           local_get b 0;
           cast b units_type;
           local_get b 1;
           Builder.array_get_u b units_type))

(* The start function, when some global needs one. *)
let define_start (m : Builder.module_) =
  if Buffer.length m.start = 0 then None
  else
    let index = reserve m [] [] in
    let f = new_fn [] in
    Buffer.add_buffer f.code m.start;
    define m index (finish f);
    Some index

(* Indices are handed out in order: imports, [apply], one trampoline per
   closure target, the definitions, the constants' initializers, then the
   runtime as the bodies ask for it. *)
let emit ?(strings = Js_strings) ?(names = false) ?(mark_cli_artifact = false)
    ~exports program =
  try
    let definitions = Erase.definitions program in
    let found = Usage.scan definitions in
    let m = Builder.new_module strings in
    let ctx = Operands.new_context m ~slots:found.slots definitions in
    let js_strings = strings = Js_strings && found.uses_strings in
    if js_strings then (
      Strings.import_builtins m;
      import_literals ctx found.texts);
    let bindings = bind_foreign ctx found.foreign in
    if strings = Owned_strings then store_literals ctx found.texts;
    m.apply <- reserve m [ Builder.Any; Builder.Any ] [ Builder.Any ];
    (* Closure targets take the first table slots, in the order [Usage.scan]
       numbered them; the runtime's slot functions follow. *)
    let trampolines = List.map (reserve_trampoline m) found.closures in
    let reserved =
      List.map (reserve_definition ctx) definitions
      |> List.map (reserve_cache m)
    in
    List.iter (define_definition ctx) reserved;
    define_apply m;
    List.iter (define_trampoline ctx) trampolines;
    Readers.readers m ~strings:found.uses_strings;
    export_host_entries m ~js_strings;
    List.iter
      (fun (name, id) -> export m name (Operands.function_index ctx id))
      exports;
    let start = define_start m in
    Ok
      {
        bytes = Assembly.encode m ~names ~mark_cli_artifact ~start;
        records =
          Hashtbl.fold (fun id names acc -> (id, names) :: acc) ctx.records []
          |> List.sort compare;
        strings;
        uses_strings = found.uses_strings;
        glue = HostGlue.glue bindings;
      }
  with Builder.Refuse message -> Error message
