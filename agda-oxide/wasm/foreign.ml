let if_else = Control.if_else
let fields_type = Builder.fields_type
let ref_null_any = Builder.ref_null_any
let i32_const = Builder.i32_const
let local_get = Builder.local_get
let call, cast = Builder.(call, cast)

(* {1 Foreign bindings}

   A postulate's [{-# COMPILE WASM name = binding #-}] is one of:

   - [identity], an upcast of one argument;
   - [pure] and [bind] of the host effect [JS A];
   - [erased], a value no code inspects;
   - [new-ref], [get-ref] and [set-ref], effects over a mutable cell of one
     value, after one erased type argument, kept in Wasm;
   - [action KINDS -> RESULT | CODE] or [call KINDS -> RESULT | CODE], a
     JavaScript function [CODE] imported from the module [ffi], over the
     arguments that are not [erased]. An [action] returns an effect that
     calls it when it runs; a [call] calls it when the postulate is
     saturated.

   An effect [JS A] is a closure that runs when it is applied to one
   ignored argument, as the JavaScript backend's thunks run when called.
   Every argument arrives curried, types as [erased]. The kinds say how a
   value crosses: [any] as it is (strings under [Js_strings], host
   objects), [nat] as an [i64] (a [bigint]), [bool] as an [i32], [float] as
   an [f64], [maybe] as [null] or the value, [callback] as a closure the
   host runs through the exports [__apply] and [__run]. The result [unit]
   returns nothing. *)

type kind =
  | K_erased
  | K_any
  | K_nat
  | K_bool
  | K_float
  | K_maybe
  | K_callback
  | K_unit

type binding =
  | Identity
  | Pure
  | Bind
  | Erased_binding
  | Ref_new
  | Ref_get
  | Ref_set
  | Host of {
      action : bool;
      params : kind list;
      result : kind;
      code : string;
      import : int;
    }

let kind_of_word ~result word =
  match word with
  | "erased" when not result -> K_erased
  | "any" -> K_any
  | "nat" -> K_nat
  | "bool" -> K_bool
  | "float" -> K_float
  | "maybe" -> K_maybe
  | "callback" when not result -> K_callback
  | "unit" when result -> K_unit
  | _ -> Builder.refuse ("the COMPILE WASM kind " ^ word)

let words text = String.split_on_char ' ' text |> List.filter (fun w -> w <> "")

let kind_type = function
  | K_nat -> Some Builder.I64
  | K_bool -> Some Builder.I32
  | K_float -> Some Builder.F64
  | K_unit | K_erased -> None
  | K_any | K_maybe | K_callback -> Some Builder.Any

let host_signature params result =
  ( List.filter_map kind_type params,
    match kind_type result with Some t -> [ t ] | None -> [] )

let split_at separator text =
  let n = String.length separator in
  let rec find i =
    if i + n > String.length text then None
    else if String.sub text i n = separator then
      Some
        ( String.sub text 0 i,
          String.sub text (i + n) (String.length text - i - n) )
    else find (i + 1)
  in
  find 0

(* Parse [action KINDS -> RESULT | CODE] or [call KINDS -> RESULT | CODE] and
   import the function from the module [ffi] under [key]. *)
let host_function m ~key text =
  let refused () = Builder.refuse ("the COMPILE WASM binding " ^ text) in
  let split separator text =
    match split_at separator text with
    | Some parts -> parts
    | None -> refused ()
  in
  let signature, code = split " | " text in
  let before, after = split "->" signature in
  match (words before, words after) with
  | (("action" | "call") as form) :: params, [ result ] ->
      let params = List.map (kind_of_word ~result:false) params in
      let result = kind_of_word ~result:true result in
      let parameter_types, result_types = host_signature params result in
      let import =
        Builder.import_function m ~module_name:"ffi" ~field:key parameter_types
          result_types
      in
      let action = form = "action" in
      Host { action; params; result; code = String.trim code; import }
  | _ -> refused ()

let bind m ~key code =
  match String.trim code with
  | "identity" -> Identity
  | "pure" -> Pure
  | "bind" -> Bind
  | "erased" -> Erased_binding
  | "new-ref" -> Ref_new
  | "get-ref" -> Ref_get
  | "set-ref" -> Ref_set
  | text -> host_function m ~key text

let arity = function
  | Identity -> 1
  | Pure -> 2
  | Bind -> 4
  | Erased_binding -> 0
  | Ref_new | Ref_get -> 2
  | Ref_set -> 3
  | Host { params; _ } -> List.length params

(* A closure of a slot function over values that [push] leaves. *)
let closure_of b ~slot ~count push =
  i32_const b slot;
  push ();
  Builder.array_new_fixed b fields_type count;
  Builder.struct_new b Builder.closure_type

let captured b index =
  local_get b 0;
  cast b fields_type;
  i32_const b index;
  Builder.array_get b fields_type

(* A function of a closure's captured values and its argument, with a table
   slot, emitted once per key. *)
let slot_function m key body =
  let index =
    Builder.helper m key [ Builder.Any; Builder.Any ] [ Builder.Any ]
      (fun f b -> body f b)
  in
  match Hashtbl.find_opt m.named_globals ("slot " ^ key) with
  | Some slot -> slot
  | None ->
      let slot = Builder.add_slot m index in
      Hashtbl.replace m.named_globals ("slot " ^ key) slot;
      slot

(* Call the host function with the arguments [arg] leaves, converted by
   their kinds, and convert its result. *)
let invoke m f b ~params ~result ~import ~arg =
  List.iteri
    (fun i kind ->
      match kind with
      | K_erased | K_unit -> ()
      | K_any | K_callback -> arg i
      | K_nat ->
          arg i;
          call b (Naturals.nat_to_host m)
      | K_bool ->
          arg i;
          Builder.i32_of_bool b
      | K_float ->
          arg i;
          Builder.unbox_float b
      | K_maybe ->
          (* [just] is constructor 0 of the builtin [Maybe]. *)
          let value = Builder.local f Builder.Any in
          arg i;
          Builder.local_tee b value;
          Builder.data_tag b;
          Builder.i32_eqz b;
          if_else b (Some Builder.Any)
            (fun () ->
              local_get b value;
              Builder.data_field b 0)
            (fun () -> ref_null_any b))
    params;
  call b import;
  match result with
  | K_any | K_callback | K_erased -> ()
  | K_unit -> ref_null_any b
  | K_nat -> call b (Limbs.nat_of_u64 m)
  | K_bool -> Builder.bool_of_i32 b
  | K_float -> Builder.box_float b
  | K_maybe ->
      let value = Builder.local f Builder.Any in
      Builder.local_tee b value;
      Builder.ref_is_null b;
      if_else b (Some Builder.Any)
        (fun () ->
          Builder.construct_fields b ~datatype:Builder.primitive_datatype ~tag:1
            ~arity:0 ignore)
        (fun () ->
          Builder.construct_fields b ~datatype:Builder.primitive_datatype ~tag:0
            ~arity:1 (fun () -> local_get b value))

(* The value of a saturated binding over the arguments [arg] leaves. *)
let saturated m f b ~key binding ~arg =
  match binding with
  | Identity -> arg 0
  | Erased_binding -> ref_null_any b
  | Pure ->
      let slot = slot_function m "run pure" (fun _ b -> captured b 0) in
      closure_of b ~slot ~count:1 (fun () -> arg 1)
  | Bind ->
      let slot =
        slot_function m "run bind" (fun _ b ->
            captured b 1;
            captured b 0;
            ref_null_any b;
            call b m.apply;
            call b m.apply;
            ref_null_any b;
            call b m.apply)
      in
      closure_of b ~slot ~count:2 (fun () ->
          arg 2;
          arg 3)
  | Ref_new ->
      (* A cell is a one-element field array. *)
      let slot =
        slot_function m "run new-ref" (fun _ b ->
            captured b 0;
            Builder.array_new_fixed b fields_type 1)
      in
      closure_of b ~slot ~count:1 (fun () -> arg 1)
  | Ref_get ->
      let slot =
        slot_function m "run get-ref" (fun _ b ->
            captured b 0;
            cast b fields_type;
            i32_const b 0;
            Builder.array_get b fields_type)
      in
      closure_of b ~slot ~count:1 (fun () -> arg 1)
  | Ref_set ->
      let slot =
        slot_function m "run set-ref" (fun _ b ->
            captured b 0;
            cast b fields_type;
            i32_const b 0;
            captured b 1;
            Builder.array_set b fields_type;
            ref_null_any b)
      in
      closure_of b ~slot ~count:2 (fun () ->
          arg 1;
          arg 2)
  | Host { action = false; params; result; import; _ } ->
      invoke m f b ~params ~result ~import ~arg
  | Host { action = true; params; result; import; _ } ->
      let count = List.length params in
      let slot =
        slot_function m ("run " ^ key) (fun f b ->
            invoke m f b ~params ~result ~import ~arg:(captured b))
      in
      closure_of b ~slot ~count (fun () ->
          for i = 0 to count - 1 do
            arg i
          done)

(* A binding's value: curried closures that collect its arguments, or the
   saturated value when it takes none. *)
let foreign_value m f b ~key binding =
  let n = arity binding in
  let rec partial k =
    slot_function m (Printf.sprintf "partial %d %s" k key) (fun f b ->
        let arg i = if i < k then captured b i else local_get b 1 in
        if k + 1 < n then
          closure_of b
            ~slot:(partial (k + 1))
            ~count:(k + 1)
            (fun () ->
              for i = 0 to k do
                arg i
              done)
        else saturated m f b ~key binding ~arg)
  in
  if n = 0 then saturated m f b ~key binding ~arg:(fun _ -> ())
  else closure_of b ~slot:(partial 0) ~count:0 ignore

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
  | Host { params; code; _ } ->
      let retained = List.filter (fun kind -> kind <> K_erased) params in
      let names = List.mapi (fun i _ -> "a" ^ string_of_int i) retained in
      let passed =
        List.map2
          (fun name kind ->
            if kind = K_callback then "$callback(" ^ name ^ ")" else name)
          names retained
      in
      Printf.bprintf b "    %S: ((f) => (%s) => f(%s))(%s),\n" key
        (String.concat ", " names)
        (String.concat ", " passed)
        code
  | Identity | Pure | Bind | Erased_binding | Ref_new | Ref_get | Ref_set -> ()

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
