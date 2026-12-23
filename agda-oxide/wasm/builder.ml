(* The emitter's vocabulary: the binary encoding, the types and the
   instructions, together with the module and function under construction. *)
include Encoding
include Types
include Instructions

type strings = Js_strings | Owned_strings

exception Refuse of string

let refuse message = raise_notrace (Refuse message)

(* The datatype field of values that a primitive builds without knowing the
   datatype: the pair of [primStringUncons] is read back as a record, and the
   [Maybe] and [List] it returns as tagged constructors. *)
let pair_datatype = -1
let primitive_datatype = -2

(* {1 Modules under construction} *)

type import = Import_function of int | Import_global of valtype

type module_ = {
  strings : strings;
  signatures : (valtype list * valtype list, int) Hashtbl.t;
  mutable signature_list : (valtype list * valtype list) list;
  mutable imports : (string * string * import) list;
  mutable imported_functions : int;
  mutable imported_globals : int;
  bodies : (int, int * string) Hashtbl.t;  (** Defined function by index. *)
  mutable function_count : int;  (** Defined functions. *)
  mutable globals : (valtype * string) list;  (** Mutable, with init. *)
  mutable global_count : int;
  mutable data : string list;
  mutable data_count : int;
  start : Buffer.t;
  helpers : (string, int) Hashtbl.t;
  named_globals : (string, int) Hashtbl.t;
  mutable exports : (string * int) list;  (** Functions, by export name. *)
  mutable elements : int list;  (** Table slots' functions, reversed. *)
  mutable element_count : int;
  mutable apply : int;  (** The function that applies a closure. *)
  names : (int, string) Hashtbl.t;
      (** Function names for the name section, so traps show where. *)
}

let new_module strings =
  {
    strings;
    signatures = Hashtbl.create 32;
    signature_list = [];
    imports = [];
    imported_functions = 0;
    imported_globals = 0;
    bodies = Hashtbl.create 64;
    function_count = 0;
    globals = [];
    global_count = 0;
    data = [];
    data_count = 0;
    start = Buffer.create 64;
    helpers = Hashtbl.create 32;
    named_globals = Hashtbl.create 16;
    exports = [];
    elements = [];
    element_count = 0;
    apply = 0;
    names = Hashtbl.create 64;
  }

let signature m params results =
  match Hashtbl.find_opt m.signatures (params, results) with
  | Some index -> index
  | None ->
      let index = fixed_types + Hashtbl.length m.signatures in
      Hashtbl.replace m.signatures (params, results) index;
      m.signature_list <- (params, results) :: m.signature_list;
      index

let import_function m ~module_name ~field params results =
  if m.function_count > 0 then
    invalid_arg "Wasm_emit: an import after a defined function";
  let index = m.imported_functions in
  m.imports <-
    (module_name, field, Import_function (signature m params results))
    :: m.imports;
  m.imported_functions <- index + 1;
  index

let import_global m ~module_name ~field t =
  if m.global_count > 0 then
    invalid_arg "Wasm_emit: an import after a defined global";
  let index = m.imported_globals in
  m.imports <- (module_name, field, Import_global t) :: m.imports;
  m.imported_globals <- index + 1;
  index

let reserve m params results =
  let index = m.imported_functions + m.function_count in
  m.function_count <- m.function_count + 1;
  Hashtbl.replace m.bodies index (signature m params results, "");
  index

let define m index body =
  let t, _ = Hashtbl.find m.bodies index in
  Hashtbl.replace m.bodies index (t, body)

(* A mutable global with its initializer expression, without the [end]. *)
let global m t init =
  let index = m.imported_globals + m.global_count in
  m.global_count <- m.global_count + 1;
  let b = Buffer.create 8 in
  valtype b t;
  byte b 0x01;
  init b;
  byte b 0x0b;
  m.globals <- (t, Buffer.contents b) :: m.globals;
  index

let passive m bytes =
  let index = m.data_count in
  m.data_count <- index + 1;
  m.data <- bytes :: m.data;
  index

let export m name index = m.exports <- (name, index) :: m.exports

(* A table slot for [call_indirect] through a closure. *)
let add_slot m index =
  let slot = m.element_count in
  m.element_count <- slot + 1;
  m.elements <- index :: m.elements;
  slot

(* The start function sets [global] to a new array of [length] elements
   stored as [bytes]. *)
let fill_at_start m global ~array_type ~length bytes =
  let segment = passive m bytes in
  i32_const m.start 0;
  i32_const m.start length;
  array_new_data m.start array_type segment;
  global_set m.start global

(* {1 Function bodies} *)

(* The loop of a string fold keeps the string and an index in place of the
   list. *)
type fused_list = {
  tail : int;  (** The IR local of the rest of the list. *)
  index : int;  (** The Wasm local of the current code point's index. *)
  width : int;  (** The Wasm local of its width in code units. *)
}

type fn = {
  code : Buffer.t;
  ir : (int, int) Hashtbl.t;  (** IR local to Wasm local. *)
  mutable count : int;  (** Wasm locals so far, parameters included. *)
  mutable extra : valtype list;  (** Locals after the parameters, reversed. *)
  mutable fused : fused_list option;  (** Set in a string fold's loop. *)
}

let new_fn parameters =
  {
    code = Buffer.create 64;
    ir = Hashtbl.create 8;
    count = List.length parameters;
    extra = [];
    fused = None;
  }

let local f t =
  let n = f.count in
  f.count <- n + 1;
  f.extra <- t :: f.extra;
  n

let ir_local f index =
  match Hashtbl.find_opt f.ir index with
  | Some n -> n
  | None ->
      let n = local f Any in
      Hashtbl.replace f.ir index n;
      n

(* The body as the code section stores it: grouped locals, code, [end]. *)
let finish f =
  let groups =
    List.fold_left
      (fun acc t ->
        match acc with
        | (count, t') :: rest when t' = t -> (count + 1, t) :: rest
        | _ -> (1, t) :: acc)
      [] (List.rev f.extra)
    |> List.rev
  in
  let out = Buffer.create (Buffer.length f.code + 16) in
  vector out groups (fun out (count, t) ->
      unsigned out count;
      valtype out t);
  Buffer.add_buffer out f.code;
  end_ out;
  Buffer.contents out

(* A runtime function, emitted once per module on first use. [body] may ask
   for other helpers, including this one. *)
let helper m key params results body =
  match Hashtbl.find_opt m.helpers key with
  | Some index -> index
  | None ->
      let index = reserve m params results in
      Hashtbl.replace m.helpers key index;
      Hashtbl.replace m.names index key;
      let f = new_fn params in
      body f f.code;
      define m index (finish f);
      index

let named_global m key t init =
  match Hashtbl.find_opt m.named_globals key with
  | Some index -> index
  | None ->
      let index = global m t init in
      Hashtbl.replace m.named_globals key index;
      index

(* {1 Boxing} *)

let bool_of_i32 b = ref_i31 b

let i32_of_bool b =
  cast b i31_heap;
  i31_get_u b

let bool_const b value =
  i32_const b (if value then 1 else 0);
  bool_of_i32 b

(* A character is an [i31ref] of its code point with bit 30 set, so a host
   can tell it from a Boolean. *)
let char_mark = 0x40000000

let box_char b =
  i32_const b char_mark;
  i32_or b;
  ref_i31 b

let unbox_char b =
  cast b i31_heap;
  i31_get_u b;
  i32_const b 0x1fffff;
  i32_and b

let box_float b = struct_new b float_type

let unbox_float b =
  cast b float_type;
  struct_get b float_type 0

let box_word b = struct_new b word_type

let unbox_word b =
  cast b word_type;
  struct_get b word_type 0

(* A constructor of [datatype] from the values on the stack. *)
let construct_fields b ~datatype ~tag ~arity push =
  i32_const b datatype;
  i32_const b tag;
  push ();
  array_new_fixed b fields_type arity;
  struct_new b data_type

let data_field b index =
  cast b data_type;
  struct_get b data_type 2;
  i32_const b index;
  array_get b fields_type

let data_tag b =
  cast b data_type;
  struct_get b data_type 1
