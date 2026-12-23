type strings = Js_strings | Owned_strings

exception Refuse of string

let refuse message = raise_notrace (Refuse message)

(* The datatype field of values that a primitive builds without knowing the
   datatype: the pair of [primStringUncons] is read back as a record, and the
   [Maybe] and [List] it returns as tagged constructors. *)
let pair_datatype = -1
let primitive_datatype = -2

(* {1 Binary encoding} *)

let unsigned buffer n =
  let rec go n =
    let byte = n land 0x7f and rest = n lsr 7 in
    if rest = 0 then Buffer.add_char buffer (Char.chr byte)
    else (
      Buffer.add_char buffer (Char.chr (byte lor 0x80));
      go rest)
  in
  go n

let signed64 buffer (n : int64) =
  let rec go n =
    let byte = Int64.to_int (Int64.logand n 0x7fL) in
    let rest = Int64.shift_right n 7 in
    let finished =
      (rest = 0L && byte land 0x40 = 0) || (rest = -1L && byte land 0x40 <> 0)
    in
    if finished then Buffer.add_char buffer (Char.chr byte)
    else (
      Buffer.add_char buffer (Char.chr (byte lor 0x80));
      go rest)
  in
  go n

(* An [i32] immediate: [n] wraps to 32 bits, as [i32.const] reads it. *)
let signed32 buffer n = signed64 buffer (Int64.of_int32 (Int32.of_int n))
let byte buffer n = Buffer.add_char buffer (Char.chr n)

(* Text or bytes after their length. *)
let sized buffer text =
  unsigned buffer (String.length text);
  Buffer.add_string buffer text

let section output id body =
  byte output id;
  unsigned output (Buffer.length body);
  Buffer.add_buffer output body

let module_header = "\x00asm\x01\x00\x00\x00"

let cli_artifact_header =
  let marker = Buffer.create 12 in
  sized marker "ag2o.cli";
  let output = Buffer.create 24 in
  Buffer.add_string output module_header;
  section output 0 marker;
  Buffer.contents output

let has_cli_artifact_header bytes =
  let length = String.length cli_artifact_header in
  String.length bytes > length
  && bytes.[length] = '\x01'
  && String.starts_with ~prefix:cli_artifact_header bytes

let vector buffer items write =
  unsigned buffer (List.length items);
  List.iter (write buffer) items

(* {1 Types}

   Type 0 is [(array (mut i16))] in a group of its own, the exact type that
   the [wasm:js-string] builtins name. The other data types share one
   recursion group, so the two structs of one [i64] stay distinct types.
   Function types follow, one group each, interned by signature. *)

type valtype =
  | Any
  | Extern
  | Ref_extern
  | I32
  | I64
  | F64
  | Ref of int
  | Ref_null of int

let units_type = 0
let fields_type = 1
let data_type = 2
let nat_type = 3
let closure_type = 4
let float_type = 5
let word_type = 6
let table_type = 7
let limbs_type = 8
let big_type = 9
let fixed_types = 10

let valtype b = function
  | Any -> byte b 0x6e
  | Extern -> byte b 0x6f
  | Ref_extern ->
      byte b 0x64;
      byte b 0x6f
  | I32 -> byte b 0x7f
  | I64 -> byte b 0x7e
  | F64 -> byte b 0x7c
  | Ref t ->
      byte b 0x64;
      signed32 b t
  | Ref_null t ->
      byte b 0x63;
      signed32 b t

let fixed_type_section b =
  (* (array (mut i16)) *)
  byte b 0x5e;
  byte b 0x77;
  byte b 0x01;
  byte b 0x4e;
  unsigned b (fixed_types - 1);
  (* fields: (array (mut anyref)) *)
  byte b 0x5e;
  valtype b Any;
  byte b 0x01;
  (* data: datatype, tag, fields *)
  byte b 0x5f;
  unsigned b 3;
  valtype b I32;
  byte b 0x00;
  valtype b I32;
  byte b 0x00;
  valtype b (Ref fields_type);
  byte b 0x00;
  (* nat *)
  byte b 0x5f;
  unsigned b 1;
  valtype b I64;
  byte b 0x00;
  (* closure: table slot, captured values *)
  byte b 0x5f;
  unsigned b 2;
  valtype b I32;
  byte b 0x00;
  valtype b (Ref fields_type);
  byte b 0x00;
  (* float *)
  byte b 0x5f;
  unsigned b 1;
  valtype b F64;
  byte b 0x00;
  (* word *)
  byte b 0x5f;
  unsigned b 1;
  valtype b I64;
  byte b 0x00;
  (* table: (array i32) *)
  byte b 0x5e;
  valtype b I32;
  byte b 0x00;
  (* limbs: (array (mut i32)), base 2³² from the least significant *)
  byte b 0x5e;
  valtype b I32;
  byte b 0x01;
  (* a natural of 2⁶³ or more: its limbs *)
  byte b 0x5f;
  unsigned b 1;
  valtype b (Ref_null limbs_type);
  byte b 0x00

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

(* {1 Instructions} *)

let gc b op =
  byte b 0xfb;
  unsigned b op

let any_heap = 0x6e - 0x80
let i31_heap = 0x6c - 0x80

let ref_null b heap =
  byte b 0xd0;
  signed32 b heap

let ref_null_any b = ref_null b any_heap
let ref_is_null b = byte b 0xd1

let i32_const b n =
  byte b 0x41;
  signed32 b n

let i64_const b n =
  byte b 0x42;
  signed64 b n

let f64_const b x =
  byte b 0x44;
  let bits = Int64.bits_of_float x in
  for i = 0 to 7 do
    byte b
      (Int64.to_int
         (Int64.logand (Int64.shift_right_logical bits (8 * i)) 0xffL))
  done

let local_get b n =
  byte b 0x20;
  unsigned b n

let local_set b n =
  byte b 0x21;
  unsigned b n

let local_tee b n =
  byte b 0x22;
  unsigned b n

let global_get b n =
  byte b 0x23;
  unsigned b n

let global_set b n =
  byte b 0x24;
  unsigned b n

let call b n =
  byte b 0x10;
  unsigned b n

let call_indirect b signature =
  byte b 0x11;
  unsigned b signature;
  unsigned b 0

let cast b heap =
  gc b 0x16;
  signed32 b heap

let test b heap =
  gc b 0x14;
  signed32 b heap

let struct_new b t =
  gc b 0x00;
  unsigned b t

let struct_get b t field =
  gc b 0x02;
  unsigned b t;
  unsigned b field

let array_new_default b t =
  gc b 0x07;
  unsigned b t

let array_new_fixed b t n =
  gc b 0x08;
  unsigned b t;
  unsigned b n

let array_new_data b t segment =
  gc b 0x09;
  unsigned b t;
  unsigned b segment

let array_get b t =
  gc b 0x0b;
  unsigned b t

let array_get_u b t =
  gc b 0x0d;
  unsigned b t

let array_set b t =
  gc b 0x0e;
  unsigned b t

let array_len b = gc b 0x0f

let array_copy b t =
  gc b 0x11;
  unsigned b t;
  unsigned b t

let any_of_extern b = gc b 0x1a
let extern_of_any b = gc b 0x1b
let ref_i31 b = gc b 0x1c
let i31_get_u b = gc b 0x1e
let block_type b = function None -> byte b 0x40 | Some t -> valtype b t

let if_ b result =
  byte b 0x04;
  block_type b result

let block b =
  byte b 0x02;
  byte b 0x40

let loop b =
  byte b 0x03;
  byte b 0x40

let br b depth =
  byte b 0x0c;
  unsigned b depth

let br_if b depth =
  byte b 0x0d;
  unsigned b depth

let else_ b = byte b 0x05
let end_ b = byte b 0x0b
let unreachable b = byte b 0x00
let return_ b = byte b 0x0f

(* Numeric instructions by name, for readability in the runtime below. *)
let i32_eqz b = byte b 0x45
let i32_eq b = byte b 0x46
let i32_ne b = byte b 0x47
let i32_lt_s b = byte b 0x48
let i32_lt_u b = byte b 0x49
let i32_gt_s b = byte b 0x4a
let i32_gt_u b = byte b 0x4b
let i32_le_u b = byte b 0x4d
let i32_ge_s b = byte b 0x4e
let i32_ge_u b = byte b 0x4f
let i32_add b = byte b 0x6a
let i32_sub b = byte b 0x6b
let i32_mul b = byte b 0x6c
let i32_div_u b = byte b 0x6e
let i32_rem_u b = byte b 0x70
let i32_and b = byte b 0x71
let i32_or b = byte b 0x72
let i32_shl b = byte b 0x74
let i32_shr_s b = byte b 0x75
let i32_shr_u b = byte b 0x76
let i32_clz b = byte b 0x67
let i64_eqz b = byte b 0x50
let i64_eq b = byte b 0x51
let i64_ne b = byte b 0x52
let i64_lt_s b = byte b 0x53
let i64_lt_u b = byte b 0x54
let i64_gt_u b = byte b 0x56
let i64_ge_s b = byte b 0x59
let i64_add b = byte b 0x7c
let i64_sub b = byte b 0x7d
let i64_mul b = byte b 0x7e
let i64_div_u b = byte b 0x80
let i64_rem_u b = byte b 0x82
let i64_and b = byte b 0x83
let i64_or b = byte b 0x84
let i64_shl b = byte b 0x86
let i64_shr_u b = byte b 0x88
let i32_wrap_i64 b = byte b 0xa7
let i64_extend_i32_u b = byte b 0xad
let f64_eq b = byte b 0x61
let f64_ne b = byte b 0x62
let f64_lt b = byte b 0x63
let f64_le b = byte b 0x65
let f64_abs b = byte b 0x99
let f64_neg b = byte b 0x9a
let f64_trunc b = byte b 0x9d
let f64_sqrt b = byte b 0x9f
let f64_add b = byte b 0xa0
let f64_sub b = byte b 0xa1
let f64_mul b = byte b 0xa2
let f64_div b = byte b 0xa3
let f64_convert_i64_u b = byte b 0xba
let i64_reinterpret_f64 b = byte b 0xbd
let f64_reinterpret_i64 b = byte b 0xbf
let select b = byte b 0x1b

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
