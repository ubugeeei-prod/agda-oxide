type strings = Js_strings | Owned_strings

type output = {
  bytes : string;
  records : (int * string array) list;
  strings : strings;
  uses_strings : bool;
  glue : string;
}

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

let name buffer text =
  unsigned buffer (String.length text);
  Buffer.add_string buffer text

let section output id body =
  byte output id;
  unsigned output (Buffer.length body);
  Buffer.add_buffer output body

let module_header = "\x00asm\x01\x00\x00\x00"

let cli_artifact_header =
  let marker = Buffer.create 12 in
  name marker "ag2o.cli";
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
  mutable exports : (string * int * int) list;
  mutable elements : int list;  (** Table slots' functions, reversed. *)
  mutable element_count : int;
  mutable apply : int;  (** The function that applies a closure. *)
  names : (int, string) Hashtbl.t;
      (** Function names for the name section, so traps show where. *)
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

let export m name kind index = m.exports <- (name, kind, index) :: m.exports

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
let select b = byte b 0x1b

(* {1 Function bodies} *)

type fn = {
  code : Buffer.t;
  ir : (int, int) Hashtbl.t;  (** IR local to Wasm local. *)
  mutable count : int;  (** Wasm locals so far, parameters included. *)
  mutable extra : valtype list;  (** Locals after the parameters, reversed. *)
  mutable fused : (int * int * int) option;
      (** In a string fold's loop: the IR local of the rest of the list, and the
          Wasm locals of the index and of the current code point's width. *)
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

(* {1 Strings}

   Under [Js_strings] a string is a JavaScript string reached through
   [any.convert_extern] and handled by the [wasm:js-string] builtins; under
   [Owned_strings] it is an [(array (mut i16))] of UTF-16 code units that no
   code mutates after it is built. Both are UTF-16, so everything else below
   is written once over five operations: length, code unit, concatenation,
   slice and conversion from a fresh array of code units. *)

let builtin m field =
  match Hashtbl.find_opt m.helpers ("wasm:js-string " ^ field) with
  | Some index -> index
  | None -> invalid_arg ("Wasm_emit: builtin not imported: " ^ field)

let js_builtins =
  [
    ("length", [ Extern ], [ I32 ]);
    ("charCodeAt", [ Extern; I32 ], [ I32 ]);
    ("concat", [ Extern; Extern ], [ Ref_extern ]);
    ("substring", [ Extern; I32; I32 ], [ Ref_extern ]);
    ("equals", [ Extern; Extern ], [ I32 ]);
    ("fromCharCodeArray", [ Ref_null units_type; I32; I32 ], [ Ref_extern ]);
  ]

let import_builtins m =
  List.iter
    (fun (field, params, results) ->
      let index =
        import_function m ~module_name:"wasm:js-string" ~field params results
      in
      Hashtbl.replace m.helpers ("wasm:js-string " ^ field) index)
    js_builtins

let js m field = builtin m field

let string_length m =
  helper m "string length" [ Any ] [ I32 ] (fun _ b ->
      local_get b 0;
      match m.strings with
      | Js_strings ->
          extern_of_any b;
          call b (js m "length")
      | Owned_strings ->
          cast b units_type;
          array_len b)

let string_unit m =
  helper m "string unit" [ Any; I32 ] [ I32 ] (fun _ b ->
      local_get b 0;
      match m.strings with
      | Js_strings ->
          extern_of_any b;
          local_get b 1;
          call b (js m "charCodeAt")
      | Owned_strings ->
          cast b units_type;
          local_get b 1;
          array_get_u b units_type)

(* A copy of [length] units of [source] from [offset] in a new array. *)
let copy_units b ~source ~offset ~length ~into =
  length ();
  array_new_default b units_type;
  local_tee b into;
  i32_const b 0;
  source ();
  offset ();
  length ();
  array_copy b units_type

let string_slice m =
  helper m "string slice" [ Any; I32; I32 ] [ Any ] (fun f b ->
      match m.strings with
      | Js_strings ->
          local_get b 0;
          extern_of_any b;
          local_get b 1;
          local_get b 2;
          call b (js m "substring");
          any_of_extern b
      | Owned_strings ->
          let copy = local f (Ref_null units_type) in
          local_get b 1;
          i32_eqz b;
          local_get b 2;
          local_get b 0;
          call b (string_length m);
          i32_eq b;
          i32_and b;
          if_ b None;
          local_get b 0;
          return_ b;
          end_ b;
          copy_units b
            ~source:(fun () ->
              local_get b 0;
              cast b units_type)
            ~offset:(fun () -> local_get b 1)
            ~length:(fun () ->
              local_get b 2;
              local_get b 1;
              i32_sub b)
            ~into:copy;
          local_get b copy)

(* A string of the first [n] units of a fresh array, which the caller no
   longer changes. *)
let string_of_units m =
  helper m "string of units" [ Ref_null units_type; I32 ] [ Any ] (fun f b ->
      match m.strings with
      | Js_strings ->
          local_get b 0;
          i32_const b 0;
          local_get b 1;
          call b (js m "fromCharCodeArray");
          any_of_extern b
      | Owned_strings ->
          let copy = local f (Ref_null units_type) in
          local_get b 1;
          local_get b 0;
          array_len b;
          i32_eq b;
          if_ b None;
          local_get b 0;
          return_ b;
          end_ b;
          copy_units b
            ~source:(fun () -> local_get b 0)
            ~offset:(fun () -> i32_const b 0)
            ~length:(fun () -> local_get b 1)
            ~into:copy;
          local_get b copy)

let string_append m =
  helper m "string append" [ Any; Any ] [ Any ] (fun f b ->
      match m.strings with
      | Js_strings ->
          local_get b 0;
          extern_of_any b;
          local_get b 1;
          extern_of_any b;
          call b (js m "concat");
          any_of_extern b
      | Owned_strings ->
          let left = local f I32 and right = local f I32 in
          let result = local f (Ref_null units_type) in
          let length = string_length m in
          local_get b 0;
          call b length;
          local_tee b left;
          i32_eqz b;
          if_ b None;
          local_get b 1;
          return_ b;
          end_ b;
          local_get b 1;
          call b length;
          local_tee b right;
          i32_eqz b;
          if_ b None;
          local_get b 0;
          return_ b;
          end_ b;
          local_get b left;
          local_get b right;
          i32_add b;
          array_new_default b units_type;
          local_tee b result;
          i32_const b 0;
          local_get b 0;
          cast b units_type;
          i32_const b 0;
          local_get b left;
          array_copy b units_type;
          local_get b result;
          local_get b left;
          local_get b 1;
          cast b units_type;
          i32_const b 0;
          local_get b right;
          array_copy b units_type;
          local_get b result)

let string_equal m =
  helper m "string equal" [ Any; Any ] [ I32 ] (fun f b ->
      match m.strings with
      | Js_strings ->
          local_get b 0;
          extern_of_any b;
          local_get b 1;
          extern_of_any b;
          call b (js m "equals")
      | Owned_strings ->
          let n = local f I32 and i = local f I32 in
          let x = local f (Ref_null units_type)
          and y = local f (Ref_null units_type) in
          local_get b 0;
          cast b units_type;
          local_tee b x;
          array_len b;
          local_tee b n;
          local_get b 1;
          cast b units_type;
          local_tee b y;
          array_len b;
          i32_ne b;
          if_ b None;
          i32_const b 0;
          return_ b;
          end_ b;
          block b;
          loop b;
          local_get b i;
          local_get b n;
          i32_ge_u b;
          br_if b 1;
          local_get b x;
          local_get b i;
          array_get_u b units_type;
          local_get b y;
          local_get b i;
          array_get_u b units_type;
          i32_ne b;
          if_ b None;
          i32_const b 0;
          return_ b;
          end_ b;
          local_get b i;
          i32_const b 1;
          i32_add b;
          local_set b i;
          br b 0;
          end_ b;
          end_ b;
          i32_const b 1)

(* The code point at [index] of a string and its width in units, which
   [decode] leaves in the two locals. A high surrogate followed by a low one
   is one code point. *)
let decode m b ~string ~index ~length ~code ~width =
  local_get b string;
  local_get b index;
  call b (string_unit m);
  local_set b code;
  i32_const b 1;
  local_set b width;
  local_get b code;
  i32_const b 0xfc00;
  i32_and b;
  i32_const b 0xd800;
  i32_eq b;
  local_get b index;
  i32_const b 1;
  i32_add b;
  local_get b length;
  i32_lt_u b;
  i32_and b;
  if_ b None;
  let low = width in
  local_get b string;
  local_get b index;
  i32_const b 1;
  i32_add b;
  call b (string_unit m);
  local_set b low;
  local_get b low;
  i32_const b 0xfc00;
  i32_and b;
  i32_const b 0xdc00;
  i32_eq b;
  if_ b None;
  local_get b code;
  i32_const b 0xd800;
  i32_sub b;
  i32_const b 10;
  i32_shl b;
  local_get b low;
  i32_const b 0xdc00;
  i32_sub b;
  i32_add b;
  i32_const b 0x10000;
  i32_add b;
  local_set b code;
  i32_const b 2;
  local_set b width;
  else_ b;
  i32_const b 1;
  local_set b width;
  end_ b;
  end_ b

(* {2 A growable buffer of code units}

   [show] and its relatives write into one module-wide array. They call no
   compiled code while they write, so the buffer is never shared. *)

let buffer_global m =
  named_global m "buffer" (Ref_null units_type) (fun b -> ref_null b units_type)

let buffer_length m =
  named_global m "buffer length" I32 (fun b -> i32_const b 0)

let buffer_reset m =
  helper m "buffer reset" [] [] (fun _ b ->
      let buffer = buffer_global m and length = buffer_length m in
      global_get b buffer;
      byte b 0xd1 (* ref.is_null *);
      if_ b None;
      i32_const b 64;
      array_new_default b units_type;
      global_set b buffer;
      end_ b;
      i32_const b 0;
      global_set b length)

let buffer_push m =
  helper m "buffer push" [ I32 ] [] (fun f b ->
      let buffer = buffer_global m and length = buffer_length m in
      let grown = local f (Ref_null units_type) in
      global_get b length;
      global_get b buffer;
      array_len b;
      i32_ge_u b;
      if_ b None;
      global_get b length;
      i32_const b 2;
      i32_mul b;
      array_new_default b units_type;
      local_tee b grown;
      i32_const b 0;
      global_get b buffer;
      i32_const b 0;
      global_get b length;
      array_copy b units_type;
      local_get b grown;
      global_set b buffer;
      end_ b;
      global_get b buffer;
      global_get b length;
      local_get b 0;
      array_set b units_type;
      global_get b length;
      i32_const b 1;
      i32_add b;
      global_set b length)

let buffer_push_code m =
  helper m "buffer push code" [ I32 ] [] (fun _ b ->
      let push = buffer_push m in
      local_get b 0;
      i32_const b 0xffff;
      i32_gt_u b;
      if_ b None;
      local_get b 0;
      i32_const b 0x10000;
      i32_sub b;
      i32_const b 10;
      i32_shr_u b;
      i32_const b 0xd800;
      i32_or b;
      call b push;
      local_get b 0;
      i32_const b 0x3ff;
      i32_and b;
      i32_const b 0xdc00;
      i32_or b;
      call b push;
      else_ b;
      local_get b 0;
      call b push;
      end_ b)

let buffer_take m =
  helper m "buffer take" [] [ Any ] (fun f b ->
      let buffer = buffer_global m and length = buffer_length m in
      match m.strings with
      | Js_strings ->
          global_get b buffer;
          i32_const b 0;
          global_get b length;
          call b (js m "fromCharCodeArray");
          any_of_extern b
      | Owned_strings ->
          let copy = local f (Ref_null units_type) in
          copy_units b
            ~source:(fun () -> global_get b buffer)
            ~offset:(fun () -> i32_const b 0)
            ~length:(fun () -> global_get b length)
            ~into:copy;
          local_get b copy)

(* Reverse the units of the buffer from [start] to its end. *)
let buffer_reverse m =
  helper m "buffer reverse" [ I32 ] [] (fun f b ->
      let buffer = buffer_global m and length = buffer_length m in
      let i = local f I32 and j = local f I32 and t = local f I32 in
      local_get b 0;
      local_set b i;
      global_get b length;
      i32_const b 1;
      i32_sub b;
      local_set b j;
      block b;
      loop b;
      local_get b i;
      local_get b j;
      i32_ge_s b;
      br_if b 1;
      global_get b buffer;
      local_get b i;
      array_get_u b units_type;
      local_set b t;
      global_get b buffer;
      local_get b i;
      global_get b buffer;
      local_get b j;
      array_get_u b units_type;
      array_set b units_type;
      global_get b buffer;
      local_get b j;
      local_get b t;
      array_set b units_type;
      local_get b i;
      i32_const b 1;
      i32_add b;
      local_set b i;
      local_get b j;
      i32_const b 1;
      i32_sub b;
      local_set b j;
      br b 0;
      end_ b;
      end_ b)

(* The decimal digits of an unsigned [i64]. *)
let buffer_push_decimal m =
  helper m "buffer push decimal" [ I64 ] [] (fun f b ->
      let start = local f I32 in
      global_get b (buffer_length m);
      local_set b start;
      loop b;
      local_get b 0;
      i64_const b 10L;
      i64_rem_u b;
      i32_wrap_i64 b;
      i32_const b 48;
      i32_add b;
      call b (buffer_push m);
      local_get b 0;
      i64_const b 10L;
      i64_div_u b;
      local_tee b 0;
      i64_const b 0L;
      i64_ne b;
      br_if b 0;
      end_ b;
      local_get b start;
      call b (buffer_reverse m))

let push_ascii m b text =
  String.iter
    (fun c ->
      i32_const b (Char.code c);
      call b (buffer_push m))
    text

(* {2 Naturals}

   A natural below [small_limit] is an [i31ref] of n + 2: Booleans take 0
   and 1 and characters set bit 30, so the three never meet. A natural below
   2⁶³ is a struct of one [i64], and a larger one a struct of its base-2³²
   limbs, least significant first, with no leading zero limb. Every natural
   has exactly one representation, the smallest that holds it, so equal
   naturals have equal representations. Each operation takes a fast path
   over the two smaller representations and falls back to the limbs, which
   only the runtime below mutates, and only while it builds them. *)

let small_limit = 0x3fff_fffe

(* The [i31ref] payload n + 2 of a small natural in local [x]. *)
let encoded b x =
  local_get b x;
  cast b i31_heap;
  i31_get_u b

(* Whether the naturals in locals [x] and [y] are both small. *)
let both_small b x y =
  local_get b x;
  test b i31_heap;
  local_get b y;
  test b i31_heap;
  i32_and b

let nat_of_u64 m =
  helper m "nat of u64" [ I64 ] [ Any ] (fun _ b ->
      local_get b 0;
      i64_const b (Int64.of_int small_limit);
      i64_lt_u b;
      if_ b None;
      local_get b 0;
      i32_wrap_i64 b;
      i32_const b 2;
      i32_add b;
      ref_i31 b;
      return_ b;
      end_ b;
      local_get b 0;
      i64_const b 0L;
      i64_ge_s b;
      if_ b None;
      local_get b 0;
      struct_new b nat_type;
      return_ b;
      end_ b;
      local_get b 0;
      i32_wrap_i64 b;
      local_get b 0;
      i64_const b 32L;
      i64_shr_u b;
      i32_wrap_i64 b;
      array_new_fixed b limbs_type 2;
      struct_new b big_type)

(* The value of a natural below 2⁶³, or -1 for a larger one. *)
let nat_value m =
  helper m "nat value" [ Any ] [ I64 ] (fun _ b ->
      local_get b 0;
      test b i31_heap;
      if_ b (Some I64);
      encoded b 0;
      i32_const b 2;
      i32_sub b;
      i64_extend_i32_u b;
      else_ b;
      local_get b 0;
      test b nat_type;
      if_ b (Some I64);
      local_get b 0;
      cast b nat_type;
      struct_get b nat_type 0;
      else_ b;
      i64_const b (-1L);
      end_ b;
      end_ b)

(* The limbs of any natural; a natural below 2⁶³ gets two fresh ones. *)
let nat_limbs m =
  helper m "nat limbs" [ Any ] [ Ref_null limbs_type ] (fun f b ->
      let x = local f I64 in
      local_get b 0;
      test b big_type;
      if_ b (Some (Ref_null limbs_type));
      local_get b 0;
      cast b big_type;
      struct_get b big_type 0;
      else_ b;
      local_get b 0;
      call b (nat_value m);
      local_tee b x;
      i32_wrap_i64 b;
      local_get b x;
      i64_const b 32L;
      i64_shr_u b;
      i32_wrap_i64 b;
      array_new_fixed b limbs_type 2;
      end_ b)

(* The number of limbs without leading zeros. *)
let limbs_size m =
  helper m "limbs size" [ Ref_null limbs_type ] [ I32 ] (fun f b ->
      let n = local f I32 in
      local_get b 0;
      array_len b;
      local_set b n;
      block b;
      loop b;
      local_get b n;
      i32_eqz b;
      br_if b 1;
      local_get b 0;
      local_get b n;
      i32_const b 1;
      i32_sub b;
      array_get b limbs_type;
      br_if b 1;
      local_get b n;
      i32_const b 1;
      i32_sub b;
      local_set b n;
      br b 0;
      end_ b;
      end_ b;
      local_get b n)

(* Limb [i] as an unsigned [i64], or 0 past the end. *)
let limb m =
  helper m "limb" [ Ref_null limbs_type; I32 ] [ I64 ] (fun _ b ->
      local_get b 1;
      local_get b 0;
      array_len b;
      i32_lt_u b;
      if_ b (Some I64);
      local_get b 0;
      local_get b 1;
      array_get b limbs_type;
      i64_extend_i32_u b;
      else_ b;
      i64_const b 0L;
      end_ b)

let limbs_copy m =
  helper m "limbs copy" [ Ref_null limbs_type ] [ Ref_null limbs_type ]
    (fun f b ->
      let copy = local f (Ref_null limbs_type) in
      local_get b 0;
      array_len b;
      array_new_default b limbs_type;
      local_tee b copy;
      i32_const b 0;
      local_get b 0;
      i32_const b 0;
      local_get b 0;
      array_len b;
      array_copy b limbs_type;
      local_get b copy)

(* The natural that fresh limbs denote, in its smallest representation. *)
let nat_of_limbs m =
  helper m "nat of limbs" [ Ref_null limbs_type ] [ Any ] (fun f b ->
      let n = local f I32 and copy = local f (Ref_null limbs_type) in
      local_get b 0;
      call b (limbs_size m);
      local_tee b n;
      i32_const b 2;
      i32_le_u b;
      if_ b None;
      local_get b 0;
      i32_const b 0;
      call b (limb m);
      local_get b 0;
      i32_const b 1;
      call b (limb m);
      i64_const b 32L;
      i64_shl b;
      i64_or b;
      call b (nat_of_u64 m);
      return_ b;
      end_ b;
      local_get b n;
      local_get b 0;
      array_len b;
      i32_eq b;
      if_ b None;
      local_get b 0;
      struct_new b big_type;
      return_ b;
      end_ b;
      local_get b n;
      array_new_default b limbs_type;
      local_tee b copy;
      i32_const b 0;
      local_get b 0;
      i32_const b 0;
      local_get b n;
      array_copy b limbs_type;
      local_get b copy;
      struct_new b big_type)

(* A loop over limb indices [i] from 0 below the length of [dest]. *)
let each_limb b ~i ~dest body =
  i32_const b 0;
  local_set b i;
  block b;
  loop b;
  local_get b i;
  local_get b dest;
  array_len b;
  i32_ge_u b;
  br_if b 1;
  body ();
  local_get b i;
  i32_const b 1;
  i32_add b;
  local_set b i;
  br b 0;
  end_ b;
  end_ b

(* [dest] := [a] + [b]; [dest] has room for the carry. *)
let limbs_add m =
  let l = Ref_null limbs_type in
  helper m "limbs add" [ l; l; l ] [] (fun f b ->
      let i = local f I32 and t = local f I64 in
      each_limb b ~i ~dest:0 (fun () ->
          local_get b 1;
          local_get b i;
          call b (limb m);
          local_get b 2;
          local_get b i;
          call b (limb m);
          i64_add b;
          local_get b t;
          i64_const b 32L;
          i64_shr_u b;
          i64_add b;
          local_set b t;
          local_get b 0;
          local_get b i;
          local_get b t;
          i32_wrap_i64 b;
          array_set b limbs_type))

(* [dest] := [a] - [b] for [a] at least [b]; [dest] may be [a]. *)
let limbs_sub m =
  let l = Ref_null limbs_type in
  helper m "limbs sub" [ l; l; l ] [] (fun f b ->
      let i = local f I32 and t = local f I64 and borrow = local f I64 in
      each_limb b ~i ~dest:0 (fun () ->
          local_get b 1;
          local_get b i;
          call b (limb m);
          local_get b 2;
          local_get b i;
          call b (limb m);
          i64_sub b;
          local_get b borrow;
          i64_sub b;
          local_tee b t;
          i64_const b 0L;
          i64_lt_s b;
          i64_extend_i32_u b;
          local_set b borrow;
          local_get b 0;
          local_get b i;
          local_get b t;
          i32_wrap_i64 b;
          array_set b limbs_type))

let big_add m =
  let l = Ref_null limbs_type in
  helper m "big add" [ l; l ] [ Any ] (fun f b ->
      let dest = local f l in
      local_get b 0;
      array_len b;
      local_get b 1;
      array_len b;
      local_get b 0;
      array_len b;
      local_get b 1;
      array_len b;
      i32_gt_u b;
      select b;
      i32_const b 1;
      i32_add b;
      array_new_default b limbs_type;
      local_tee b dest;
      local_get b 0;
      local_get b 1;
      call b (limbs_add m);
      local_get b dest;
      call b (nat_of_limbs m))

let big_sub m =
  let l = Ref_null limbs_type in
  helper m "big sub" [ l; l ] [ Any ] (fun f b ->
      let dest = local f l in
      local_get b 0;
      array_len b;
      array_new_default b limbs_type;
      local_tee b dest;
      local_get b 0;
      local_get b 1;
      call b (limbs_sub m);
      local_get b dest;
      call b (nat_of_limbs m))

(* -1, 0 or 1 as [a] is below, equal to or above [b]. *)
let big_compare m =
  let l = Ref_null limbs_type in
  helper m "big compare" [ l; l ] [ I32 ] (fun f b ->
      let n = local f I32 and other = local f I32 in
      let x = local f I32 and y = local f I32 in
      let answer below above =
        i32_const b (-1);
        i32_const b 1;
        local_get b below;
        local_get b above;
        i32_lt_u b;
        select b;
        return_ b
      in
      local_get b 0;
      call b (limbs_size m);
      local_tee b n;
      local_get b 1;
      call b (limbs_size m);
      local_tee b other;
      i32_ne b;
      if_ b None;
      answer n other;
      end_ b;
      block b;
      loop b;
      local_get b n;
      i32_eqz b;
      br_if b 1;
      local_get b n;
      i32_const b 1;
      i32_sub b;
      local_set b n;
      local_get b 0;
      local_get b n;
      array_get b limbs_type;
      local_set b x;
      local_get b 1;
      local_get b n;
      array_get b limbs_type;
      local_set b y;
      local_get b x;
      local_get b y;
      i32_ne b;
      if_ b None;
      answer x y;
      end_ b;
      br b 0;
      end_ b;
      end_ b;
      i32_const b 0)

let big_mul m =
  let l = Ref_null limbs_type in
  helper m "big mul" [ l; l ] [ Any ] (fun f b ->
      let na = local f I32 and nb = local f I32 in
      let i = local f I32 and j = local f I32 in
      let ai = local f I64 and t = local f I64 and r = local f l in
      local_get b 0;
      call b (limbs_size m);
      local_set b na;
      local_get b 1;
      call b (limbs_size m);
      local_tee b nb;
      local_get b na;
      i32_add b;
      array_new_default b limbs_type;
      local_set b r;
      block b;
      loop b;
      local_get b i;
      local_get b na;
      i32_ge_u b;
      br_if b 1;
      local_get b 0;
      local_get b i;
      call b (limb m);
      local_set b ai;
      i64_const b 0L;
      local_set b t;
      i32_const b 0;
      local_set b j;
      block b;
      loop b;
      local_get b j;
      local_get b nb;
      i32_ge_u b;
      br_if b 1;
      (* t = ai × b[j] + r[i + j] + carry, which stays below 2⁶⁴. *)
      local_get b ai;
      local_get b 1;
      local_get b j;
      call b (limb m);
      i64_mul b;
      local_get b r;
      local_get b i;
      local_get b j;
      i32_add b;
      call b (limb m);
      i64_add b;
      local_get b t;
      i64_const b 32L;
      i64_shr_u b;
      i64_add b;
      local_set b t;
      local_get b r;
      local_get b i;
      local_get b j;
      i32_add b;
      local_get b t;
      i32_wrap_i64 b;
      array_set b limbs_type;
      local_get b j;
      i32_const b 1;
      i32_add b;
      local_set b j;
      br b 0;
      end_ b;
      end_ b;
      local_get b r;
      local_get b i;
      local_get b nb;
      i32_add b;
      local_get b t;
      i64_const b 32L;
      i64_shr_u b;
      i32_wrap_i64 b;
      array_set b limbs_type;
      local_get b i;
      i32_const b 1;
      i32_add b;
      local_set b i;
      br b 0;
      end_ b;
      end_ b;
      local_get b r;
      call b (nat_of_limbs m))

(* Divide the limbs in place by a nonzero [d] below 2³², and answer the
   remainder. *)
let limbs_div_small m =
  helper m "limbs div small" [ Ref_null limbs_type; I32 ] [ I32 ] (fun f b ->
      let i = local f I32 and r = local f I64 and t = local f I64 in
      let d = local f I64 in
      local_get b 1;
      i64_extend_i32_u b;
      local_set b d;
      local_get b 0;
      array_len b;
      local_set b i;
      block b;
      loop b;
      local_get b i;
      i32_eqz b;
      br_if b 1;
      local_get b i;
      i32_const b 1;
      i32_sub b;
      local_set b i;
      local_get b r;
      i64_const b 32L;
      i64_shl b;
      local_get b 0;
      local_get b i;
      call b (limb m);
      i64_or b;
      local_set b t;
      local_get b 0;
      local_get b i;
      local_get b t;
      local_get b d;
      i64_div_u b;
      i32_wrap_i64 b;
      array_set b limbs_type;
      local_get b t;
      local_get b d;
      i64_rem_u b;
      local_set b r;
      br b 0;
      end_ b;
      end_ b;
      local_get b r;
      i32_wrap_i64 b)

(* The quotient and remainder of [n] by a nonzero [d], one bit at a time:
   bounded by the bits of [n] times the limbs of [d]. *)
let big_divmod m =
  let l = Ref_null limbs_type in
  helper m "big divmod" [ l; l ] [ Any; Any ] (fun f b ->
      let q = local f l and r = local f l in
      let i = local f I32 and k = local f I32 in
      let carry = local f I32 and v = local f I32 in
      local_get b 0;
      call b (limbs_size m);
      local_tee b i;
      array_new_default b limbs_type;
      local_set b q;
      local_get b 1;
      call b (limbs_size m);
      i32_const b 1;
      i32_add b;
      array_new_default b limbs_type;
      local_set b r;
      local_get b i;
      i32_const b 5;
      i32_shl b;
      local_set b i;
      block b;
      loop b;
      local_get b i;
      i32_eqz b;
      br_if b 1;
      local_get b i;
      i32_const b 1;
      i32_sub b;
      local_set b i;
      (* r := 2r + bit i of n *)
      local_get b 0;
      local_get b i;
      i32_const b 5;
      i32_shr_u b;
      array_get b limbs_type;
      local_get b i;
      i32_shr_u b;
      i32_const b 1;
      i32_and b;
      local_set b carry;
      each_limb b ~i:k ~dest:r (fun () ->
          local_get b r;
          local_get b k;
          array_get b limbs_type;
          local_set b v;
          local_get b r;
          local_get b k;
          local_get b v;
          i32_const b 1;
          i32_shl b;
          local_get b carry;
          i32_or b;
          array_set b limbs_type;
          local_get b v;
          i32_const b 31;
          i32_shr_u b;
          local_set b carry);
      local_get b r;
      local_get b 1;
      call b (big_compare m);
      i32_const b 0;
      i32_ge_s b;
      if_ b None;
      local_get b r;
      local_get b r;
      local_get b 1;
      call b (limbs_sub m);
      local_get b q;
      local_get b i;
      i32_const b 5;
      i32_shr_u b;
      local_get b q;
      local_get b i;
      i32_const b 5;
      i32_shr_u b;
      array_get b limbs_type;
      i32_const b 1;
      local_get b i;
      i32_shl b;
      i32_or b;
      array_set b limbs_type;
      end_ b;
      br b 0;
      end_ b;
      end_ b;
      local_get b q;
      call b (nat_of_limbs m);
      local_get b r;
      call b (nat_of_limbs m))

(* The nearest [f64] to the limbs of a natural of 2⁶³ or more: the top 64
   bits with a sticky bit for the rest, scaled by a power of two. *)
let big_to_float m =
  helper m "big to float" [ Ref_null limbs_type ] [ F64 ] (fun f b ->
      let n = local f I32 and s = local f I32 and k = local f I32 in
      let off = local f I32 and t = local f I64 and x = local f F64 in
      let step = local f I32 and j = local f I32 in
      let limb_at index =
        local_get b 0;
        index ();
        call b (limb m)
      in
      local_get b 0;
      call b (limbs_size m);
      local_tee b n;
      (* s = bit length - 64 *)
      i32_const b 5;
      i32_shl b;
      local_get b 0;
      local_get b n;
      i32_const b 1;
      i32_sub b;
      array_get b limbs_type;
      i32_clz b;
      i32_sub b;
      i32_const b 64;
      i32_sub b;
      local_tee b s;
      i32_const b 5;
      i32_shr_u b;
      local_set b k;
      local_get b s;
      i32_const b 31;
      i32_and b;
      local_set b off;
      limb_at (fun () -> local_get b k);
      limb_at (fun () ->
          local_get b k;
          i32_const b 1;
          i32_add b);
      i64_const b 32L;
      i64_shl b;
      i64_or b;
      local_get b off;
      i64_extend_i32_u b;
      i64_shr_u b;
      local_set b t;
      local_get b off;
      if_ b None;
      local_get b t;
      limb_at (fun () ->
          local_get b k;
          i32_const b 2;
          i32_add b);
      i64_const b 64L;
      local_get b off;
      i64_extend_i32_u b;
      i64_sub b;
      i64_shl b;
      i64_or b;
      local_set b t;
      (* The bits of limb k below the offset are sticky. *)
      limb_at (fun () -> local_get b k);
      i64_const b 1L;
      local_get b off;
      i64_extend_i32_u b;
      i64_shl b;
      i64_const b 1L;
      i64_sub b;
      i64_and b;
      i64_eqz b;
      i32_eqz b;
      if_ b None;
      local_get b t;
      i64_const b 1L;
      i64_or b;
      local_set b t;
      end_ b;
      end_ b;
      (* So are the limbs below k. *)
      block b;
      loop b;
      local_get b j;
      local_get b k;
      i32_ge_u b;
      br_if b 1;
      local_get b 0;
      local_get b j;
      array_get b limbs_type;
      if_ b None;
      local_get b t;
      i64_const b 1L;
      i64_or b;
      local_set b t;
      br b 2;
      end_ b;
      local_get b j;
      i32_const b 1;
      i32_add b;
      local_set b j;
      br b 0;
      end_ b;
      end_ b;
      local_get b t;
      byte b 0xba (* f64.convert_i64_u *);
      local_set b x;
      (* x × 2^s, at most 2¹⁰⁰⁰ at a time, which is exact until infinity. *)
      block b;
      loop b;
      local_get b s;
      i32_eqz b;
      br_if b 1;
      i32_const b 1000;
      local_get b s;
      local_get b s;
      i32_const b 1000;
      i32_gt_u b;
      select b;
      local_set b step;
      local_get b x;
      local_get b step;
      i32_const b 1023;
      i32_add b;
      i64_extend_i32_u b;
      i64_const b 52L;
      i64_shl b;
      byte b 0xbf (* f64.reinterpret_i64 *);
      byte b 0xa2 (* f64.mul *);
      local_set b x;
      local_get b s;
      local_get b step;
      i32_sub b;
      local_set b s;
      br b 0;
      end_ b;
      end_ b;
      local_get b x)

(* The decimal digits of limbs, nine at a time from the least significant. *)
let buffer_push_big m =
  helper m "buffer push big" [ Ref_null limbs_type ] [] (fun f b ->
      let start = local f I32 and copy = local f (Ref_null limbs_type) in
      let chunk = local f I32 and k = local f I32 in
      let digit () =
        local_get b chunk;
        i32_const b 10;
        byte b 0x70 (* i32.rem_u *);
        i32_const b 48;
        i32_add b;
        call b (buffer_push m);
        local_get b chunk;
        i32_const b 10;
        byte b 0x6e (* i32.div_u *);
        local_set b chunk
      in
      global_get b (buffer_length m);
      local_set b start;
      local_get b 0;
      call b (limbs_copy m);
      local_set b copy;
      block b;
      loop b;
      local_get b copy;
      i32_const b 1_000_000_000;
      call b (limbs_div_small m);
      local_set b chunk;
      local_get b copy;
      call b (limbs_size m);
      i32_eqz b;
      if_ b None;
      loop b;
      digit ();
      local_get b chunk;
      br_if b 0;
      end_ b;
      br b 2;
      end_ b;
      i32_const b 9;
      local_set b k;
      loop b;
      digit ();
      local_get b k;
      i32_const b 1;
      i32_sub b;
      local_tee b k;
      br_if b 0;
      end_ b;
      br b 0;
      end_ b;
      end_ b;
      local_get b start;
      call b (buffer_reverse m))

let buffer_push_nat m =
  helper m "buffer push nat" [ Any ] [] (fun f b ->
      let x = local f I64 in
      local_get b 0;
      call b (nat_value m);
      local_tee b x;
      i64_const b 0L;
      i64_ge_s b;
      if_ b None;
      local_get b x;
      call b (buffer_push_decimal m);
      else_ b;
      local_get b 0;
      cast b big_type;
      struct_get b big_type 0;
      call b (buffer_push_big m);
      end_ b)

(* The values of two naturals below 2⁶³, in locals, or neither: [fast]
   leaves its answer and returns when both fit. *)
let values m b ~x ~y fast =
  local_get b 0;
  call b (nat_value m);
  local_tee b x;
  local_get b 1;
  call b (nat_value m);
  local_tee b y;
  i64_or b;
  i64_const b 0L;
  i64_ge_s b;
  if_ b None;
  fast ();
  return_ b;
  end_ b

let limbs_of_both m b =
  local_get b 0;
  call b (nat_limbs m);
  local_get b 1;
  call b (nat_limbs m)

let nat_suc m =
  helper m "nat suc" [ Any ] [ Any ] (fun f b ->
      let v = local f I32 and x = local f I64 in
      local_get b 0;
      test b i31_heap;
      if_ b None;
      encoded b 0;
      i32_const b 1;
      i32_add b;
      local_tee b v;
      i32_const b 0x40000000;
      i32_lt_u b;
      if_ b None;
      local_get b v;
      ref_i31 b;
      return_ b;
      end_ b;
      local_get b v;
      i32_const b 2;
      i32_sub b;
      i64_extend_i32_u b;
      struct_new b nat_type;
      return_ b;
      end_ b;
      local_get b 0;
      call b (nat_value m);
      local_tee b x;
      i64_const b 0L;
      i64_ge_s b;
      if_ b None;
      local_get b x;
      i64_const b 1L;
      i64_add b;
      call b (nat_of_u64 m);
      return_ b;
      end_ b;
      local_get b 0;
      call b (nat_limbs m);
      i32_const b 1;
      array_new_fixed b limbs_type 1;
      call b (big_add m))

(* The predecessor of a nonzero natural. *)
let nat_pred m =
  helper m "nat pred" [ Any ] [ Any ] (fun f b ->
      let x = local f I64 in
      local_get b 0;
      test b i31_heap;
      if_ b None;
      encoded b 0;
      i32_const b 1;
      i32_sub b;
      ref_i31 b;
      return_ b;
      end_ b;
      local_get b 0;
      call b (nat_value m);
      local_tee b x;
      i64_const b 0L;
      i64_ge_s b;
      if_ b None;
      local_get b x;
      i64_const b 1L;
      i64_sub b;
      call b (nat_of_u64 m);
      return_ b;
      end_ b;
      local_get b 0;
      call b (nat_limbs m);
      i32_const b 1;
      array_new_fixed b limbs_type 1;
      call b (big_sub m))

let nat_add m =
  helper m "nat add" [ Any; Any ] [ Any ] (fun f b ->
      let v = local f I32 and x = local f I64 and y = local f I64 in
      both_small b 0 1;
      if_ b None;
      encoded b 0;
      encoded b 1;
      i32_add b;
      i32_const b 2;
      i32_sub b;
      local_tee b v;
      i32_const b 0x40000000;
      i32_lt_u b;
      if_ b None;
      local_get b v;
      ref_i31 b;
      return_ b;
      end_ b;
      local_get b v;
      i32_const b 2;
      i32_sub b;
      i64_extend_i32_u b;
      struct_new b nat_type;
      return_ b;
      end_ b;
      (* Two values below 2⁶³ sum below 2⁶⁴. *)
      values m b ~x ~y (fun () ->
          local_get b x;
          local_get b y;
          i64_add b;
          call b (nat_of_u64 m));
      limbs_of_both m b;
      call b (big_add m))

let nat_zero b =
  i32_const b 2;
  ref_i31 b

let nat_monus m =
  helper m "nat monus" [ Any; Any ] [ Any ] (fun f b ->
      let x = local f I64 and y = local f I64 in
      let ex = local f I32 and ey = local f I32 in
      both_small b 0 1;
      if_ b None;
      encoded b 0;
      local_tee b ex;
      encoded b 1;
      local_tee b ey;
      i32_sub b;
      i32_const b 2;
      i32_add b;
      i32_const b 2;
      local_get b ex;
      local_get b ey;
      i32_gt_u b;
      select b;
      ref_i31 b;
      return_ b;
      end_ b;
      values m b ~x ~y (fun () ->
          local_get b x;
          local_get b y;
          i64_sub b;
          i64_const b 0L;
          local_get b x;
          local_get b y;
          i64_gt_u b;
          select b;
          call b (nat_of_u64 m));
      limbs_of_both m b;
      call b (big_compare m);
      i32_const b 1;
      i32_lt_s b;
      if_ b None;
      nat_zero b;
      return_ b;
      end_ b;
      limbs_of_both m b;
      call b (big_sub m))

let nat_mul m =
  helper m "nat mul" [ Any; Any ] [ Any ] (fun f b ->
      let x = local f I64 and y = local f I64 and p = local f I64 in
      both_small b 0 1;
      if_ b None;
      (* Below 2⁶⁰. *)
      encoded b 0;
      i32_const b 2;
      i32_sub b;
      i64_extend_i32_u b;
      encoded b 1;
      i32_const b 2;
      i32_sub b;
      i64_extend_i32_u b;
      i64_mul b;
      call b (nat_of_u64 m);
      return_ b;
      end_ b;
      local_get b 0;
      call b (nat_value m);
      local_tee b x;
      local_get b 1;
      call b (nat_value m);
      local_tee b y;
      i64_or b;
      i64_const b 0L;
      i64_ge_s b;
      if_ b None;
      local_get b x;
      local_get b y;
      i64_mul b;
      local_set b p;
      (* No overflow when x is 0 or the product divides back to y. *)
      local_get b x;
      i64_eqz b;
      if_ b (Some I32);
      i32_const b 1;
      else_ b;
      local_get b p;
      local_get b x;
      i64_div_u b;
      local_get b y;
      i64_eq b;
      end_ b;
      if_ b None;
      local_get b p;
      call b (nat_of_u64 m);
      return_ b;
      end_ b;
      end_ b;
      limbs_of_both m b;
      call b (big_mul m))

let nat_equal m =
  helper m "nat equal" [ Any; Any ] [ I32 ] (fun f b ->
      let x = local f I64 and y = local f I64 in
      both_small b 0 1;
      if_ b None;
      encoded b 0;
      encoded b 1;
      i32_eq b;
      return_ b;
      end_ b;
      values m b ~x ~y (fun () ->
          local_get b x;
          local_get b y;
          i64_eq b);
      (* One of them is below 2⁶³ and the other is not. *)
      local_get b x;
      local_get b y;
      i64_and b;
      i64_const b 0L;
      i64_ge_s b;
      if_ b None;
      i32_const b 0;
      return_ b;
      end_ b;
      limbs_of_both m b;
      call b (big_compare m);
      i32_eqz b)

let nat_less m =
  helper m "nat less" [ Any; Any ] [ I32 ] (fun f b ->
      let x = local f I64 and y = local f I64 in
      both_small b 0 1;
      if_ b None;
      encoded b 0;
      encoded b 1;
      i32_lt_u b;
      return_ b;
      end_ b;
      values m b ~x ~y (fun () ->
          local_get b x;
          local_get b y;
          i64_lt_u b);
      limbs_of_both m b;
      call b (big_compare m);
      i32_const b (-1);
      i32_eq b)

(* [div-helper k m n j] is k + 1 + (n - j - 1) / (m + 1) when n > j, else k;
   [mod-helper k m n j] is (n - j - 1) mod (m + 1) when n > j, else k + n.
   Below 2⁶³ every intermediate value stays below 2⁶⁴. *)
let nat_div_mod m ~div =
  helper m
    (if div then "nat div helper" else "nat mod helper")
    [ Any; Any; Any; Any ] [ Any ]
    (fun f b ->
      let k = local f I64 and m' = local f I64 and n = local f I64 in
      let j = local f I64 and q = local f Any and r = local f Any in
      let value param into =
        local_get b param;
        call b (nat_value m);
        local_tee b into
      in
      value 0 k;
      value 1 m';
      i64_or b;
      value 2 n;
      i64_or b;
      value 3 j;
      i64_or b;
      i64_const b 0L;
      i64_ge_s b;
      if_ b None;
      local_get b n;
      local_get b j;
      i64_gt_u b;
      if_ b None;
      local_get b n;
      local_get b j;
      i64_sub b;
      i64_const b 1L;
      i64_sub b;
      local_get b m';
      i64_const b 1L;
      i64_add b;
      if div then (
        i64_div_u b;
        local_get b k;
        i64_add b;
        i64_const b 1L;
        i64_add b)
      else i64_rem_u b;
      call b (nat_of_u64 m);
      return_ b;
      end_ b;
      if div then local_get b 0
      else (
        local_get b k;
        local_get b n;
        i64_add b;
        call b (nat_of_u64 m));
      return_ b;
      end_ b;
      local_get b 3;
      local_get b 2;
      call b (nat_less m);
      if_ b None;
      local_get b 2;
      local_get b 3;
      call b (nat_monus m);
      call b (nat_pred m);
      call b (nat_limbs m);
      local_get b 1;
      call b (nat_suc m);
      call b (nat_limbs m);
      call b (big_divmod m);
      local_set b r;
      local_set b q;
      if div then (
        local_get b 0;
        call b (nat_suc m);
        local_get b q;
        call b (nat_add m))
      else local_get b r;
      return_ b;
      end_ b;
      local_get b 0;
      if not div then (
        local_get b 2;
        call b (nat_add m)))

(* A natural modulo [d], which is below 2³¹. *)
let nat_mod_small m d =
  helper m
    ("nat mod " ^ string_of_int d)
    [ Any ] [ I32 ]
    (fun f b ->
      let x = local f I64 in
      local_get b 0;
      call b (nat_value m);
      local_tee b x;
      i64_const b 0L;
      i64_ge_s b;
      if_ b (Some I32);
      local_get b x;
      i64_const b (Int64.of_int d);
      i64_rem_u b;
      i32_wrap_i64 b;
      else_ b;
      local_get b 0;
      cast b big_type;
      struct_get b big_type 0;
      call b (limbs_copy m);
      i32_const b d;
      call b (limbs_div_small m);
      end_ b)

let nat_to_float m =
  helper m "nat to float" [ Any ] [ F64 ] (fun f b ->
      let x = local f I64 in
      local_get b 0;
      call b (nat_value m);
      local_tee b x;
      i64_const b 0L;
      i64_ge_s b;
      if_ b (Some F64);
      local_get b x;
      byte b 0xba (* f64.convert_i64_u *);
      else_ b;
      local_get b 0;
      cast b big_type;
      struct_get b big_type 0;
      call b (big_to_float m);
      end_ b)

(* A natural modulo 2⁶⁴. *)
let nat_to_word m =
  helper m "nat to word" [ Any ] [ I64 ] (fun f b ->
      let x = local f I64 and l = local f (Ref_null limbs_type) in
      local_get b 0;
      call b (nat_value m);
      local_tee b x;
      i64_const b 0L;
      i64_ge_s b;
      if_ b (Some I64);
      local_get b x;
      else_ b;
      local_get b 0;
      cast b big_type;
      struct_get b big_type 0;
      local_tee b l;
      i32_const b 0;
      call b (limb m);
      local_get b l;
      i32_const b 1;
      call b (limb m);
      i64_const b 32L;
      i64_shl b;
      i64_or b;
      end_ b)

(* A natural that crosses to the host as an [i64]: one of 2⁶³ or more would
   read as negative, so it traps, which is resource exhaustion. *)
let nat_to_host m =
  helper m "nat to host" [ Any ] [ I64 ] (fun f b ->
      let x = local f I64 in
      local_get b 0;
      call b (nat_value m);
      local_tee b x;
      i64_const b 0L;
      i64_lt_s b;
      if_ b None;
      unreachable b;
      end_ b;
      local_get b x)

(* Little-endian base-2³² limbs of a decimal literal, without leading zero
   limbs. *)
let limbs_of_digits digits =
  String.fold_left
    (fun limbs c ->
      let carry = ref (Char.code c - Char.code '0') in
      let next =
        Array.map
          (fun l ->
            let t = (l * 10) + !carry in
            carry := t lsr 32;
            t land 0xffff_ffff)
          limbs
      in
      if !carry > 0 then Array.append next [| !carry |] else next)
    [||] digits

(* A natural literal in its smallest representation. *)
let nat_literal b digits =
  let limbs = limbs_of_digits digits in
  let value =
    Array.fold_right
      (fun l acc -> Int64.logor (Int64.shift_left acc 32) (Int64.of_int l))
      limbs 0L
  in
  if Array.length limbs <= 2 && value >= 0L then
    if value < Int64.of_int small_limit then (
      i32_const b (Int64.to_int value + 2);
      ref_i31 b)
    else (
      i64_const b value;
      struct_new b nat_type)
  else (
    Array.iter (i32_const b) limbs;
    array_new_fixed b limbs_type (Array.length limbs);
    struct_new b big_type)

(* {2 Tables}

   Unicode tables and the names of control characters are [(array i32)]
   globals that the start function fills from passive data segments. *)

let table m key values =
  match Hashtbl.find_opt m.named_globals key with
  | Some index -> index
  | None ->
      let index =
        named_global m key (Ref_null table_type) (fun b ->
            ref_null b table_type)
      in
      let bytes = Buffer.create (4 * Array.length values) in
      Array.iter (fun v -> Buffer.add_int32_le bytes (Int32.of_int v)) values;
      let segment = passive m (Buffer.contents bytes) in
      i32_const m.start 0;
      i32_const m.start (Array.length values);
      gc m.start 0x09 (* array.new_data *);
      unsigned m.start table_type;
      unsigned m.start segment;
      global_set m.start index;
      index

let ranges predicate =
  let out = ref [] and start = ref (-1) in
  for n = 0 to 0x10ffff do
    if predicate n then (if !start < 0 then start := n)
    else if !start >= 0 then (
      out := (n - 1) :: !start :: !out;
      start := -1)
  done;
  if !start >= 0 then out := 0x10ffff :: !start :: !out;
  Array.of_list (List.rev !out)

let pairs mapping =
  let out = ref [] in
  for n = 0 to 0x10ffff do
    let m = mapping n in
    if m <> n then out := m :: n :: !out
  done;
  Array.of_list (List.rev !out)

let unicode_tables =
  lazy
    [
      ("isLower", ranges Unicode.is_lower);
      ("isAlpha", ranges Unicode.is_alpha);
      ("isPrint", ranges Unicode.is_print);
      ("isSpace", ranges Unicode.is_space);
      ("toUpper", pairs Unicode.to_upper);
      ("toLower", pairs Unicode.to_lower);
    ]

let unicode_table m key =
  table m key (List.assoc key (Lazy.force unicode_tables))

(* Whether a code point lies in one of the sorted ranges of a table. *)
let in_ranges m key =
  helper m ("in ranges " ^ key) [ I32 ] [ I32 ] (fun f b ->
      let t = local f (Ref_null table_type) in
      let lo = local f I32 and hi = local f I32 and mid = local f I32 in
      global_get b (unicode_table m key);
      local_tee b t;
      array_len b;
      i32_const b 1;
      i32_shr_u b;
      i32_const b 1;
      i32_sub b;
      local_set b hi;
      let entry offset =
        local_get b t;
        local_get b mid;
        i32_const b 1;
        i32_shl b;
        if offset > 0 then (
          i32_const b offset;
          i32_add b);
        array_get b table_type
      in
      block b;
      loop b;
      local_get b lo;
      local_get b hi;
      i32_gt_s b;
      br_if b 1;
      local_get b lo;
      local_get b hi;
      i32_add b;
      i32_const b 1;
      i32_shr_s b;
      local_set b mid;
      local_get b 0;
      entry 0;
      i32_lt_u b;
      if_ b None;
      local_get b mid;
      i32_const b 1;
      i32_sub b;
      local_set b hi;
      br b 1;
      end_ b;
      local_get b 0;
      entry 1;
      i32_gt_u b;
      if_ b None;
      local_get b mid;
      i32_const b 1;
      i32_add b;
      local_set b lo;
      br b 1;
      end_ b;
      i32_const b 1;
      return_ b;
      end_ b;
      end_ b;
      i32_const b 0)

(* A simple case mapping: the code point's pair in a sorted table, or the
   code point itself. *)
let mapped m key =
  helper m ("mapped " ^ key) [ I32 ] [ I32 ] (fun f b ->
      let t = local f (Ref_null table_type) in
      let lo = local f I32 and hi = local f I32 and mid = local f I32 in
      let key_at = local f I32 in
      global_get b (unicode_table m key);
      local_tee b t;
      array_len b;
      i32_const b 1;
      i32_shr_u b;
      i32_const b 1;
      i32_sub b;
      local_set b hi;
      block b;
      loop b;
      local_get b lo;
      local_get b hi;
      i32_gt_s b;
      br_if b 1;
      local_get b lo;
      local_get b hi;
      i32_add b;
      i32_const b 1;
      i32_shr_s b;
      local_set b mid;
      local_get b t;
      local_get b mid;
      i32_const b 1;
      i32_shl b;
      array_get b table_type;
      local_set b key_at;
      local_get b 0;
      local_get b key_at;
      i32_lt_u b;
      if_ b None;
      local_get b mid;
      i32_const b 1;
      i32_sub b;
      local_set b hi;
      br b 1;
      end_ b;
      local_get b 0;
      local_get b key_at;
      i32_gt_u b;
      if_ b None;
      local_get b mid;
      i32_const b 1;
      i32_add b;
      local_set b lo;
      br b 1;
      end_ b;
      local_get b t;
      local_get b mid;
      i32_const b 1;
      i32_shl b;
      i32_const b 1;
      i32_add b;
      array_get b table_type;
      return_ b;
      end_ b;
      end_ b;
      local_get b 0)

let char_property m b name =
  (* The code point is on the stack; leave an i32 Boolean. *)
  let in_range low count =
    if low <> 0 then (
      i32_const b low;
      i32_sub b);
    i32_const b count;
    i32_lt_u b
  in
  match name with
  | "isDigit" -> in_range 48 10
  | "isAscii" -> in_range 0 128
  | "isLatin1" -> in_range 0 256
  | "isHexDigit" ->
      call b
        (helper m "is hex digit" [ I32 ] [ I32 ] (fun _ b ->
             local_get b 0;
             in_range 48 10;
             local_get b 0;
             i32_const b 32;
             i32_or b;
             in_range 97 6;
             i32_or b))
  | "isSpace" | "isLower" | "isAlpha" -> call b (in_ranges m name)
  | _ -> call b (in_ranges m "isPrint")

let control_names =
  [|
    "NUL";
    "SOH";
    "STX";
    "ETX";
    "EOT";
    "ENQ";
    "ACK";
    "a";
    "b";
    "t";
    "n";
    "v";
    "f";
    "r";
    "SO";
    "SI";
    "DLE";
    "DC1";
    "DC2";
    "DC3";
    "DC4";
    "NAK";
    "SYN";
    "ETB";
    "CAN";
    "EM";
    "SUB";
    "ESC";
    "FS";
    "GS";
    "RS";
    "US";
  |]

(* 33 offsets into the names that follow them. *)
let control_table =
  lazy
    (let offsets = Array.make 33 0 and text = Buffer.create 96 in
     Array.iteri
       (fun i name ->
         offsets.(i) <- 33 + Buffer.length text;
         Buffer.add_string text name)
       control_names;
     offsets.(32) <- 33 + Buffer.length text;
     Array.append offsets
       (Array.init (Buffer.length text) (fun i -> Char.code (Buffer.nth text i))))

(* Push Haskell's escape of a code point and answer 1, or push nothing and
   answer 0 when it shows as itself. *)
let escape m =
  helper m "escape" [ I32 ] [ I32 ] (fun f b ->
      let push = buffer_push m in
      let k = local f I32 and stop = local f I32 in
      let when_code n text =
        local_get b 0;
        i32_const b n;
        i32_eq b;
        if_ b None;
        push_ascii m b text;
        i32_const b 1;
        return_ b;
        end_ b
      in
      when_code 34 "\\\"";
      when_code 92 "\\\\";
      when_code 127 "\\DEL";
      local_get b 0;
      i32_const b 32;
      i32_lt_u b;
      if_ b None;
      i32_const b 92;
      call b push;
      let controls = table m "controls" (Lazy.force control_table) in
      global_get b controls;
      local_get b 0;
      array_get b table_type;
      local_set b k;
      global_get b controls;
      local_get b 0;
      i32_const b 1;
      i32_add b;
      array_get b table_type;
      local_set b stop;
      block b;
      loop b;
      local_get b k;
      local_get b stop;
      i32_ge_u b;
      br_if b 1;
      global_get b controls;
      local_get b k;
      array_get b table_type;
      call b push;
      local_get b k;
      i32_const b 1;
      i32_add b;
      local_set b k;
      br b 0;
      end_ b;
      end_ b;
      i32_const b 1;
      return_ b;
      end_ b;
      local_get b 0;
      i32_const b 127;
      i32_gt_u b;
      if_ b None;
      local_get b 0;
      char_property m b "isPrint";
      i32_eqz b;
      if_ b None;
      i32_const b 92;
      call b push;
      local_get b 0;
      i64_extend_i32_u b;
      call b (buffer_push_decimal m);
      i32_const b 1;
      return_ b;
      end_ b;
      end_ b;
      i32_const b 0)

let show_char m =
  helper m "show char" [ Any ] [ Any ] (fun f b ->
      let code = local f I32 in
      local_get b 0;
      unbox_char b;
      local_set b code;
      call b (buffer_reset m);
      push_ascii m b "'";
      local_get b code;
      call b (escape m);
      i32_eqz b;
      if_ b None;
      local_get b code;
      call b (buffer_push_code m);
      end_ b;
      push_ascii m b "'";
      call b (buffer_take m))

let show_string m =
  helper m "show string" [ Any ] [ Any ] (fun f b ->
      let n = local f I32 and i = local f I32 in
      let code = local f I32 and width = local f I32 and next = local f I32 in
      local_get b 0;
      call b (string_length m);
      local_set b n;
      call b (buffer_reset m);
      push_ascii m b "\"";
      block b;
      loop b;
      local_get b i;
      local_get b n;
      i32_ge_u b;
      br_if b 1;
      decode m b ~string:0 ~index:i ~length:n ~code ~width;
      local_get b i;
      local_get b width;
      i32_add b;
      local_set b i;
      local_get b code;
      call b (escape m);
      if_ b None;
      (* "\SO" before "H" and a numeric escape before a digit need "\&". *)
      local_get b i;
      local_get b n;
      i32_lt_u b;
      if_ b None;
      local_get b 0;
      local_get b i;
      call b (string_unit m);
      local_set b next;
      local_get b code;
      i32_const b 14;
      i32_eq b;
      local_get b next;
      i32_const b 72;
      i32_eq b;
      i32_and b;
      local_get b code;
      i32_const b 127;
      i32_gt_u b;
      local_get b next;
      i32_const b 48;
      i32_sub b;
      i32_const b 10;
      i32_lt_u b;
      i32_and b;
      i32_or b;
      if_ b None;
      push_ascii m b "\\&";
      end_ b;
      end_ b;
      else_ b;
      local_get b code;
      call b (buffer_push_code m);
      end_ b;
      br b 0;
      end_ b;
      end_ b;
      push_ascii m b "\"";
      call b (buffer_take m))

let show_nat m =
  helper m "show nat" [ Any ] [ Any ] (fun _ b ->
      call b (buffer_reset m);
      local_get b 0;
      call b (buffer_push_nat m);
      call b (buffer_take m))

(* [pos n] shows n and [negsuc n] shows -(n + 1). *)
let show_int m ~positive =
  helper m
    ("show int " ^ string_of_int positive)
    [ Any ] [ Any ]
    (fun f b ->
      let n = local f Any in
      call b (buffer_reset m);
      local_get b 0;
      data_field b 0;
      local_set b n;
      local_get b 0;
      data_tag b;
      i32_const b positive;
      i32_ne b;
      if_ b None;
      push_ascii m b "-";
      local_get b n;
      call b (nat_suc m);
      local_set b n;
      end_ b;
      local_get b n;
      call b (buffer_push_nat m);
      call b (buffer_take m))

let uncons m ~nothing ~just =
  helper m (Printf.sprintf "uncons %d %d" nothing just) [ Any ] [ Any ]
    (fun f b ->
      let n = local f I32 and code = local f I32 and width = local f I32 in
      let zero = local f I32 in
      local_get b 0;
      call b (string_length m);
      local_tee b n;
      i32_eqz b;
      if_ b None;
      construct_fields b ~datatype:primitive_datatype ~tag:nothing ~arity:0
        ignore;
      return_ b;
      end_ b;
      decode m b ~string:0 ~index:zero ~length:n ~code ~width;
      construct_fields b ~datatype:primitive_datatype ~tag:just ~arity:1
        (fun () ->
          construct_fields b ~datatype:pair_datatype ~tag:0 ~arity:2 (fun () ->
              local_get b code;
              box_char b;
              local_get b 0;
              local_get b width;
              local_get b n;
              call b (string_slice m))))

let to_list m ~nil ~cons =
  helper m (Printf.sprintf "to list %d %d" nil cons) [ Any ] [ Any ] (fun f b ->
      let i = local f I32 and code = local f I32 and high = local f I32 in
      let list = local f Any in
      local_get b 0;
      call b (string_length m);
      local_set b i;
      construct_fields b ~datatype:primitive_datatype ~tag:nil ~arity:0 ignore;
      local_set b list;
      block b;
      loop b;
      local_get b i;
      i32_eqz b;
      br_if b 1;
      local_get b i;
      i32_const b 1;
      i32_sub b;
      local_set b i;
      local_get b 0;
      local_get b i;
      call b (string_unit m);
      local_set b code;
      local_get b code;
      i32_const b 0xfc00;
      i32_and b;
      i32_const b 0xdc00;
      i32_eq b;
      local_get b i;
      i32_const b 0;
      i32_gt_u b;
      i32_and b;
      if_ b None;
      local_get b 0;
      local_get b i;
      i32_const b 1;
      i32_sub b;
      call b (string_unit m);
      local_tee b high;
      i32_const b 0xfc00;
      i32_and b;
      i32_const b 0xd800;
      i32_eq b;
      if_ b None;
      local_get b high;
      i32_const b 0xd800;
      i32_sub b;
      i32_const b 10;
      i32_shl b;
      local_get b code;
      i32_const b 0xdc00;
      i32_sub b;
      i32_add b;
      i32_const b 0x10000;
      i32_add b;
      local_set b code;
      local_get b i;
      i32_const b 1;
      i32_sub b;
      local_set b i;
      end_ b;
      end_ b;
      construct_fields b ~datatype:primitive_datatype ~tag:cons ~arity:2
        (fun () ->
          local_get b code;
          box_char b;
          local_get b list);
      local_set b list;
      br b 0;
      end_ b;
      end_ b;
      local_get b list)

let from_list m ~cons =
  helper m (Printf.sprintf "from list %d" cons) [ Any ] [ Any ] (fun f b ->
      let n = local f I32 and code = local f I32 and list = local f Any in
      let units = local f (Ref_null units_type) in
      let walk each =
        local_get b 0;
        local_set b list;
        block b;
        loop b;
        local_get b list;
        data_tag b;
        i32_const b cons;
        i32_ne b;
        br_if b 1;
        local_get b list;
        data_field b 0;
        unbox_char b;
        local_set b code;
        each ();
        local_get b list;
        data_field b 1;
        local_set b list;
        br b 0;
        end_ b;
        end_ b
      in
      walk (fun () ->
          local_get b n;
          i32_const b 1;
          local_get b code;
          i32_const b 0xffff;
          i32_gt_u b;
          i32_add b;
          i32_add b;
          local_set b n);
      local_get b n;
      array_new_default b units_type;
      local_set b units;
      i32_const b 0;
      local_set b n;
      let set value =
        local_get b units;
        local_get b n;
        value ();
        array_set b units_type;
        local_get b n;
        i32_const b 1;
        i32_add b;
        local_set b n
      in
      walk (fun () ->
          local_get b code;
          i32_const b 0xffff;
          i32_gt_u b;
          if_ b None;
          set (fun () ->
              local_get b code;
              i32_const b 0x10000;
              i32_sub b;
              i32_const b 10;
              i32_shr_u b;
              i32_const b 0xd800;
              i32_or b);
          set (fun () ->
              local_get b code;
              i32_const b 0x3ff;
              i32_and b;
              i32_const b 0xdc00;
              i32_or b);
          else_ b;
          set (fun () -> local_get b code);
          end_ b);
      local_get b units;
      local_get b n;
      call b (string_of_units m))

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
  | _ -> refuse ("the COMPILE WASM kind " ^ word)

let words text = String.split_on_char ' ' text |> List.filter (fun w -> w <> "")

(* The binding's form, and for a host function its signature and code. *)
let parse_binding code =
  match String.trim code with
  | "identity" -> `Identity
  | "pure" -> `Pure
  | "bind" -> `Bind
  | "erased" -> `Erased
  | "new-ref" -> `Ref_new
  | "get-ref" -> `Ref_get
  | "set-ref" -> `Ref_set
  | text -> (
      let refused () = refuse ("the COMPILE WASM binding " ^ text) in
      let split_at separator text =
        let n = String.length separator in
        let rec find i =
          if i + n > String.length text then refused ()
          else if String.sub text i n = separator then
            ( String.sub text 0 i,
              String.sub text (i + n) (String.length text - i - n) )
          else find (i + 1)
        in
        find 0
      in
      let signature, js = split_at " | " text in
      let before, after = split_at "->" signature in
      match (words before, words after) with
      | (("action" | "call") as form) :: params, [ result ] ->
          `Host
            ( form = "action",
              List.map (kind_of_word ~result:false) params,
              kind_of_word ~result:true result,
              String.trim js )
      | _ -> refused ())

let kind_type = function
  | K_nat -> Some I64
  | K_bool -> Some I32
  | K_float -> Some F64
  | K_unit | K_erased -> None
  | K_any | K_maybe | K_callback -> Some Any

let host_signature params result =
  ( List.filter_map kind_type params,
    match kind_type result with Some t -> [ t ] | None -> [] )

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
  array_new_fixed b fields_type count;
  struct_new b closure_type

let captured b index =
  local_get b 0;
  cast b fields_type;
  i32_const b index;
  array_get b fields_type

(* A function of a closure's captured values and its argument, with a table
   slot, emitted once per key. *)
let slot_function m key body =
  let index = helper m key [ Any; Any ] [ Any ] (fun f b -> body f b) in
  match Hashtbl.find_opt m.named_globals ("slot " ^ key) with
  | Some slot -> slot
  | None ->
      let slot = add_slot m index in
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
          call b (nat_to_host m)
      | K_bool ->
          arg i;
          i32_of_bool b
      | K_float ->
          arg i;
          unbox_float b
      | K_maybe ->
          (* [just] is constructor 0 of the builtin [Maybe]. *)
          let value = local f Any in
          arg i;
          local_tee b value;
          data_tag b;
          i32_eqz b;
          if_ b (Some Any);
          local_get b value;
          data_field b 0;
          else_ b;
          ref_null_any b;
          end_ b)
    params;
  call b import;
  match result with
  | K_any | K_callback | K_erased -> ()
  | K_unit -> ref_null_any b
  | K_nat -> call b (nat_of_u64 m)
  | K_bool -> bool_of_i32 b
  | K_float -> box_float b
  | K_maybe ->
      let value = local f Any in
      local_tee b value;
      byte b 0xd1 (* ref.is_null *);
      if_ b (Some Any);
      construct_fields b ~datatype:primitive_datatype ~tag:1 ~arity:0 ignore;
      else_ b;
      construct_fields b ~datatype:primitive_datatype ~tag:0 ~arity:1 (fun () ->
          local_get b value);
      end_ b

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
            array_new_fixed b fields_type 1)
      in
      closure_of b ~slot ~count:1 (fun () -> arg 1)
  | Ref_get ->
      let slot =
        slot_function m "run get-ref" (fun _ b ->
            captured b 0;
            cast b fields_type;
            i32_const b 0;
            array_get b fields_type)
      in
      closure_of b ~slot ~count:1 (fun () -> arg 1)
  | Ref_set ->
      let slot =
        slot_function m "run set-ref" (fun _ b ->
            captured b 0;
            cast b fields_type;
            i32_const b 0;
            captured b 1;
            array_set b fields_type;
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
let glue bindings =
  let b = Buffer.create 1024 in
  Buffer.add_string b
    "export function imports(exports) {\n\
    \  const $callback = (f) => (x) => { const e = exports(); \
     e.__run(e.__apply(f, x)); };\n\
    \  return { ffi: {\n";
  List.iter
    (fun (import_field, params, code) ->
      let retained = List.filter (fun k -> k <> K_erased) params in
      let names = List.mapi (fun i _ -> "a" ^ string_of_int i) retained in
      let passed =
        List.map2
          (fun name kind ->
            if kind = K_callback then "$callback(" ^ name ^ ")" else name)
          names retained
      in
      Printf.bprintf b "    %S: ((f) => (%s) => f(%s))(%s),\n" import_field
        (String.concat ", " names)
        (String.concat ", " passed)
        code)
    bindings;
  Buffer.add_string b "  } };\n}\n";
  Buffer.add_string b instantiate;
  Buffer.contents b

(* {1 Expressions} *)

type context = {
  m : module_;
  indices : (int, int) Hashtbl.t;  (** Definition id to function index. *)
  constants : (int, int) Hashtbl.t;  (** Constant id to its cache global. *)
  slots : (int, int) Hashtbl.t;  (** Closure target to its table slot. *)
  literals : (string, int) Hashtbl.t;  (** Text literal to its global. *)
  records : (int, string array) Hashtbl.t;
  foreign : (string, string * binding) Hashtbl.t;
      (** A binding's code to its key and form. *)
  definitions : (int, Erase.definition) Hashtbl.t;
  folds : (int * int * int, int option) Hashtbl.t;
      (** The loop function of a string fold, by definition and list tags. *)
  mutable apply : int;  (** The function that applies a closure. *)
}

let function_index ctx id =
  match Hashtbl.find_opt ctx.indices id with
  | Some n -> n
  | None -> refuse "a call outside the program"

let word_literal digits =
  match Int64.of_string_opt ("0u" ^ digits) with
  | Some n -> n
  | None -> refuse "a word literal beyond 2⁶⁴"

let text_literal ctx b text =
  match Hashtbl.find_opt ctx.literals text with
  | None -> refuse "a text literal outside the program"
  | Some global -> (
      global_get b global;
      match ctx.m.strings with
      | Js_strings -> any_of_extern b
      | Owned_strings -> ())

let literal ctx b (value : Erase.literal) =
  match value with
  | Erase.Natural digits -> nat_literal b digits
  | Erase.Boolean value -> bool_const b value
  | Erase.Character scalar ->
      i32_const b scalar;
      box_char b
  | Erase.Text text -> text_literal ctx b text
  | Erase.Float x ->
      f64_const b x;
      box_float b
  | Erase.Word digits ->
      i64_const b (word_literal digits);
      box_word b

(* Inline fast paths over small naturals, so the common case makes no call;
   [slow] is the runtime helper for every other case. The successor of the
   value on the stack: *)
let inline_suc f b ~slow =
  let x = local f Any and v = local f I32 in
  local_tee b x;
  test b i31_heap;
  if_ b (Some Any);
  encoded b x;
  i32_const b 1;
  i32_add b;
  local_tee b v;
  i32_const b 0x40000000;
  i32_lt_u b;
  if_ b (Some Any);
  local_get b v;
  ref_i31 b;
  else_ b;
  local_get b x;
  call b slow;
  end_ b;
  else_ b;
  local_get b x;
  call b slow;
  end_ b

(* A binary operation on the two values on the stack: [fast] when both are
   small, which may fall back to [slow] itself. *)
let inline_binary f b ~result ~slow fast =
  let x = local f Any and y = local f Any in
  local_set b y;
  local_set b x;
  both_small b x y;
  if_ b (Some result);
  fast x y;
  else_ b;
  local_get b x;
  local_get b y;
  call b slow;
  end_ b

let inline_add f b ~slow =
  inline_binary f b ~result:Any ~slow (fun x y ->
      let v = local f I32 in
      encoded b x;
      encoded b y;
      i32_add b;
      i32_const b 2;
      i32_sub b;
      local_tee b v;
      i32_const b 0x40000000;
      i32_lt_u b;
      if_ b (Some Any);
      local_get b v;
      ref_i31 b;
      else_ b;
      local_get b x;
      local_get b y;
      call b slow;
      end_ b)

let inline_compare f b ~slow compare =
  inline_binary f b ~result:I32 ~slow (fun x y ->
      encoded b x;
      encoded b y;
      compare b)

let rec expr ctx f (e : Erase.expr) =
  let b = f.code in
  match e with
  | Erase.Local index -> local_get b (ir_local f index)
  | Erase.Erased -> ref_null_any b
  | Erase.Literal value -> literal ctx b value
  | Erase.Constant id | Erase.Call (id, []) -> call b (function_index ctx id)
  | Erase.Call
      ( id,
        (Erase.Primitive (Erase.String_to_list { nil; cons }, [ text ]) :: rest
         as args) ) -> (
      match fold ctx ~nil ~cons id with
      | Some index ->
          List.iter (expr ctx f) (text :: rest);
          call b index
      | None ->
          List.iter (expr ctx f) args;
          call b (function_index ctx id))
  | Erase.Call (id, args) ->
      List.iter (expr ctx f) args;
      call b (function_index ctx id)
  | Erase.Construct (Erase.Natural_zero, _) -> nat_zero b
  | Erase.Construct (Erase.Natural_suc, [ x ]) ->
      expr ctx f x;
      inline_suc f b ~slow:(nat_suc ctx.m)
  | Erase.Construct (Erase.Boolean_constructor value, _) -> bool_const b value
  | Erase.Construct (Erase.Tagged { datatype; tag; _ }, args) ->
      construct_fields b ~datatype ~tag ~arity:(List.length args) (fun () ->
          List.iter (expr ctx f) args)
  | Erase.Construct (Erase.Record { datatype; names }, args) ->
      Hashtbl.replace ctx.records datatype names;
      construct_fields b ~datatype ~tag:0 ~arity:(List.length args) (fun () ->
          List.iter (expr ctx f) args)
  | Erase.Construct (Erase.Natural_suc, _) -> refuse "a successor arity"
  | Erase.Field (record, index, _) ->
      expr ctx f record;
      data_field b index
  | Erase.If (condition, yes, no, _) ->
      expr ctx f condition;
      i32_of_bool b;
      if_ b (Some Any);
      expr ctx f yes;
      else_ b;
      expr ctx f no;
      end_ b
  | Erase.Primitive (op, args) -> primitive ctx f op args
  | Erase.Closure (id, captured) ->
      (* A closure is its table slot and the values it captured. *)
      (match Hashtbl.find_opt ctx.slots id with
      | Some slot -> i32_const b slot
      | None -> refuse "a closure outside the program");
      List.iter (expr ctx f) captured;
      array_new_fixed b fields_type (List.length captured);
      struct_new b closure_type
  | Erase.Apply (fn, args) ->
      expr ctx f fn;
      List.iter
        (fun argument ->
          expr ctx f argument;
          call b ctx.apply)
        args
  | Erase.Lambda _ -> refuse "an unlifted lambda"
  | Erase.Foreign code -> (
      match Hashtbl.find_opt ctx.foreign code with
      | Some (key, binding) -> foreign_value ctx.m f b ~key binding
      | None -> refuse "a foreign binding outside the program")
  | Erase.Lazy_record _ -> refuse "a coinductive record"

and primitive ctx f op args =
  let b = f.code and m = ctx.m in
  let each unbox =
    List.iter
      (fun a ->
        expr ctx f a;
        unbox b)
      args
  in
  let naturals () = each ignore in
  let floats () = each unbox_float in
  let strings () = each ignore in
  let one () =
    match args with [ a ] -> expr ctx f a | _ -> refuse "a primitive arity"
  in
  match (op : Erase.primitive) with
  | Erase.Nat_add ->
      naturals ();
      inline_add f b ~slow:(nat_add m)
  | Erase.Nat_sub ->
      naturals ();
      call b (nat_monus m)
  | Erase.Nat_mul ->
      naturals ();
      call b (nat_mul m)
  | Erase.Nat_equal ->
      naturals ();
      inline_compare f b ~slow:(nat_equal m) i32_eq;
      bool_of_i32 b
  | Erase.Nat_less ->
      naturals ();
      inline_compare f b ~slow:(nat_less m) i32_lt_u;
      bool_of_i32 b
  | Erase.Nat_div_helper | Erase.Nat_mod_helper ->
      naturals ();
      call b (nat_div_mod m ~div:(op = Erase.Nat_div_helper))
  | Erase.Char_to_nat ->
      (* A code point is always a small natural. *)
      one ();
      unbox_char b;
      i32_const b 2;
      i32_add b;
      ref_i31 b
  | Erase.Nat_to_char ->
      (* Code points beyond U+10FFFF wrap and surrogates become U+FFFD. *)
      let code = local f I32 in
      one ();
      call b (nat_mod_small m 1114112);
      local_set b code;
      local_get b code;
      i32_const b 0xfffff800;
      i32_and b;
      i32_const b 0xd800;
      i32_eq b;
      if_ b (Some I32);
      i32_const b 0xfffd;
      else_ b;
      local_get b code;
      end_ b;
      box_char b
  | Erase.Char_equal ->
      each unbox_char;
      i32_eq b;
      bool_of_i32 b
  | Erase.Char_property name ->
      one ();
      unbox_char b;
      char_property m b name;
      bool_of_i32 b
  | Erase.Char_upper | Erase.Char_lower ->
      one ();
      unbox_char b;
      call b (mapped m (if op = Erase.Char_upper then "toUpper" else "toLower"));
      box_char b
  | Erase.Show_char ->
      one ();
      call b (show_char m)
  | Erase.Show_string ->
      one ();
      call b (show_string m)
  | Erase.Show_nat ->
      one ();
      call b (show_nat m)
  | Erase.Show_int { positive } ->
      one ();
      call b (show_int m ~positive)
  | Erase.String_to_list { nil; cons } ->
      one ();
      call b (to_list m ~nil ~cons)
  | Erase.String_from_list { cons; _ } ->
      one ();
      call b (from_list m ~cons)
  | Erase.String_uncons { nothing; just; pair } ->
      Hashtbl.replace ctx.records pair_datatype pair;
      one ();
      call b (uncons m ~nothing ~just)
  | Erase.String_append ->
      strings ();
      call b (string_append m)
  | Erase.String_equal ->
      strings ();
      call b (string_equal m);
      bool_of_i32 b
  | Erase.Float_equal | Erase.Float_less | Erase.Float_le ->
      floats ();
      byte b
        (match op with
        | Erase.Float_equal -> 0x61
        | Erase.Float_less -> 0x63
        | _ -> 0x65);
      bool_of_i32 b
  | Erase.Float_infinite ->
      one ();
      unbox_float b;
      byte b 0x99 (* f64.abs *);
      f64_const b Float.infinity;
      byte b 0x61;
      bool_of_i32 b
  | Erase.Float_nan ->
      let x = local f F64 in
      one ();
      unbox_float b;
      local_tee b x;
      local_get b x;
      byte b 0x62 (* f64.ne *);
      bool_of_i32 b
  | Erase.Float_negative_zero ->
      let x = local f F64 in
      one ();
      unbox_float b;
      local_tee b x;
      f64_const b 0.;
      byte b 0x61;
      local_get b x;
      byte b 0xbd (* i64.reinterpret_f64 *);
      i64_const b 0L;
      i64_lt_s b;
      i32_and b;
      bool_of_i32 b
  | Erase.Float_safe_integer ->
      (* Number.isSafeInteger: integral and at most 2⁵³ - 1 in magnitude. *)
      let x = local f F64 in
      one ();
      unbox_float b;
      local_tee b x;
      local_get b x;
      byte b 0x9d (* f64.trunc *);
      byte b 0x61;
      local_get b x;
      byte b 0x99;
      f64_const b 9007199254740991.;
      byte b 0x65 (* f64.le *);
      i32_and b;
      bool_of_i32 b
  | Erase.Float_add | Erase.Float_sub | Erase.Float_mul | Erase.Float_div ->
      floats ();
      byte b
        (match op with
        | Erase.Float_add -> 0xa0
        | Erase.Float_sub -> 0xa1
        | Erase.Float_mul -> 0xa2
        | _ -> 0xa3);
      box_float b
  | Erase.Float_negate | Erase.Float_sqrt ->
      one ();
      unbox_float b;
      byte b (if op = Erase.Float_negate then 0x9a else 0x9f);
      box_float b
  | Erase.Float_from_nat ->
      one ();
      call b (nat_to_float m);
      box_float b
  | Erase.Word_to_nat ->
      one ();
      unbox_word b;
      call b (nat_of_u64 m)
  | Erase.Word_from_nat ->
      one ();
      call b (nat_to_word m);
      box_word b
  | Erase.Force -> (
      match args with
      | [ x; fn ] ->
          let value = local f Any in
          expr ctx f x;
          local_set b value;
          expr ctx f fn;
          local_get b value;
          call b ctx.apply
      | _ -> refuse "a force arity")

(* Statements leave a function by [return], so every arm ends there and a
   fall-through is unreachable. [depth] counts the blocks between the
   statement and the loop of a self tail call. Expressions and statements
   are one group, because a call of a string fold emits its loop. *)
and stmt ctx f ~parameters ~depth (s : Erase.stmt) =
  let b = f.code in
  match s with
  | Erase.Return e ->
      expr ctx f e;
      return_ b
  | Erase.Let (index, e, rest) ->
      expr ctx f e;
      local_set b (ir_local f index);
      stmt ctx f ~parameters ~depth rest
  | Erase.Unreachable -> unreachable b
  | Erase.Again (Erase.Local first :: rest)
    when match f.fused with Some (tail, _, _) -> tail = first | None -> false
    -> (
      (* The rest of the list is the string after the current code point. *)
      match f.fused with
      | Some (_, index, width) ->
          let temporaries = List.map (fun _ -> local f Any) rest in
          List.iter2
            (fun a t ->
              expr ctx f a;
              local_set b t)
            rest temporaries;
          List.iter2
            (fun t p ->
              local_get b t;
              local_set b p)
            temporaries (List.tl parameters);
          local_get b index;
          local_get b width;
          i32_add b;
          local_set b index;
          br b depth
      | None -> unreachable b)
  | Erase.Again args ->
      let temporaries = List.map (fun _ -> local f Any) args in
      List.iter2
        (fun a t ->
          expr ctx f a;
          local_set b t)
        args temporaries;
      List.iter2
        (fun t p ->
          local_get b t;
          local_set b p)
        temporaries parameters;
      br b depth
  | Erase.Literal_switch { scrutinee; arms; default } ->
      let s = ir_local f scrutinee in
      List.iter
        (fun (value, body) ->
          (match (value : Erase.literal) with
          | Erase.Natural digits -> (
              match int_of_string_opt digits with
              | Some n when n < small_limit ->
                  (* Only a small natural equals a small literal. *)
                  local_get b s;
                  test b i31_heap;
                  if_ b (Some I32);
                  encoded b s;
                  i32_const b (n + 2);
                  i32_eq b;
                  else_ b;
                  i32_const b 0;
                  end_ b
              | _ ->
                  local_get b s;
                  nat_literal b digits;
                  call b (nat_equal ctx.m))
          | Erase.Boolean value ->
              local_get b s;
              i32_of_bool b;
              i32_const b (if value then 1 else 0);
              i32_eq b
          | Erase.Character scalar ->
              local_get b s;
              unbox_char b;
              i32_const b scalar;
              i32_eq b
          | Erase.Word digits ->
              local_get b s;
              unbox_word b;
              i64_const b (word_literal digits);
              i64_eq b
          | Erase.Text text ->
              local_get b s;
              text_literal ctx b text;
              call b (string_equal ctx.m)
          | Erase.Float _ -> refuse "a float literal pattern");
          if_ b None;
          stmt ctx f ~parameters ~depth:(depth + 1) body;
          end_ b)
        arms;
      stmt ctx f ~parameters ~depth default
  | Erase.Switch { scrutinee; kind; arms; default; _ } -> (
      let s = ir_local f scrutinee in
      let find tag =
        List.find_opt (fun (arm : Erase.arm) -> arm.tag = tag) arms
      in
      let fallback = Option.value default ~default:Erase.Unreachable in
      let body depth = function
        | Some (arm : Erase.arm) -> stmt ctx f ~parameters ~depth arm.body
        | None -> stmt ctx f ~parameters ~depth fallback
      in
      let bind_fields (arm : Erase.arm) =
        (* A record split binds every retained field in order; a constructor's
           fields are named f0, f1, …. *)
        List.iteri
          (fun position (index, field) ->
            local_get b s;
            data_field b
              (match kind with
              | Erase.Record_split -> position
              | _ ->
                  int_of_string (String.sub field 1 (String.length field - 1)));
            local_set b (ir_local f index))
          arm.binds
      in
      match kind with
      | Erase.Natural_switch ->
          (* Zero is only ever the small natural 0. *)
          local_get b s;
          test b i31_heap;
          if_ b (Some I32);
          encoded b s;
          i32_const b 2;
          i32_eq b;
          else_ b;
          i32_const b 0;
          end_ b;
          if_ b None;
          body (depth + 1) (find 0);
          else_ b;
          (match find 1 with
          | Some arm ->
              List.iter
                (fun (index, _) ->
                  local_get b s;
                  test b i31_heap;
                  if_ b (Some Any);
                  encoded b s;
                  i32_const b 1;
                  i32_sub b;
                  ref_i31 b;
                  else_ b;
                  local_get b s;
                  call b (nat_pred ctx.m);
                  end_ b;
                  local_set b (ir_local f index))
                arm.binds
          | None -> ());
          body (depth + 1) (find 1);
          end_ b;
          unreachable b
      | Erase.Boolean_switch ->
          local_get b s;
          i32_of_bool b;
          if_ b None;
          body (depth + 1) (find 1);
          else_ b;
          body (depth + 1) (find 0);
          end_ b;
          unreachable b
      | Erase.Record_split -> (
          match arms with
          | [ arm ] ->
              bind_fields arm;
              stmt ctx f ~parameters ~depth arm.body
          | _ -> stmt ctx f ~parameters ~depth fallback)
      | Erase.Tagged_switch when default = None && List.length arms = 1 ->
          (* The only possible constructor, as in a split on an erased
             proof such as [refl]: no test, and a field of an erased value
             is erased. *)
          let arm = List.hd arms in
          List.iter
            (fun (index, field) ->
              local_get b s;
              test b data_type;
              if_ b (Some Any);
              local_get b s;
              data_field b
                (int_of_string (String.sub field 1 (String.length field - 1)));
              else_ b;
              ref_null_any b;
              end_ b;
              local_set b (ir_local f index))
            arm.binds;
          stmt ctx f ~parameters ~depth arm.body
      | Erase.Tagged_switch ->
          List.iter
            (fun (arm : Erase.arm) ->
              local_get b s;
              data_tag b;
              i32_const b arm.tag;
              i32_eq b;
              if_ b None;
              bind_fields arm;
              stmt ctx f ~parameters ~depth:(depth + 1) arm.body;
              end_ b)
            arms;
          stmt ctx f ~parameters ~depth fallback)

(* Decision 1362's string-fold fusion: a fold over [primStringToList s]
   becomes a loop over the code points of [s], with no list built. The loop
   takes the string and the fold's other parameters. *)
and fold ctx ~nil ~cons id =
  match Hashtbl.find_opt ctx.folds (id, nil, cons) with
  | Some found -> found
  | None ->
      let found =
        match Hashtbl.find_opt ctx.definitions id with
        | None -> None
        | Some d -> (
            match Erase.string_fold ~nil ~cons d with
            | None -> None
            | Some shape ->
                let rest = List.tl d.parameters in
                let params = List.map (fun _ -> Any) d.parameters in
                let m = ctx.m in
                Some
                  (helper m (Printf.sprintf "fold %d %d %d" id nil cons)
                     params [ Any ] (fun f b ->
                       List.iteri
                         (fun n index -> Hashtbl.replace f.ir index (n + 1))
                         rest;
                       let index = local f I32 and width = local f I32 in
                       let code = local f I32 and length = local f I32 in
                       local_get b 0;
                       call b (string_length m);
                       local_set b length;
                       loop b;
                       local_get b index;
                       local_get b length;
                       i32_ge_u b;
                       if_ b None;
                       f.fused <- None;
                       stmt ctx f
                         ~parameters:(List.mapi (fun n _ -> n) params)
                         ~depth:1 shape.on_nil;
                       end_ b;
                       decode m b ~string:0 ~index ~length ~code ~width;
                       Option.iter
                         (fun head ->
                           local_get b code;
                           box_char b;
                           local_set b (ir_local f head))
                         shape.head;
                       f.fused <- Some (shape.tail, index, width);
                       stmt ctx f
                         ~parameters:(List.mapi (fun n _ -> n) params)
                         ~depth:0 shape.on_cons;
                       f.fused <- None;
                       end_ b;
                       unreachable b)))
      in
      Hashtbl.replace ctx.folds (id, nil, cons) found;
      found

let definition ctx (d : Erase.definition) =
  let params = List.map (fun _ -> Any) d.parameters in
  let f = new_fn params in
  let parameters =
    List.mapi
      (fun n index ->
        Hashtbl.replace f.ir index n;
        n)
      d.parameters
  in
  let b = f.code in
  if d.loops then (
    loop b;
    stmt ctx f ~parameters ~depth:0 d.body;
    end_ b)
  else stmt ctx f ~parameters ~depth:0 d.body;
  unreachable b;
  finish f

(* A constant is computed once: its cache holds a one-element array after
   the first call, since the value itself may be [null]. *)
let cached ~global ~init =
  let f = new_fn [] in
  let b = f.code in
  let result = local f Any in
  global_get b global;
  byte b 0xd1 (* ref.is_null *);
  i32_eqz b;
  if_ b None;
  global_get b global;
  i32_const b 0;
  array_get b fields_type;
  return_ b;
  end_ b;
  call b init;
  local_tee b result;
  array_new_fixed b fields_type 1;
  global_set b global;
  local_get b result;
  finish f

(* {1 Readers for the host} *)

let readers m ~strings =
  let reader name params results body =
    let index = reserve m params results in
    let f = new_fn params in
    body f.code;
    define m index (finish f);
    export m name 0x00 index
  in
  (* 0 natural below 2⁶³, 1 Boolean, 2 constructor, 3 erased, 4 character,
     5 string, 6 float, 7 word, 8 closure, 9 natural of 2⁶³ or more. *)
  reader "__kind" [ Any ] [ I32 ] (fun b ->
      local_get b 0;
      byte b 0xd1;
      if_ b (Some I32);
      i32_const b 3;
      else_ b;
      let tests =
        [
          (nat_type, fun () -> i32_const b 0);
          ( i31_heap,
            fun () ->
              local_get b 0;
              cast b i31_heap;
              i31_get_u b;
              i32_const b char_mark;
              i32_and b;
              if_ b (Some I32);
              i32_const b 4;
              else_ b;
              (* A small natural is n + 2. *)
              i32_const b 0;
              i32_const b 1;
              local_get b 0;
              cast b i31_heap;
              i31_get_u b;
              i32_const b 2;
              i32_ge_u b;
              select b;
              end_ b );
          (big_type, fun () -> i32_const b 9);
          (data_type, fun () -> i32_const b 2);
          (float_type, fun () -> i32_const b 6);
          (word_type, fun () -> i32_const b 7);
          (closure_type, fun () -> i32_const b 8);
        ]
      in
      List.iter
        (fun (heap, answer) ->
          local_get b 0;
          test b heap;
          if_ b (Some I32);
          answer ();
          else_ b)
        tests;
      i32_const b 5;
      List.iter (fun _ -> end_ b) tests;
      end_ b);
  reader "__nat" [ Any ] [ I64 ] (fun b ->
      local_get b 0;
      call b (nat_to_host m));
  (* A natural of kind 9 as its limbs, least significant first. *)
  reader "__nat_limbs" [ Any ] [ I32 ] (fun b ->
      local_get b 0;
      cast b big_type;
      struct_get b big_type 0;
      array_len b);
  reader "__nat_limb" [ Any; I32 ] [ I32 ] (fun b ->
      local_get b 0;
      cast b big_type;
      struct_get b big_type 0;
      local_get b 1;
      array_get b limbs_type);
  reader "__bool" [ Any ] [ I32 ] (fun b ->
      local_get b 0;
      i32_of_bool b);
  reader "__char" [ Any ] [ I32 ] (fun b ->
      local_get b 0;
      unbox_char b);
  reader "__float" [ Any ] [ F64 ] (fun b ->
      local_get b 0;
      unbox_float b);
  reader "__word" [ Any ] [ I64 ] (fun b ->
      local_get b 0;
      unbox_word b);
  reader "__datatype" [ Any ] [ I32 ] (fun b ->
      local_get b 0;
      cast b data_type;
      struct_get b data_type 0);
  reader "__tag" [ Any ] [ I32 ] (fun b ->
      local_get b 0;
      data_tag b);
  reader "__size" [ Any ] [ I32 ] (fun b ->
      local_get b 0;
      cast b data_type;
      struct_get b data_type 2;
      array_len b);
  reader "__field" [ Any; I32 ] [ Any ] (fun b ->
      local_get b 0;
      cast b data_type;
      struct_get b data_type 2;
      local_get b 1;
      array_get b fields_type);
  if strings then (
    export m "__string_length" 0x00 (string_length m);
    export m "__string_unit" 0x00 (string_unit m);
    export m "__nat_digits" 0x00 (show_nat m))

(* {1 Modules} *)

type scan = {
  mutable closures : int list;  (** Closure targets, newest first. *)
  slots : (int, int) Hashtbl.t;
  texts : (string, unit) Hashtbl.t;
  mutable text_order : string list;
  mutable uses_strings : bool;
  mutable foreign_order : string list;  (** Binding codes, newest first. *)
}

let string_primitive (op : Erase.primitive) =
  match op with
  | Erase.Show_char | Erase.Show_string | Erase.Show_nat | Erase.Show_int _
  | Erase.String_to_list _ | Erase.String_from_list _ | Erase.String_uncons _
  | Erase.String_append | Erase.String_equal ->
      true
  | _ -> false

let scan definitions =
  let s =
    {
      closures = [];
      slots = Hashtbl.create 16;
      texts = Hashtbl.create 16;
      text_order = [];
      uses_strings = false;
      foreign_order = [];
    }
  in
  let text value =
    s.uses_strings <- true;
    if not (Hashtbl.mem s.texts value) then (
      Hashtbl.replace s.texts value ();
      s.text_order <- value :: s.text_order)
  in
  let rec scan_expr (e : Erase.expr) =
    match e with
    | Erase.Closure (id, args) ->
        if not (Hashtbl.mem s.slots id) then (
          Hashtbl.replace s.slots id (Hashtbl.length s.slots);
          s.closures <- id :: s.closures);
        List.iter scan_expr args
    | Erase.Primitive (op, args) ->
        if string_primitive op then s.uses_strings <- true;
        List.iter scan_expr args
    | Erase.Construct (_, args) | Erase.Call (_, args) ->
        List.iter scan_expr args
    | Erase.Apply (fn, args) -> List.iter scan_expr (fn :: args)
    | Erase.Lambda (_, body) -> scan_expr body
    | Erase.Field (record, _, _) -> scan_expr record
    | Erase.If (c, t, f, _) -> List.iter scan_expr [ c; t; f ]
    | Erase.Lazy_record (_, values) -> Array.iter scan_expr values
    | Erase.Literal (Erase.Text value) -> text value
    | Erase.Foreign code ->
        if not (List.mem code s.foreign_order) then
          s.foreign_order <- code :: s.foreign_order
    | Erase.Local _ | Erase.Erased | Erase.Literal _ | Erase.Constant _ -> ()
  and scan_stmt (st : Erase.stmt) =
    match st with
    | Erase.Return e -> scan_expr e
    | Erase.Let (_, e, rest) ->
        scan_expr e;
        scan_stmt rest
    | Erase.Switch { arms; default; _ } ->
        List.iter (fun (arm : Erase.arm) -> scan_stmt arm.body) arms;
        Option.iter scan_stmt default
    | Erase.Literal_switch { arms; default; _ } ->
        List.iter
          (fun (value, body) ->
            (match (value : Erase.literal) with
            | Erase.Text value -> text value
            | _ -> ());
            scan_stmt body)
          arms;
        scan_stmt default
    | Erase.Again args -> List.iter scan_expr args
    | Erase.Unreachable -> ()
  in
  List.iter (fun (d : Erase.definition) -> scan_stmt d.body) definitions;
  s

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

let encode m ~names:with_names ~mark_cli_artifact ~table_size ~elements ~start =
  let output = Buffer.create 4096 in
  Buffer.add_string output
    (if mark_cli_artifact then cli_artifact_header else module_header);
  let types = Buffer.create 256 in
  let signatures = List.rev m.signature_list in
  unsigned types (2 + List.length signatures);
  fixed_type_section types;
  List.iter
    (fun (params, results) ->
      byte types 0x60;
      vector types params valtype;
      vector types results valtype)
    signatures;
  section output 1 types;
  let imports = List.rev m.imports in
  if imports <> [] then (
    let b = Buffer.create 256 in
    vector b imports (fun b (module_name, field, desc) ->
        name b module_name;
        name b field;
        match desc with
        | Import_function t ->
            byte b 0x00;
            unsigned b t
        | Import_global t ->
            byte b 0x03;
            valtype b t;
            byte b 0x00);
    section output 2 b);
  let functions = Buffer.create 256 in
  unsigned functions m.function_count;
  for i = 0 to m.function_count - 1 do
    unsigned functions (fst (Hashtbl.find m.bodies (m.imported_functions + i)))
  done;
  section output 3 functions;
  let table = Buffer.create 16 in
  unsigned table 1;
  byte table 0x70 (* funcref *);
  byte table 0x00;
  unsigned table table_size;
  section output 4 table;
  if m.globals <> [] then (
    let b = Buffer.create 64 in
    vector b (List.rev m.globals) (fun b (_, text) -> Buffer.add_string b text);
    section output 6 b);
  let exports = Buffer.create 256 in
  vector exports (List.rev m.exports) (fun b (exported, kind, index) ->
      name b exported;
      byte b kind;
      unsigned b index);
  section output 7 exports;
  (match start with
  | Some index ->
      let b = Buffer.create 4 in
      unsigned b index;
      section output 8 b
  | None -> ());
  let element = Buffer.create 64 in
  unsigned element 1;
  byte element 0x00 (* active, table 0, function indices *);
  i32_const element 0;
  end_ element;
  vector element elements unsigned;
  section output 9 element;
  if m.data_count > 0 then (
    let b = Buffer.create 4 in
    unsigned b m.data_count;
    section output 12 b);
  let code = Buffer.create 4096 in
  unsigned code m.function_count;
  for i = 0 to m.function_count - 1 do
    let body = snd (Hashtbl.find m.bodies (m.imported_functions + i)) in
    unsigned code (String.length body);
    Buffer.add_string code body
  done;
  section output 10 code;
  if m.data_count > 0 then (
    let b = Buffer.create 4096 in
    vector b (List.rev m.data) (fun b bytes ->
        byte b 0x01 (* passive *);
        name b bytes);
    section output 11 b);
  (* The name section: function names by index, for stack traces. *)
  let names =
    Hashtbl.fold (fun index text acc -> (index, text) :: acc) m.names []
    |> List.sort compare
  in
  if with_names && names <> [] then (
    let entries = Buffer.create 1024 in
    vector entries names (fun b (index, text) ->
        unsigned b index;
        name b text);
    let body = Buffer.create (Buffer.length entries + 16) in
    name body "name";
    byte body 0x01;
    unsigned body (Buffer.length entries);
    Buffer.add_buffer body entries;
    section output 0 body);
  Buffer.contents output

let emit ?(strings = Js_strings) ?(names = false) ?(mark_cli_artifact = false)
    ~exports program =
  try
    let definitions = Erase.definitions program in
    let found = scan definitions in
    let m =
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
        names = Hashtbl.create 64;
        element_count = 0;
        apply = 0;
      }
    in
    let ctx =
      {
        m;
        indices = Hashtbl.create 64;
        constants = Hashtbl.create 16;
        slots = found.slots;
        literals = Hashtbl.create 16;
        records = Hashtbl.create 8;
        foreign = Hashtbl.create 8;
        definitions = Hashtbl.create 64;
        folds = Hashtbl.create 8;
        apply = 0;
      }
    in
    List.iter
      (fun (d : Erase.definition) -> Hashtbl.replace ctx.definitions d.id d)
      definitions;
    let texts = List.rev found.text_order in
    (* Imports come first in their index spaces. *)
    (match strings with
    | Js_strings when found.uses_strings ->
        import_builtins m;
        List.iter
          (fun text ->
            Hashtbl.replace ctx.literals text
              (import_global m ~module_name:"'" ~field:text Ref_extern))
          texts
    | _ -> ());
    (* Host functions of the foreign bindings, imported from [ffi]. *)
    let host =
      List.mapi
        (fun position code ->
          let key = string_of_int position in
          let binding, entry =
            match parse_binding code with
            | `Identity -> (Identity, None)
            | `Pure -> (Pure, None)
            | `Bind -> (Bind, None)
            | `Erased -> (Erased_binding, None)
            | `Ref_new -> (Ref_new, None)
            | `Ref_get -> (Ref_get, None)
            | `Ref_set -> (Ref_set, None)
            | `Host (action, params, result, js) ->
                let parameter_types, result_types =
                  host_signature params result
                in
                let import =
                  import_function m ~module_name:"ffi" ~field:key
                    parameter_types result_types
                in
                ( Host { action; params; result; code = js; import },
                  Some (key, params, js) )
          in
          Hashtbl.replace ctx.foreign code (key, binding);
          entry)
        (List.rev found.foreign_order)
      |> List.filter_map Fun.id
    in
    (match strings with
    | Owned_strings ->
        List.iter
          (fun text ->
            let units = utf16 text in
            let global =
              global m (Ref_null units_type) (fun b -> ref_null b units_type)
            in
            let segment = passive m units in
            i32_const m.start 0;
            i32_const m.start (String.length units / 2);
            gc m.start 0x09 (* array.new_data *);
            unsigned m.start units_type;
            unsigned m.start segment;
            global_set m.start global;
            Hashtbl.replace ctx.literals text global)
          texts
    | Js_strings -> ());
    (* Functions: [apply], one trampoline per closure target, the
       definitions, the constants' caches, then the runtime as it is asked
       for. *)
    let closures = List.rev found.closures in
    ctx.apply <- reserve m [ Any; Any ] [ Any ];
    m.apply <- ctx.apply;
    (* Closure targets take the first slots, in the order [scan] numbered
       them; the runtime's slot functions follow. *)
    let trampolines =
      List.map
        (fun id ->
          let index = reserve m [ Any; Any ] [ Any ] in
          ignore (add_slot m index);
          (id, index))
        closures
    in
    let constants =
      List.filter (fun (d : Erase.definition) -> d.parameters = []) definitions
    in
    let indices =
      List.map
        (fun (d : Erase.definition) ->
          let index =
            reserve m (List.map (fun _ -> Any) d.parameters) [ Any ]
          in
          Hashtbl.replace ctx.indices d.id index;
          Hashtbl.replace m.names index d.agda_name;
          (d, index))
        definitions
    in
    let initializers =
      List.map
        (fun (d : Erase.definition) ->
          let global =
            global m (Ref_null fields_type) (fun b -> ref_null b fields_type)
          in
          Hashtbl.replace ctx.constants d.id global;
          (d, global, reserve m [] [ Any ]))
        constants
    in
    (* A constant's function reads the cache; its initializer computes the
       value. *)
    List.iter
      (fun ((d : Erase.definition), index) ->
        match
          List.find_opt
            (fun ((c : Erase.definition), _, _) -> c.id = d.id)
            initializers
        with
        | Some (_, global, init) ->
            define m index (cached ~global ~init);
            define m init (definition ctx d)
        | None -> define m index (definition ctx d))
      indices;
    (* [apply closure argument] calls the closure's trampoline with its
       captured values and the argument. *)
    (let f = new_fn [ Any; Any ] in
     let b = f.code in
     (* An erased value, such as a proof applied to an argument, applies
        to itself, as the JavaScript sentinel does. *)
     local_get b 0;
     byte b 0xd1 (* ref.is_null *);
     if_ b None;
     ref_null_any b;
     return_ b;
     end_ b;
     local_get b 0;
     cast b closure_type;
     struct_get b closure_type 1;
     local_get b 1;
     local_get b 0;
     cast b closure_type;
     struct_get b closure_type 0;
     byte b 0x11 (* call_indirect *);
     unsigned b (signature m [ Any; Any ] [ Any ]);
     unsigned b 0;
     define m ctx.apply (finish f));
    (* A trampoline unpacks the captured values and calls the target. *)
    List.iter
      (fun (id, index) ->
        let d =
          List.find (fun (d : Erase.definition) -> d.id = id) definitions
        in
        let captured = List.length d.parameters - 1 in
        if captured < 0 then refuse "a closure of a constant";
        let f = new_fn [ Any; Any ] in
        let b = f.code in
        for i = 0 to captured - 1 do
          local_get b 0;
          cast b fields_type;
          i32_const b i;
          array_get b fields_type
        done;
        local_get b 1;
        call b (Hashtbl.find ctx.indices id);
        define m index (finish f))
      trampolines;
    readers m ~strings:found.uses_strings;
    export m "__apply" 0x00 ctx.apply;
    export m "__run" 0x00
      (helper m "run" [ Any ] [ Any ] (fun _ b ->
           local_get b 0;
           ref_null_any b;
           call b ctx.apply));
    if found.uses_strings && strings = Js_strings then
      export m "__unit_at" 0x00
        (helper m "unit at" [ Any; I32 ] [ I32 ] (fun _ b ->
             local_get b 0;
             cast b units_type;
             local_get b 1;
             array_get_u b units_type));
    List.iter
      (fun (exported, id) -> export m exported 0x00 (function_index ctx id))
      exports;
    let start =
      if Buffer.length m.start = 0 then None
      else
        let index = reserve m [] [] in
        let f = new_fn [] in
        Buffer.add_buffer f.code m.start;
        define m index (finish f);
        Some index
    in
    let bytes =
      encode m ~names ~mark_cli_artifact ~table_size:m.element_count
        ~elements:(List.rev m.elements) ~start
    in
    Ok
      {
        bytes;
        records =
          Hashtbl.fold (fun id names acc -> (id, names) :: acc) ctx.records []
          |> List.sort compare;
        strings;
        uses_strings = found.uses_strings;
        glue = glue host;
      }
  with Refuse message -> Error message
