let unsigned, signed32, byte = Encoding.(unsigned, signed32, byte)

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

(* A field or an element: its type, and whether code may assign it. *)
let field b ~mutable_ t =
  valtype b t;
  byte b (Bool.to_int mutable_)

let array_type b ~mutable_ element =
  byte b 0x5e;
  field b ~mutable_ element

let struct_type b fields =
  byte b 0x5f;
  Encoding.vector b fields (field ~mutable_:false)

let fixed_type_section b =
  (* units: (array (mut i16)), whose packed element is no value type *)
  byte b 0x5e;
  byte b 0x77;
  byte b 0x01;
  (* A recursion group of the others, in the order of their indices. *)
  byte b 0x4e;
  unsigned b (fixed_types - 1);
  (* fields *)
  array_type b ~mutable_:true Any;
  (* data: datatype, tag, fields *)
  struct_type b [ I32; I32; Ref fields_type ];
  (* nat *)
  struct_type b [ I64 ];
  (* closure: table slot, captured values *)
  struct_type b [ I32; Ref fields_type ];
  (* float *)
  struct_type b [ F64 ];
  (* word *)
  struct_type b [ I64 ];
  (* table *)
  array_type b ~mutable_:false I32;
  (* limbs, base 2³² from the least significant *)
  array_type b ~mutable_:true I32;
  (* a natural of 2⁶³ or more: its limbs *)
  struct_type b [ Ref_null limbs_type ]
