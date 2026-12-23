let unsigned, signed32, byte = Encoding.(unsigned, signed32, byte)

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
  Encoding.signed64 b n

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
let block_type b = function None -> byte b 0x40 | Some t -> Types.valtype b t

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
