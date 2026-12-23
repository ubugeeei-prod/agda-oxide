let i32_const = Builder.i32_const
let local_get = Builder.local_get
let i32_add, i32_sub, i32_and = Builder.(i32_add, i32_sub, i32_and)

(* {1 Surrogate pairs}

   UTF-16 stores a code point above U+FFFF as two code units: a high
   surrogate, 0xd800 and the top ten bits of the code point less 0x10000,
   then a low surrogate, 0xdc00 and the bottom ten bits. *)

(* Whether the code point in local [code] takes two units. *)
let needs_pair b code =
  local_get b code;
  i32_const b 0xffff;
  Builder.i32_gt_u b

let high_of b code =
  local_get b code;
  i32_const b 0x10000;
  i32_sub b;
  i32_const b 10;
  Builder.i32_shr_u b;
  i32_const b 0xd800;
  Builder.i32_or b

let low_of b code =
  local_get b code;
  i32_const b 0x3ff;
  i32_and b;
  i32_const b 0xdc00;
  Builder.i32_or b

(* The top six bits of a unit tell the two kinds of surrogate apart. *)
let has_prefix b prefix =
  i32_const b 0xfc00;
  i32_and b;
  i32_const b prefix;
  Builder.i32_eq b

(* Whether the unit on the stack is a high or a low surrogate. *)
let is_high b = has_prefix b 0xd800
let is_low b = has_prefix b 0xdc00

(* The code point of the pair in locals [high] and [low]. *)
let combine b ~high ~low =
  local_get b high;
  i32_const b 0xd800;
  i32_sub b;
  i32_const b 10;
  Builder.i32_shl b;
  local_get b low;
  i32_const b 0xdc00;
  i32_sub b;
  i32_add b;
  i32_const b 0x10000;
  i32_add b
