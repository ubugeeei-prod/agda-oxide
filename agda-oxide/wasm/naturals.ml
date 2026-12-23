module LimbArithmetic = Limb_arithmetic

let if_else, when_ = Control.(if_else, when_)
let nat_type, limbs_type, big_type = Builder.(nat_type, limbs_type, big_type)
let i32_const, i64_const = Builder.(i32_const, i64_const)
let local_get, local_set = Builder.(local_get, local_set)
let local_tee = Builder.local_tee
let call = Builder.call
let struct_new = Builder.struct_new
let array_new_fixed, ref_i31 = Builder.(array_new_fixed, ref_i31)
let return_ = Builder.return_
let i32_lt_u = Builder.i32_lt_u
let i32_add, i32_sub = Builder.(i32_add, i32_sub)
let i64_ge_s = Builder.i64_ge_s
let i64_add, i64_sub, i64_or = Builder.(i64_add, i64_sub, i64_or)
let i64_extend_i32_u = Builder.i64_extend_i32_u
let local = Builder.local
let helper = Builder.helper
let encoded, both_small = Limbs.(encoded, both_small)
let nat_of_u64, nat_value = Limbs.(nat_of_u64, nat_value)
let nat_limbs = Limbs.nat_limbs
let big_compare = LimbArithmetic.big_compare

(* {1 Fast paths}

   An operation tries small naturals first, then machine words, then limbs.
   Each [when_] function runs its body when the operands fit, and returns what
   the body leaves on the stack. *)

let when_both_small b fast =
  both_small b 0 1;
  when_ b (fun () ->
      fast ();
      return_ b)

(* The value of parameter [param], or a negative number when it takes limbs,
   on the stack and in local [into]. *)
let load_value m b param ~into =
  local_get b param;
  call b (nat_value m);
  local_tee b into

let is_word b =
  i64_const b 0L;
  i64_ge_s b

let when_word m b ~x fast =
  load_value m b 0 ~into:x;
  is_word b;
  when_ b (fun () ->
      fast ();
      return_ b)

(* Whether both parameters are below 2⁶³, with their values in [x] and [y]. *)
let both_words m b ~x ~y =
  load_value m b 0 ~into:x;
  load_value m b 1 ~into:y;
  i64_or b;
  is_word b

let when_both_words m b ~x ~y fast =
  both_words m b ~x ~y;
  when_ b (fun () ->
      fast ();
      return_ b)

let limbs_of_both m b =
  local_get b 0;
  call b (nat_limbs m);
  local_get b 1;
  call b (nat_limbs m)

(* The natural whose payload, below 2³², is on the stack. *)
let of_payload b ~payload =
  local_tee b payload;
  Limbs.is_payload b;
  when_ b (fun () ->
      local_get b payload;
      ref_i31 b;
      return_ b);
  local_get b payload;
  i32_const b 2;
  i32_sub b;
  i64_extend_i32_u b;
  struct_new b nat_type

(* {1 Successor and predecessor} *)

let limbs_and_one m b =
  local_get b 0;
  call b (nat_limbs m);
  i32_const b 1;
  array_new_fixed b limbs_type 1

let nat_suc m =
  helper m "nat suc" [ Builder.Any ] [ Builder.Any ] (fun f b ->
      let payload = local f Builder.I32 and x = local f Builder.I64 in
      local_get b 0;
      Builder.test b Builder.i31_heap;
      when_ b (fun () ->
          encoded b 0;
          i32_const b 1;
          i32_add b;
          of_payload b ~payload;
          return_ b);
      when_word m b ~x (fun () ->
          local_get b x;
          i64_const b 1L;
          i64_add b;
          call b (nat_of_u64 m));
      limbs_and_one m b;
      call b (LimbArithmetic.big_add m))

(* The predecessor of a nonzero natural. *)
let nat_pred m =
  helper m "nat pred" [ Builder.Any ] [ Builder.Any ] (fun f b ->
      let x = local f Builder.I64 in
      local_get b 0;
      Builder.test b Builder.i31_heap;
      when_ b (fun () ->
          encoded b 0;
          i32_const b 1;
          i32_sub b;
          ref_i31 b;
          return_ b);
      when_word m b ~x (fun () ->
          local_get b x;
          i64_const b 1L;
          i64_sub b;
          call b (nat_of_u64 m));
      limbs_and_one m b;
      call b (LimbArithmetic.big_sub m))

(* {1 Arithmetic} *)

let nat_add m =
  helper m "nat add" [ Builder.Any; Builder.Any ] [ Builder.Any ] (fun f b ->
      let payload = local f Builder.I32
      and x = local f Builder.I64
      and y = local f Builder.I64 in
      when_both_small b (fun () ->
          encoded b 0;
          encoded b 1;
          i32_add b;
          i32_const b 2;
          i32_sub b;
          of_payload b ~payload);
      (* Two values below 2⁶³ sum below 2⁶⁴. *)
      when_both_words m b ~x ~y (fun () ->
          local_get b x;
          local_get b y;
          i64_add b;
          call b (nat_of_u64 m));
      limbs_of_both m b;
      call b (LimbArithmetic.big_add m))

let nat_zero b =
  i32_const b 2;
  ref_i31 b

let nat_monus m =
  helper m "nat monus" [ Builder.Any; Builder.Any ] [ Builder.Any ] (fun f b ->
      let x = local f Builder.I64 and y = local f Builder.I64 in
      let ex = local f Builder.I32 and ey = local f Builder.I32 in
      when_both_small b (fun () ->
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
          Builder.i32_gt_u b;
          Builder.select b;
          ref_i31 b);
      when_both_words m b ~x ~y (fun () ->
          local_get b x;
          local_get b y;
          i64_sub b;
          i64_const b 0L;
          local_get b x;
          local_get b y;
          Builder.i64_gt_u b;
          Builder.select b;
          call b (nat_of_u64 m));
      limbs_of_both m b;
      call b (big_compare m);
      i32_const b 1;
      Builder.i32_lt_s b;
      when_ b (fun () ->
          nat_zero b;
          return_ b);
      limbs_of_both m b;
      call b (LimbArithmetic.big_sub m))

(* Whether [product], the low 64 bits of [x] times [y], lost no bit: [x] is 0
   or the product divides back to [y]. *)
let fits_word b ~product ~x ~y =
  local_get b x;
  Builder.i64_eqz b;
  if_else b (Some Builder.I32)
    (fun () -> i32_const b 1)
    (fun () ->
      local_get b product;
      local_get b x;
      Builder.i64_div_u b;
      local_get b y;
      Builder.i64_eq b)

let nat_mul m =
  helper m "nat mul" [ Builder.Any; Builder.Any ] [ Builder.Any ] (fun f b ->
      let x = local f Builder.I64
      and y = local f Builder.I64
      and product = local f Builder.I64 in
      when_both_small b (fun () ->
          (* Below 2⁶⁰. *)
          Limbs.small_value b 0;
          Limbs.small_value b 1;
          Builder.i64_mul b;
          call b (nat_of_u64 m));
      both_words m b ~x ~y;
      when_ b (fun () ->
          local_get b x;
          local_get b y;
          Builder.i64_mul b;
          local_set b product;
          fits_word b ~product ~x ~y;
          when_ b (fun () ->
              local_get b product;
              call b (nat_of_u64 m);
              return_ b));
      limbs_of_both m b;
      call b (LimbArithmetic.big_mul m))

(* {1 Comparisons} *)

let nat_equal m =
  helper m "nat equal" [ Builder.Any; Builder.Any ] [ Builder.I32 ] (fun f b ->
      let x = local f Builder.I64 and y = local f Builder.I64 in
      when_both_small b (fun () ->
          encoded b 0;
          encoded b 1;
          Builder.i32_eq b);
      when_both_words m b ~x ~y (fun () ->
          local_get b x;
          local_get b y;
          Builder.i64_eq b);
      (* One of them is below 2⁶³ and the other is not. *)
      local_get b x;
      local_get b y;
      Builder.i64_and b;
      is_word b;
      when_ b (fun () ->
          i32_const b 0;
          return_ b);
      limbs_of_both m b;
      call b (big_compare m);
      Builder.i32_eqz b)

let nat_less m =
  helper m "nat less" [ Builder.Any; Builder.Any ] [ Builder.I32 ] (fun f b ->
      let x = local f Builder.I64 and y = local f Builder.I64 in
      when_both_small b (fun () ->
          encoded b 0;
          encoded b 1;
          i32_lt_u b);
      when_both_words m b ~x ~y (fun () ->
          local_get b x;
          local_get b y;
          Builder.i64_lt_u b);
      limbs_of_both m b;
      call b (big_compare m);
      i32_const b (-1);
      Builder.i32_eq b)

(* {1 Division} *)

(* The locals that hold the four arguments as machine words. A natural of 2⁶³
   or more is negative there. *)
type words = { k : int; m : int; n : int; j : int }

(* The answer for four machine words. Both cases return. *)
let div_mod_words m b ~div words =
  local_get b words.n;
  local_get b words.j;
  Builder.i64_gt_u b;
  when_ b (fun () ->
      local_get b words.n;
      local_get b words.j;
      i64_sub b;
      i64_const b 1L;
      i64_sub b;
      local_get b words.m;
      i64_const b 1L;
      i64_add b;
      if div then (
        Builder.i64_div_u b;
        local_get b words.k;
        i64_add b;
        i64_const b 1L;
        i64_add b)
      else Builder.i64_rem_u b;
      call b (nat_of_u64 m);
      return_ b);
  if div then local_get b 0
  else (
    local_get b words.k;
    local_get b words.n;
    i64_add b;
    call b (nat_of_u64 m));
  return_ b

(* The answer over limbs, left on the stack or returned. *)
let div_mod_limbs m b ~div ~quotient ~remainder =
  local_get b 3;
  local_get b 2;
  call b (nat_less m);
  when_ b (fun () ->
      local_get b 2;
      local_get b 3;
      call b (nat_monus m);
      call b (nat_pred m);
      call b (nat_limbs m);
      local_get b 1;
      call b (nat_suc m);
      call b (nat_limbs m);
      call b (LimbArithmetic.big_divmod m);
      local_set b remainder;
      local_set b quotient;
      if div then (
        local_get b 0;
        call b (nat_suc m);
        local_get b quotient;
        call b (nat_add m))
      else local_get b remainder;
      return_ b);
  local_get b 0;
  if not div then (
    local_get b 2;
    call b (nat_add m))

(* [div-helper k m n j] is k + 1 + (n - j - 1) / (m + 1) when n > j, else k;
   [mod-helper k m n j] is (n - j - 1) mod (m + 1) when n > j, else k + n.
   Below 2⁶³ every intermediate value stays below 2⁶⁴. *)
let nat_div_mod m ~div =
  helper m
    (if div then "nat div helper" else "nat mod helper")
    [ Builder.Any; Builder.Any; Builder.Any; Builder.Any ]
    [ Builder.Any ]
    (fun f b ->
      let k = local f Builder.I64 in
      let divisor = local f Builder.I64 in
      let n = local f Builder.I64 in
      let j = local f Builder.I64 in
      let quotient = local f Builder.Any in
      let remainder = local f Builder.Any in
      load_value m b 0 ~into:k;
      load_value m b 1 ~into:divisor;
      i64_or b;
      load_value m b 2 ~into:n;
      i64_or b;
      load_value m b 3 ~into:j;
      i64_or b;
      is_word b;
      when_ b (fun () -> div_mod_words m b ~div { k; m = divisor; n; j });
      div_mod_limbs m b ~div ~quotient ~remainder)

(* A natural modulo [d], which is below 2³¹. *)
let nat_mod_small m d =
  helper m
    ("nat mod " ^ string_of_int d)
    [ Builder.Any ] [ Builder.I32 ]
    (fun f b ->
      let x = local f Builder.I64 in
      load_value m b 0 ~into:x;
      is_word b;
      if_else b (Some Builder.I32)
        (fun () ->
          local_get b x;
          i64_const b (Int64.of_int d);
          Builder.i64_rem_u b;
          Builder.i32_wrap_i64 b)
        (fun () ->
          Limbs.stored_limbs b 0;
          call b (Limbs.limbs_copy m);
          i32_const b d;
          call b (LimbArithmetic.limbs_div_small m)))

(* {1 Conversions} *)

let nat_to_float m =
  helper m "nat to float" [ Builder.Any ] [ Builder.F64 ] (fun f b ->
      let x = local f Builder.I64 in
      load_value m b 0 ~into:x;
      is_word b;
      if_else b (Some Builder.F64)
        (fun () ->
          local_get b x;
          Builder.f64_convert_i64_u b)
        (fun () ->
          Limbs.stored_limbs b 0;
          call b (Conversion.big_to_float m)))

(* A natural modulo 2⁶⁴. *)
let nat_to_word m =
  helper m "nat to word" [ Builder.Any ] [ Builder.I64 ] (fun f b ->
      let x = local f Builder.I64 and limbs = local f Limbs.limbs in
      load_value m b 0 ~into:x;
      is_word b;
      if_else b (Some Builder.I64)
        (fun () -> local_get b x)
        (fun () ->
          Limbs.stored_limbs b 0;
          local_tee b limbs;
          Limbs.word_of_limbs m b limbs))

(* A natural that crosses to the host as an [i64]: one of 2⁶³ or more would
   read as negative, so it traps, which is resource exhaustion. *)
let nat_to_host m =
  helper m "nat to host" [ Builder.Any ] [ Builder.I64 ] (fun f b ->
      let x = local f Builder.I64 in
      load_value m b 0 ~into:x;
      i64_const b 0L;
      Builder.i64_lt_s b;
      when_ b (fun () -> Builder.unreachable b);
      local_get b x)

(* {1 Literals} *)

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
    if value < Int64.of_int Limbs.small_limit then (
      i32_const b (Int64.to_int value + 2);
      ref_i31 b)
    else (
      i64_const b value;
      struct_new b nat_type)
  else (
    Array.iter (i32_const b) limbs;
    array_new_fixed b limbs_type (Array.length limbs);
    struct_new b big_type)
