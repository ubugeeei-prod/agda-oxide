let if_else, when_ = Control.(if_else, when_)
let nat_type, limbs_type, big_type = Builder.(nat_type, limbs_type, big_type)
let i32_const, i64_const = Builder.(i32_const, i64_const)
let local_get, local_set = Builder.(local_get, local_set)
let local_tee = Builder.local_tee
let call, cast = Builder.(call, cast)
let struct_new, struct_get = Builder.(struct_new, struct_get)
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
let big_compare = Limbs.big_compare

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
  when_ b (fun () ->
      fast ();
      return_ b)

let limbs_of_both m b =
  local_get b 0;
  call b (nat_limbs m);
  local_get b 1;
  call b (nat_limbs m)

let nat_suc m =
  helper m "nat suc" [ Builder.Any ] [ Builder.Any ] (fun f b ->
      let v = local f Builder.I32 and x = local f Builder.I64 in
      local_get b 0;
      Builder.test b Builder.i31_heap;
      when_ b (fun () ->
          encoded b 0;
          i32_const b 1;
          i32_add b;
          local_tee b v;
          i32_const b 0x40000000;
          i32_lt_u b;
          when_ b (fun () ->
              local_get b v;
              ref_i31 b;
              return_ b);
          local_get b v;
          i32_const b 2;
          i32_sub b;
          i64_extend_i32_u b;
          struct_new b nat_type;
          return_ b);
      local_get b 0;
      call b (nat_value m);
      local_tee b x;
      i64_const b 0L;
      i64_ge_s b;
      when_ b (fun () ->
          local_get b x;
          i64_const b 1L;
          i64_add b;
          call b (nat_of_u64 m);
          return_ b);
      local_get b 0;
      call b (nat_limbs m);
      i32_const b 1;
      array_new_fixed b limbs_type 1;
      call b (Limbs.big_add m))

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
      local_get b 0;
      call b (nat_value m);
      local_tee b x;
      i64_const b 0L;
      i64_ge_s b;
      when_ b (fun () ->
          local_get b x;
          i64_const b 1L;
          i64_sub b;
          call b (nat_of_u64 m);
          return_ b);
      local_get b 0;
      call b (nat_limbs m);
      i32_const b 1;
      array_new_fixed b limbs_type 1;
      call b (Limbs.big_sub m))

let nat_add m =
  helper m "nat add" [ Builder.Any; Builder.Any ] [ Builder.Any ] (fun f b ->
      let v = local f Builder.I32
      and x = local f Builder.I64
      and y = local f Builder.I64 in
      both_small b 0 1;
      when_ b (fun () ->
          encoded b 0;
          encoded b 1;
          i32_add b;
          i32_const b 2;
          i32_sub b;
          local_tee b v;
          i32_const b 0x40000000;
          i32_lt_u b;
          when_ b (fun () ->
              local_get b v;
              ref_i31 b;
              return_ b);
          local_get b v;
          i32_const b 2;
          i32_sub b;
          i64_extend_i32_u b;
          struct_new b nat_type;
          return_ b);
      (* Two values below 2⁶³ sum below 2⁶⁴. *)
      values m b ~x ~y (fun () ->
          local_get b x;
          local_get b y;
          i64_add b;
          call b (nat_of_u64 m));
      limbs_of_both m b;
      call b (Limbs.big_add m))

let nat_zero b =
  i32_const b 2;
  ref_i31 b

let nat_monus m =
  helper m "nat monus" [ Builder.Any; Builder.Any ] [ Builder.Any ] (fun f b ->
      let x = local f Builder.I64 and y = local f Builder.I64 in
      let ex = local f Builder.I32 and ey = local f Builder.I32 in
      both_small b 0 1;
      when_ b (fun () ->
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
          ref_i31 b;
          return_ b);
      values m b ~x ~y (fun () ->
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
      call b (Limbs.big_sub m))

let nat_mul m =
  helper m "nat mul" [ Builder.Any; Builder.Any ] [ Builder.Any ] (fun f b ->
      let x = local f Builder.I64
      and y = local f Builder.I64
      and p = local f Builder.I64 in
      both_small b 0 1;
      when_ b (fun () ->
          (* Below 2⁶⁰. *)
          encoded b 0;
          i32_const b 2;
          i32_sub b;
          i64_extend_i32_u b;
          encoded b 1;
          i32_const b 2;
          i32_sub b;
          i64_extend_i32_u b;
          Builder.i64_mul b;
          call b (nat_of_u64 m);
          return_ b);
      local_get b 0;
      call b (nat_value m);
      local_tee b x;
      local_get b 1;
      call b (nat_value m);
      local_tee b y;
      i64_or b;
      i64_const b 0L;
      i64_ge_s b;
      when_ b (fun () ->
          local_get b x;
          local_get b y;
          Builder.i64_mul b;
          local_set b p;
          (* No overflow when x is 0 or the product divides back to y. *)
          local_get b x;
          Builder.i64_eqz b;
          if_else b (Some Builder.I32)
            (fun () -> i32_const b 1)
            (fun () ->
              local_get b p;
              local_get b x;
              Builder.i64_div_u b;
              local_get b y;
              Builder.i64_eq b);
          when_ b (fun () ->
              local_get b p;
              call b (nat_of_u64 m);
              return_ b));
      limbs_of_both m b;
      call b (Limbs.big_mul m))

let nat_equal m =
  helper m "nat equal" [ Builder.Any; Builder.Any ] [ Builder.I32 ] (fun f b ->
      let x = local f Builder.I64 and y = local f Builder.I64 in
      both_small b 0 1;
      when_ b (fun () ->
          encoded b 0;
          encoded b 1;
          Builder.i32_eq b;
          return_ b);
      values m b ~x ~y (fun () ->
          local_get b x;
          local_get b y;
          Builder.i64_eq b);
      (* One of them is below 2⁶³ and the other is not. *)
      local_get b x;
      local_get b y;
      Builder.i64_and b;
      i64_const b 0L;
      i64_ge_s b;
      when_ b (fun () ->
          i32_const b 0;
          return_ b);
      limbs_of_both m b;
      call b (big_compare m);
      Builder.i32_eqz b)

let nat_less m =
  helper m "nat less" [ Builder.Any; Builder.Any ] [ Builder.I32 ] (fun f b ->
      let x = local f Builder.I64 and y = local f Builder.I64 in
      both_small b 0 1;
      when_ b (fun () ->
          encoded b 0;
          encoded b 1;
          i32_lt_u b;
          return_ b);
      values m b ~x ~y (fun () ->
          local_get b x;
          local_get b y;
          Builder.i64_lt_u b);
      limbs_of_both m b;
      call b (big_compare m);
      i32_const b (-1);
      Builder.i32_eq b)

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
      call b (Limbs.big_divmod m);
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
      let value param into =
        local_get b param;
        call b (nat_value m);
        local_tee b into
      in
      value 0 k;
      value 1 divisor;
      i64_or b;
      value 2 n;
      i64_or b;
      value 3 j;
      i64_or b;
      i64_const b 0L;
      i64_ge_s b;
      when_ b (fun () -> div_mod_words m b ~div { k; m = divisor; n; j });
      div_mod_limbs m b ~div ~quotient ~remainder)

(* A natural modulo [d], which is below 2³¹. *)
let nat_mod_small m d =
  helper m
    ("nat mod " ^ string_of_int d)
    [ Builder.Any ] [ Builder.I32 ]
    (fun f b ->
      let x = local f Builder.I64 in
      local_get b 0;
      call b (nat_value m);
      local_tee b x;
      i64_const b 0L;
      i64_ge_s b;
      if_else b (Some Builder.I32)
        (fun () ->
          local_get b x;
          i64_const b (Int64.of_int d);
          Builder.i64_rem_u b;
          Builder.i32_wrap_i64 b)
        (fun () ->
          local_get b 0;
          cast b big_type;
          struct_get b big_type 0;
          call b (Limbs.limbs_copy m);
          i32_const b d;
          call b (Limbs.limbs_div_small m)))

let nat_to_float m =
  helper m "nat to float" [ Builder.Any ] [ Builder.F64 ] (fun f b ->
      let x = local f Builder.I64 in
      local_get b 0;
      call b (nat_value m);
      local_tee b x;
      i64_const b 0L;
      i64_ge_s b;
      if_else b (Some Builder.F64)
        (fun () ->
          local_get b x;
          Builder.f64_convert_i64_u b)
        (fun () ->
          local_get b 0;
          cast b big_type;
          struct_get b big_type 0;
          call b (Conversion.big_to_float m)))

(* A natural modulo 2⁶⁴. *)
let nat_to_word m =
  helper m "nat to word" [ Builder.Any ] [ Builder.I64 ] (fun f b ->
      let x = local f Builder.I64
      and l = local f (Builder.Ref_null limbs_type) in
      local_get b 0;
      call b (nat_value m);
      local_tee b x;
      i64_const b 0L;
      i64_ge_s b;
      if_else b (Some Builder.I64)
        (fun () -> local_get b x)
        (fun () ->
          local_get b 0;
          cast b big_type;
          struct_get b big_type 0;
          local_tee b l;
          i32_const b 0;
          call b (Limbs.limb m);
          local_get b l;
          i32_const b 1;
          call b (Limbs.limb m);
          i64_const b 32L;
          Builder.i64_shl b;
          i64_or b))

(* A natural that crosses to the host as an [i64]: one of 2⁶³ or more would
   read as negative, so it traps, which is resource exhaustion. *)
let nat_to_host m =
  helper m "nat to host" [ Builder.Any ] [ Builder.I64 ] (fun f b ->
      let x = local f Builder.I64 in
      local_get b 0;
      call b (nat_value m);
      local_tee b x;
      i64_const b 0L;
      Builder.i64_lt_s b;
      when_ b (fun () -> Builder.unreachable b);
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
