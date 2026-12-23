let if_else, when_, until, decrease = Control.(if_else, when_, until, decrease)
let nat_type, limbs_type, big_type = Builder.(nat_type, limbs_type, big_type)
let i31_heap = Builder.i31_heap
let i32_const, i64_const = Builder.(i32_const, i64_const)
let local_get, local_set = Builder.(local_get, local_set)
let local_tee = Builder.local_tee
let call, cast, test = Builder.(call, cast, test)
let struct_new = Builder.struct_new
let array_new_default, array_get = Builder.(array_new_default, array_get)
let array_len = Builder.array_len
let br_if = Builder.br_if
let return_ = Builder.return_
let i32_eqz = Builder.i32_eqz
let i32_add, i32_sub = Builder.(i32_add, i32_sub)
let i32_wrap_i64, i64_extend_i32_u = Builder.(i32_wrap_i64, i64_extend_i32_u)
let local = Builder.local
let helper = Builder.helper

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

(* A reference to limbs, which every operation on them takes. *)
let limbs = Builder.Ref_null limbs_type

(* The [i31ref] payload n + 2 of a small natural in local [x]. *)
let encoded b x =
  local_get b x;
  cast b i31_heap;
  Builder.i31_get_u b

(* Whether the sum on the stack is the payload of a small natural. *)
let is_payload b =
  i32_const b (small_limit + 2);
  Builder.i32_lt_u b

(* Whether the naturals in locals [x] and [y] are both small. *)
let both_small b x y =
  local_get b x;
  test b i31_heap;
  local_get b y;
  test b i31_heap;
  Builder.i32_and b

(* The value of the small natural in local [x], as an [i64]. *)
let small_value b x =
  encoded b x;
  i32_const b 2;
  i32_sub b;
  i64_extend_i32_u b

(* The limbs of the natural of 2⁶³ or more in local [x]. *)
let stored_limbs b x =
  local_get b x;
  cast b big_type;
  Builder.struct_get b big_type 0

(* {2 Conversions}

   One machine word holds two limbs. *)

(* The upper 32 bits of the [i64] on the stack. *)
let upper_half b =
  i64_const b 32L;
  Builder.i64_shr_u b

(* Two fresh limbs for the [i64] that is on the stack and in local [x]. *)
let limbs_of_word b x =
  i32_wrap_i64 b;
  local_get b x;
  upper_half b;
  i32_wrap_i64 b;
  Builder.array_new_fixed b limbs_type 2

let nat_of_u64 m =
  helper m "nat of u64" [ Builder.I64 ] [ Builder.Any ] (fun _ b ->
      local_get b 0;
      i64_const b (Int64.of_int small_limit);
      Builder.i64_lt_u b;
      when_ b (fun () ->
          local_get b 0;
          i32_wrap_i64 b;
          i32_const b 2;
          i32_add b;
          Builder.ref_i31 b;
          return_ b);
      local_get b 0;
      i64_const b 0L;
      Builder.i64_ge_s b;
      when_ b (fun () ->
          local_get b 0;
          struct_new b nat_type;
          return_ b);
      local_get b 0;
      limbs_of_word b 0;
      struct_new b big_type)

(* The value of a natural below 2⁶³, or -1 for a larger one. *)
let nat_value m =
  helper m "nat value" [ Builder.Any ] [ Builder.I64 ] (fun _ b ->
      local_get b 0;
      test b i31_heap;
      if_else b (Some Builder.I64)
        (fun () -> small_value b 0)
        (fun () ->
          local_get b 0;
          test b nat_type;
          if_else b (Some Builder.I64)
            (fun () ->
              local_get b 0;
              cast b nat_type;
              Builder.struct_get b nat_type 0)
            (fun () -> i64_const b (-1L))))

(* The limbs of any natural; a natural below 2⁶³ gets two fresh ones. *)
let nat_limbs m =
  helper m "nat limbs" [ Builder.Any ] [ limbs ] (fun f b ->
      let x = local f Builder.I64 in
      local_get b 0;
      test b big_type;
      if_else b (Some limbs)
        (fun () -> stored_limbs b 0)
        (fun () ->
          local_get b 0;
          call b (nat_value m);
          local_tee b x;
          limbs_of_word b x))

(* The number of limbs without leading zeros. *)
let limbs_size m =
  helper m "limbs size" [ limbs ] [ Builder.I32 ] (fun f b ->
      let n = local f Builder.I32 in
      local_get b 0;
      array_len b;
      local_set b n;
      until b
        (fun () ->
          local_get b n;
          i32_eqz b)
        (fun () ->
          local_get b 0;
          local_get b n;
          i32_const b 1;
          i32_sub b;
          array_get b limbs_type;
          br_if b 1;
          decrease b n ~by:1);
      local_get b n)

(* Limb [i] as an unsigned [i64], or 0 past the end. *)
let limb m =
  helper m "limb" [ limbs; Builder.I32 ] [ Builder.I64 ] (fun _ b ->
      local_get b 1;
      local_get b 0;
      array_len b;
      Builder.i32_lt_u b;
      if_else b (Some Builder.I64)
        (fun () ->
          local_get b 0;
          local_get b 1;
          array_get b limbs_type;
          i64_extend_i32_u b)
        (fun () -> i64_const b 0L))

(* The first two of the limbs on the stack and in local [x], as an [i64]. *)
let word_of_limbs m b x =
  i32_const b 0;
  call b (limb m);
  local_get b x;
  i32_const b 1;
  call b (limb m);
  i64_const b 32L;
  Builder.i64_shl b;
  Builder.i64_or b

(* A copy, in local [into], of the first [length] limbs of parameter 0. *)
let copy_limbs b ~length ~into =
  length ();
  array_new_default b limbs_type;
  local_tee b into;
  i32_const b 0;
  local_get b 0;
  i32_const b 0;
  length ();
  Builder.array_copy b limbs_type;
  local_get b into

let limbs_copy m =
  helper m "limbs copy" [ limbs ] [ limbs ] (fun f b ->
      let copy = local f limbs in
      copy_limbs b ~into:copy ~length:(fun () ->
          local_get b 0;
          array_len b))

(* The natural that fresh limbs denote, in its smallest representation. *)
let nat_of_limbs m =
  helper m "nat of limbs" [ limbs ] [ Builder.Any ] (fun f b ->
      let n = local f Builder.I32 and copy = local f limbs in
      local_get b 0;
      call b (limbs_size m);
      local_tee b n;
      i32_const b 2;
      Builder.i32_le_u b;
      when_ b (fun () ->
          local_get b 0;
          word_of_limbs m b 0;
          call b (nat_of_u64 m);
          return_ b);
      local_get b n;
      local_get b 0;
      array_len b;
      Builder.i32_eq b;
      when_ b (fun () ->
          local_get b 0;
          struct_new b big_type;
          return_ b);
      copy_limbs b ~into:copy ~length:(fun () -> local_get b n);
      struct_new b big_type)
