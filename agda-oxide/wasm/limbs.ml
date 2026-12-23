let if_else, when_, until, increase, decrease =
  Control.(if_else, when_, until, increase, decrease)

let nat_type, limbs_type, big_type = Builder.(nat_type, limbs_type, big_type)
let i31_heap = Builder.i31_heap
let i32_const, i64_const = Builder.(i32_const, i64_const)
let local_get, local_set = Builder.(local_get, local_set)
let local_tee = Builder.local_tee
let call, cast, test = Builder.(call, cast, test)
let struct_new = Builder.struct_new
let array_new_default, array_get = Builder.(array_new_default, array_get)
let array_set, array_len = Builder.(array_set, array_len)
let loop = Builder.loop
let br_if = Builder.br_if
let return_ = Builder.return_
let i32_eqz, i32_ge_u = Builder.(i32_eqz, i32_ge_u)
let i32_add, i32_sub, i32_shl = Builder.(i32_add, i32_sub, i32_shl)
let i32_shr_u = Builder.i32_shr_u
let i64_add, i64_shr_u = Builder.(i64_add, i64_shr_u)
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

(* The [i31ref] payload n + 2 of a small natural in local [x]. *)
let encoded b x =
  local_get b x;
  cast b i31_heap;
  Builder.i31_get_u b

(* Whether the naturals in locals [x] and [y] are both small. *)
let both_small b x y =
  local_get b x;
  test b i31_heap;
  local_get b y;
  test b i31_heap;
  Builder.i32_and b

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
      i32_wrap_i64 b;
      local_get b 0;
      i64_const b 32L;
      i64_shr_u b;
      i32_wrap_i64 b;
      Builder.array_new_fixed b limbs_type 2;
      struct_new b big_type)

(* The value of a natural below 2⁶³, or -1 for a larger one. *)
let nat_value m =
  helper m "nat value" [ Builder.Any ] [ Builder.I64 ] (fun _ b ->
      local_get b 0;
      test b i31_heap;
      if_else b (Some Builder.I64)
        (fun () ->
          encoded b 0;
          i32_const b 2;
          i32_sub b;
          i64_extend_i32_u b)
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
  helper m "nat limbs" [ Builder.Any ] [ Builder.Ref_null limbs_type ]
    (fun f b ->
      let x = local f Builder.I64 in
      local_get b 0;
      test b big_type;
      if_else b (Some (Builder.Ref_null limbs_type))
        (fun () ->
          local_get b 0;
          cast b big_type;
          Builder.struct_get b big_type 0)
        (fun () ->
          local_get b 0;
          call b (nat_value m);
          local_tee b x;
          i32_wrap_i64 b;
          local_get b x;
          i64_const b 32L;
          i64_shr_u b;
          i32_wrap_i64 b;
          Builder.array_new_fixed b limbs_type 2))

(* The number of limbs without leading zeros. *)
let limbs_size m =
  helper m "limbs size" [ Builder.Ref_null limbs_type ] [ Builder.I32 ]
    (fun f b ->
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
  helper m "limb" [ Builder.Ref_null limbs_type; Builder.I32 ] [ Builder.I64 ]
    (fun _ b ->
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

let limbs_copy m =
  helper m "limbs copy" [ Builder.Ref_null limbs_type ]
    [ Builder.Ref_null limbs_type ] (fun f b ->
      let copy = local f (Builder.Ref_null limbs_type) in
      local_get b 0;
      array_len b;
      array_new_default b limbs_type;
      local_tee b copy;
      i32_const b 0;
      local_get b 0;
      i32_const b 0;
      local_get b 0;
      array_len b;
      Builder.array_copy b limbs_type;
      local_get b copy)

(* The natural that fresh limbs denote, in its smallest representation. *)
let nat_of_limbs m =
  helper m "nat of limbs" [ Builder.Ref_null limbs_type ] [ Builder.Any ]
    (fun f b ->
      let n = local f Builder.I32
      and copy = local f (Builder.Ref_null limbs_type) in
      local_get b 0;
      call b (limbs_size m);
      local_tee b n;
      i32_const b 2;
      Builder.i32_le_u b;
      when_ b (fun () ->
          local_get b 0;
          i32_const b 0;
          call b (limb m);
          local_get b 0;
          i32_const b 1;
          call b (limb m);
          i64_const b 32L;
          Builder.i64_shl b;
          Builder.i64_or b;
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
      local_get b n;
      array_new_default b limbs_type;
      local_tee b copy;
      i32_const b 0;
      local_get b 0;
      i32_const b 0;
      local_get b n;
      Builder.array_copy b limbs_type;
      local_get b copy;
      struct_new b big_type)

(* A loop over limb indices [i] from 0 below the length of [dest]. *)
let each_limb b ~i ~dest body =
  i32_const b 0;
  local_set b i;
  until b
    (fun () ->
      local_get b i;
      local_get b dest;
      array_len b;
      i32_ge_u b)
    (fun () ->
      body ();
      increase b i ~by:1)

(* [dest] := [a] + [b]; [dest] has room for the carry. *)
let limbs_add m =
  let l = Builder.Ref_null limbs_type in
  helper m "limbs add" [ l; l; l ] [] (fun f b ->
      let i = local f Builder.I32 and t = local f Builder.I64 in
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
  let l = Builder.Ref_null limbs_type in
  helper m "limbs sub" [ l; l; l ] [] (fun f b ->
      let i = local f Builder.I32
      and t = local f Builder.I64
      and borrow = local f Builder.I64 in
      each_limb b ~i ~dest:0 (fun () ->
          local_get b 1;
          local_get b i;
          call b (limb m);
          local_get b 2;
          local_get b i;
          call b (limb m);
          Builder.i64_sub b;
          local_get b borrow;
          Builder.i64_sub b;
          local_tee b t;
          i64_const b 0L;
          Builder.i64_lt_s b;
          i64_extend_i32_u b;
          local_set b borrow;
          local_get b 0;
          local_get b i;
          local_get b t;
          i32_wrap_i64 b;
          array_set b limbs_type))

let big_add m =
  let l = Builder.Ref_null limbs_type in
  helper m "big add" [ l; l ] [ Builder.Any ] (fun f b ->
      let dest = local f l in
      local_get b 0;
      array_len b;
      local_get b 1;
      array_len b;
      local_get b 0;
      array_len b;
      local_get b 1;
      array_len b;
      Builder.i32_gt_u b;
      Builder.select b;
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
  let l = Builder.Ref_null limbs_type in
  helper m "big sub" [ l; l ] [ Builder.Any ] (fun f b ->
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
  let l = Builder.Ref_null limbs_type in
  helper m "big compare" [ l; l ] [ Builder.I32 ] (fun f b ->
      let n = local f Builder.I32 and other = local f Builder.I32 in
      let x = local f Builder.I32 and y = local f Builder.I32 in
      let answer below above =
        i32_const b (-1);
        i32_const b 1;
        local_get b below;
        local_get b above;
        Builder.i32_lt_u b;
        Builder.select b;
        return_ b
      in
      local_get b 0;
      call b (limbs_size m);
      local_tee b n;
      local_get b 1;
      call b (limbs_size m);
      local_tee b other;
      Builder.i32_ne b;
      when_ b (fun () -> answer n other);
      until b
        (fun () ->
          local_get b n;
          i32_eqz b)
        (fun () ->
          decrease b n ~by:1;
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
          Builder.i32_ne b;
          when_ b (fun () -> answer x y));
      i32_const b 0)

let big_mul m =
  let l = Builder.Ref_null limbs_type in
  helper m "big mul" [ l; l ] [ Builder.Any ] (fun f b ->
      let na = local f Builder.I32 and nb = local f Builder.I32 in
      let i = local f Builder.I32 and j = local f Builder.I32 in
      let ai = local f Builder.I64
      and t = local f Builder.I64
      and r = local f l in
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
      until b
        (fun () ->
          local_get b i;
          local_get b na;
          i32_ge_u b)
        (fun () ->
          local_get b 0;
          local_get b i;
          call b (limb m);
          local_set b ai;
          i64_const b 0L;
          local_set b t;
          i32_const b 0;
          local_set b j;
          until b
            (fun () ->
              local_get b j;
              local_get b nb;
              i32_ge_u b)
            (fun () ->
              (* t = ai × b[j] + r[i + j] + carry, which stays below 2⁶⁴. *)
              local_get b ai;
              local_get b 1;
              local_get b j;
              call b (limb m);
              Builder.i64_mul b;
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
              increase b j ~by:1);
          local_get b r;
          local_get b i;
          local_get b nb;
          i32_add b;
          local_get b t;
          i64_const b 32L;
          i64_shr_u b;
          i32_wrap_i64 b;
          array_set b limbs_type;
          increase b i ~by:1);
      local_get b r;
      call b (nat_of_limbs m))

(* Divide the limbs in place by a nonzero [d] below 2³², and answer the
   remainder. *)
let limbs_div_small m =
  helper m "limbs div small" [ Builder.Ref_null limbs_type; Builder.I32 ]
    [ Builder.I32 ] (fun f b ->
      let i = local f Builder.I32
      and r = local f Builder.I64
      and t = local f Builder.I64 in
      let d = local f Builder.I64 in
      local_get b 1;
      i64_extend_i32_u b;
      local_set b d;
      local_get b 0;
      array_len b;
      local_set b i;
      until b
        (fun () ->
          local_get b i;
          i32_eqz b)
        (fun () ->
          decrease b i ~by:1;
          local_get b r;
          i64_const b 32L;
          Builder.i64_shl b;
          local_get b 0;
          local_get b i;
          call b (limb m);
          Builder.i64_or b;
          local_set b t;
          local_get b 0;
          local_get b i;
          local_get b t;
          local_get b d;
          Builder.i64_div_u b;
          i32_wrap_i64 b;
          array_set b limbs_type;
          local_get b t;
          local_get b d;
          Builder.i64_rem_u b;
          local_set b r);
      local_get b r;
      i32_wrap_i64 b)

(* The quotient and remainder of [n] by a nonzero [d], one bit at a time:
   bounded by the bits of [n] times the limbs of [d]. *)
let big_divmod m =
  let l = Builder.Ref_null limbs_type in
  helper m "big divmod" [ l; l ] [ Builder.Any; Builder.Any ] (fun f b ->
      let q = local f l and r = local f l in
      let i = local f Builder.I32 and k = local f Builder.I32 in
      let carry = local f Builder.I32 and v = local f Builder.I32 in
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
      until b
        (fun () ->
          local_get b i;
          i32_eqz b)
        (fun () ->
          decrease b i ~by:1;
          (* r := 2r + bit i of n *)
          local_get b 0;
          local_get b i;
          i32_const b 5;
          i32_shr_u b;
          array_get b limbs_type;
          local_get b i;
          i32_shr_u b;
          i32_const b 1;
          Builder.i32_and b;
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
              Builder.i32_or b;
              array_set b limbs_type;
              local_get b v;
              i32_const b 31;
              i32_shr_u b;
              local_set b carry);
          local_get b r;
          local_get b 1;
          call b (big_compare m);
          i32_const b 0;
          Builder.i32_ge_s b;
          when_ b (fun () ->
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
              Builder.i32_or b;
              array_set b limbs_type));
      local_get b q;
      call b (nat_of_limbs m);
      local_get b r;
      call b (nat_of_limbs m))
