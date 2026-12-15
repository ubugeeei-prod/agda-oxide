let byte = Builder.byte
let limbs_type = Builder.limbs_type
let i32_const, i64_const = Builder.(i32_const, i64_const)
let local_get, local_set = Builder.(local_get, local_set)
let local_tee = Builder.local_tee
let call = Builder.call
let if_, block, loop = Builder.(if_, block, loop)
let br, br_if = Builder.(br, br_if)
let end_ = Builder.end_
let i32_eqz = Builder.i32_eqz
let i32_add, i32_sub = Builder.(i32_add, i32_sub)
let i64_or, i64_shl = Builder.(i64_or, i64_shl)
let i64_extend_i32_u = Builder.i64_extend_i32_u
let local = Builder.local
let helper = Builder.helper

(* The nearest [f64] to the limbs of a natural of 2⁶³ or more: the top 64
   bits with a sticky bit for the rest, scaled by a power of two. *)
let big_to_float m =
  helper m "big to float" [ Builder.Ref_null limbs_type ] [ Builder.F64 ]
    (fun f b ->
      let n = local f Builder.I32
      and s = local f Builder.I32
      and k = local f Builder.I32 in
      let off = local f Builder.I32
      and t = local f Builder.I64
      and x = local f Builder.F64 in
      let step = local f Builder.I32 and j = local f Builder.I32 in
      let limb_at index =
        local_get b 0;
        index ();
        call b (Limbs.limb m)
      in
      local_get b 0;
      call b (Limbs.limbs_size m);
      local_tee b n;
      (* s = bit length - 64 *)
      i32_const b 5;
      Builder.i32_shl b;
      local_get b 0;
      local_get b n;
      i32_const b 1;
      i32_sub b;
      Builder.array_get b limbs_type;
      Builder.i32_clz b;
      i32_sub b;
      i32_const b 64;
      i32_sub b;
      local_tee b s;
      i32_const b 5;
      Builder.i32_shr_u b;
      local_set b k;
      local_get b s;
      i32_const b 31;
      Builder.i32_and b;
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
      Builder.i64_shr_u b;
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
      Builder.i64_sub b;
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
      Builder.i64_sub b;
      Builder.i64_and b;
      Builder.i64_eqz b;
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
      Builder.i32_ge_u b;
      br_if b 1;
      local_get b 0;
      local_get b j;
      Builder.array_get b limbs_type;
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
      Builder.i32_gt_u b;
      Builder.select b;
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
  helper m "buffer push big" [ Builder.Ref_null limbs_type ] [] (fun f b ->
      let start = local f Builder.I32
      and copy = local f (Builder.Ref_null limbs_type) in
      let chunk = local f Builder.I32 and k = local f Builder.I32 in
      let digit () =
        local_get b chunk;
        i32_const b 10;
        byte b 0x70 (* i32.rem_u *);
        i32_const b 48;
        i32_add b;
        call b (Strings.buffer_push m);
        local_get b chunk;
        i32_const b 10;
        byte b 0x6e (* i32.div_u *);
        local_set b chunk
      in
      Builder.global_get b (Strings.buffer_length m);
      local_set b start;
      local_get b 0;
      call b (Limbs.limbs_copy m);
      local_set b copy;
      block b;
      loop b;
      local_get b copy;
      i32_const b 1_000_000_000;
      call b (Limbs.limbs_div_small m);
      local_set b chunk;
      local_get b copy;
      call b (Limbs.limbs_size m);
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
      call b (Strings.buffer_reverse m))

let buffer_push_nat m =
  helper m "buffer push nat" [ Builder.Any ] [] (fun f b ->
      let x = local f Builder.I64 in
      local_get b 0;
      call b (Limbs.nat_value m);
      local_tee b x;
      i64_const b 0L;
      Builder.i64_ge_s b;
      if_ b None;
      local_get b x;
      call b (Strings.buffer_push_decimal m);
      Builder.else_ b;
      local_get b 0;
      Builder.cast b Builder.big_type;
      Builder.struct_get b Builder.big_type 0;
      call b (buffer_push_big m);
      end_ b)
