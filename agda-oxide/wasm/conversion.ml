module LimbArithmetic = Limb_arithmetic

let if_else, when_, until, endless, repeat_while, increase =
  Control.(if_else, when_, until, endless, repeat_while, increase)

let limbs_type = Builder.limbs_type
let i32_const, i64_const = Builder.(i32_const, i64_const)
let local_get, local_set = Builder.(local_get, local_set)
let local_tee = Builder.local_tee
let call = Builder.call
let br = Builder.br
let i32_eqz = Builder.i32_eqz
let i32_add, i32_sub = Builder.(i32_add, i32_sub)
let i64_or, i64_shl = Builder.(i64_or, i64_shl)
let i64_extend_i32_u = Builder.i64_extend_i32_u
let local = Builder.local
let helper = Builder.helper

(* The locals of [big_to_float]. The top 64 bits begin at bit [shift], which
   is bit [offset] of limb [first]. *)
type top = { shift : int; first : int; offset : int; bits : int }

let limb_at m b index =
  local_get b 0;
  index ();
  call b (Limbs.limb m)

let set_sticky_bit b bits =
  local_get b bits;
  i64_const b 1L;
  i64_or b;
  local_set b bits

(* shift = bit length - 64 *)
let locate_top_bits m b ~size { shift; first; offset; _ } =
  local_get b 0;
  call b (Limbs.limbs_size m);
  local_tee b size;
  i32_const b 5;
  Builder.i32_shl b;
  local_get b 0;
  local_get b size;
  i32_const b 1;
  i32_sub b;
  Builder.array_get b limbs_type;
  Builder.i32_clz b;
  i32_sub b;
  i32_const b 64;
  i32_sub b;
  local_tee b shift;
  i32_const b 5;
  Builder.i32_shr_u b;
  local_set b first;
  local_get b shift;
  i32_const b 31;
  Builder.i32_and b;
  local_set b offset

(* The top bits come from two limbs, or from three at a nonzero offset. Then
   the bits of the first limb below the offset are sticky. *)
let read_top_bits m b { first; offset; bits; _ } =
  let limb_after distance =
    limb_at m b (fun () ->
        local_get b first;
        i32_const b distance;
        i32_add b)
  in
  limb_at m b (fun () -> local_get b first);
  limb_after 1;
  i64_const b 32L;
  i64_shl b;
  i64_or b;
  local_get b offset;
  i64_extend_i32_u b;
  Builder.i64_shr_u b;
  local_set b bits;
  local_get b offset;
  when_ b (fun () ->
      local_get b bits;
      limb_after 2;
      i64_const b 64L;
      local_get b offset;
      i64_extend_i32_u b;
      Builder.i64_sub b;
      i64_shl b;
      i64_or b;
      local_set b bits;
      limb_at m b (fun () -> local_get b first);
      i64_const b 1L;
      local_get b offset;
      i64_extend_i32_u b;
      i64_shl b;
      i64_const b 1L;
      Builder.i64_sub b;
      Builder.i64_and b;
      Builder.i64_eqz b;
      i32_eqz b;
      when_ b (fun () -> set_sticky_bit b bits))

(* The limbs below the first one are sticky. *)
let read_lower_limbs b ~index { first; bits; _ } =
  until b
    (fun () ->
      local_get b index;
      local_get b first;
      Builder.i32_ge_u b)
    (fun () ->
      local_get b 0;
      local_get b index;
      Builder.array_get b limbs_type;
      when_ b (fun () ->
          set_sticky_bit b bits;
          br b 2);
      increase b index ~by:1)

(* x × 2^shift, at most 2¹⁰⁰⁰ at a time, which is exact until infinity. *)
let scale b ~x ~step { shift; _ } =
  until b
    (fun () ->
      local_get b shift;
      i32_eqz b)
    (fun () ->
      i32_const b 1000;
      local_get b shift;
      local_get b shift;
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
      Builder.f64_reinterpret_i64 b;
      Builder.f64_mul b;
      local_set b x;
      local_get b shift;
      local_get b step;
      i32_sub b;
      local_set b shift)

(* The nearest [f64] to the limbs of a natural of 2⁶³ or more: the top 64
   bits with a sticky bit for the rest, scaled by a power of two. *)
let big_to_float m =
  helper m "big to float" [ Builder.Ref_null limbs_type ] [ Builder.F64 ]
    (fun f b ->
      let size = local f Builder.I32 in
      let shift = local f Builder.I32 in
      let first = local f Builder.I32 in
      let offset = local f Builder.I32 in
      let bits = local f Builder.I64 in
      let x = local f Builder.F64 in
      let step = local f Builder.I32 in
      let index = local f Builder.I32 in
      let top = { shift; first; offset; bits } in
      locate_top_bits m b ~size top;
      read_top_bits m b top;
      read_lower_limbs b ~index top;
      local_get b bits;
      Builder.f64_convert_i64_u b;
      local_set b x;
      scale b ~x ~step top;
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
        Builder.i32_rem_u b;
        i32_const b 48;
        i32_add b;
        call b (Strings.buffer_push m);
        local_get b chunk;
        i32_const b 10;
        Builder.i32_div_u b;
        local_set b chunk
      in
      Builder.global_get b (Strings.buffer_length m);
      local_set b start;
      local_get b 0;
      call b (Limbs.limbs_copy m);
      local_set b copy;
      endless b (fun () ->
          local_get b copy;
          i32_const b 1_000_000_000;
          call b (LimbArithmetic.limbs_div_small m);
          local_set b chunk;
          local_get b copy;
          call b (Limbs.limbs_size m);
          i32_eqz b;
          when_ b (fun () ->
              repeat_while b (fun () ->
                  digit ();
                  local_get b chunk);
              br b 2);
          i32_const b 9;
          local_set b k;
          repeat_while b (fun () ->
              digit ();
              local_get b k;
              i32_const b 1;
              i32_sub b;
              local_tee b k));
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
      if_else b None
        (fun () ->
          local_get b x;
          call b (Strings.buffer_push_decimal m))
        (fun () ->
          local_get b 0;
          Builder.cast b Builder.big_type;
          Builder.struct_get b Builder.big_type 0;
          call b (buffer_push_big m)))
