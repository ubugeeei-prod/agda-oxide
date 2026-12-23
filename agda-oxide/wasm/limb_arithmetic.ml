let when_, until = Control.(when_, until)
let increase, decrease = Control.(increase, decrease)
let limbs_type = Builder.limbs_type
let i32_const, i64_const = Builder.(i32_const, i64_const)
let local_get, local_set = Builder.(local_get, local_set)
let local_tee = Builder.local_tee
let call = Builder.call
let array_new_default, array_get = Builder.(array_new_default, array_get)
let array_set, array_len = Builder.(array_set, array_len)
let i32_add, i32_or = Builder.(i32_add, i32_or)
let i32_shl, i32_shr_u = Builder.(i32_shl, i32_shr_u)
let i64_add, i64_sub = Builder.(i64_add, i64_sub)
let i32_wrap_i64, i64_extend_i32_u = Builder.(i32_wrap_i64, i64_extend_i32_u)
let local = Builder.local
let helper = Builder.helper
let limbs, limb, limbs_size = Limbs.(limbs, limb, limbs_size)
let upper_half, nat_of_limbs = Limbs.(upper_half, nat_of_limbs)

(* {1 Arithmetic on limbs}

   The operations of the naturals that fit no machine word. A [big_]
   operation takes its operands as limbs and answers a natural in its
   smallest representation; the others write limbs that their caller owns. *)

(* Limb [i] of [x] as an unsigned [i64], or 0 past the end. *)
let limb_at m b x i =
  local_get b x;
  local_get b i;
  call b (limb m)

(* Limb [i] of [x], which has one, as an [i32]. *)
let get_limb b x i =
  local_get b x;
  local_get b i;
  array_get b limbs_type

(* Limb [i] of [dest] := the low half of the [i64] in local [t]. *)
let set_low_half b ~dest ~i t =
  local_get b dest;
  local_get b i;
  local_get b t;
  i32_wrap_i64 b;
  array_set b limbs_type

(* A loop over limb indices [i] from 0 below [bound]. *)
let count_up b ~i ~bound body =
  until b
    (fun () ->
      local_get b i;
      bound ();
      Builder.i32_ge_u b)
    (fun () ->
      body ();
      increase b i ~by:1)

let each_limb b ~i ~dest body =
  i32_const b 0;
  local_set b i;
  count_up b ~i body ~bound:(fun () ->
      local_get b dest;
      array_len b)

(* A loop that lowers [i] to 0 and runs its body after each step. *)
let count_down b i body =
  until b
    (fun () ->
      local_get b i;
      Builder.i32_eqz b)
    (fun () ->
      decrease b i ~by:1;
      body ())

(* {2 Sums and differences} *)

(* [dest] := [a] + [b]; [dest] has room for the carry. *)
let limbs_add m =
  helper m "limbs add" [ limbs; limbs; limbs ] [] (fun f b ->
      let i = local f Builder.I32 and t = local f Builder.I64 in
      each_limb b ~i ~dest:0 (fun () ->
          limb_at m b 1 i;
          limb_at m b 2 i;
          i64_add b;
          local_get b t;
          upper_half b;
          i64_add b;
          local_set b t;
          set_low_half b ~dest:0 ~i t))

(* [dest] := [a] - [b] for [a] at least [b]; [dest] may be [a]. *)
let limbs_sub m =
  helper m "limbs sub" [ limbs; limbs; limbs ] [] (fun f b ->
      let i = local f Builder.I32
      and t = local f Builder.I64
      and borrow = local f Builder.I64 in
      each_limb b ~i ~dest:0 (fun () ->
          limb_at m b 1 i;
          limb_at m b 2 i;
          i64_sub b;
          local_get b borrow;
          i64_sub b;
          local_tee b t;
          i64_const b 0L;
          Builder.i64_lt_s b;
          i64_extend_i32_u b;
          local_set b borrow;
          set_low_half b ~dest:0 ~i t))

let big_add m =
  helper m "big add" [ limbs; limbs ] [ Builder.Any ] (fun f b ->
      let dest = local f limbs in
      let both_lengths () =
        local_get b 0;
        array_len b;
        local_get b 1;
        array_len b
      in
      (* The longer operand's length and one more for the carry. *)
      both_lengths ();
      both_lengths ();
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
  helper m "big sub" [ limbs; limbs ] [ Builder.Any ] (fun f b ->
      let dest = local f limbs in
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
  helper m "big compare" [ limbs; limbs ] [ Builder.I32 ] (fun f b ->
      let n = local f Builder.I32 and other = local f Builder.I32 in
      let x = local f Builder.I32 and y = local f Builder.I32 in
      let return_order_of left right =
        i32_const b (-1);
        i32_const b 1;
        local_get b left;
        local_get b right;
        Builder.i32_lt_u b;
        Builder.select b;
        Builder.return_ b
      in
      local_get b 0;
      call b (limbs_size m);
      local_tee b n;
      local_get b 1;
      call b (limbs_size m);
      local_tee b other;
      Builder.i32_ne b;
      when_ b (fun () -> return_order_of n other);
      count_down b n (fun () ->
          get_limb b 0 n;
          local_set b x;
          get_limb b 1 n;
          local_set b y;
          local_get b x;
          local_get b y;
          Builder.i32_ne b;
          when_ b (fun () -> return_order_of x y));
      i32_const b 0)

(* {2 Products} *)

let big_mul m =
  helper m "big mul" [ limbs; limbs ] [ Builder.Any ] (fun f b ->
      let left_size = local f Builder.I32 in
      let right_size = local f Builder.I32 in
      let i = local f Builder.I32 and j = local f Builder.I32 in
      let digit = local f Builder.I64 in
      let t = local f Builder.I64 in
      let product = local f limbs in
      let product_limb offset =
        local_get b product;
        local_get b i;
        local_get b offset;
        i32_add b
      in
      let carry () =
        local_get b t;
        upper_half b
      in
      (* t = digit × b[j] + product[i + j] + carry, which stays below 2⁶⁴. *)
      let multiply_limb () =
        local_get b digit;
        limb_at m b 1 j;
        Builder.i64_mul b;
        product_limb j;
        call b (limb m);
        i64_add b;
        carry ();
        i64_add b;
        local_set b t;
        product_limb j;
        local_get b t;
        i32_wrap_i64 b;
        array_set b limbs_type
      in
      local_get b 0;
      call b (limbs_size m);
      local_set b left_size;
      local_get b 1;
      call b (limbs_size m);
      local_tee b right_size;
      local_get b left_size;
      i32_add b;
      array_new_default b limbs_type;
      local_set b product;
      count_up b ~i
        ~bound:(fun () -> local_get b left_size)
        (fun () ->
          limb_at m b 0 i;
          local_set b digit;
          i64_const b 0L;
          local_set b t;
          i32_const b 0;
          local_set b j;
          count_up b ~i:j
            ~bound:(fun () -> local_get b right_size)
            multiply_limb;
          product_limb right_size;
          carry ();
          i32_wrap_i64 b;
          array_set b limbs_type);
      local_get b product;
      call b (nat_of_limbs m))

(* {2 Quotients and remainders} *)

(* Divide the limbs in place by a nonzero [d] below 2³², and answer the
   remainder. *)
let limbs_div_small m =
  helper m "limbs div small" [ limbs; Builder.I32 ] [ Builder.I32 ] (fun f b ->
      let i = local f Builder.I32
      and remainder = local f Builder.I64
      and t = local f Builder.I64 in
      let divisor = local f Builder.I64 in
      local_get b 1;
      i64_extend_i32_u b;
      local_set b divisor;
      local_get b 0;
      array_len b;
      local_set b i;
      count_down b i (fun () ->
          local_get b remainder;
          i64_const b 32L;
          Builder.i64_shl b;
          limb_at m b 0 i;
          Builder.i64_or b;
          local_set b t;
          local_get b 0;
          local_get b i;
          local_get b t;
          local_get b divisor;
          Builder.i64_div_u b;
          i32_wrap_i64 b;
          array_set b limbs_type;
          local_get b t;
          local_get b divisor;
          Builder.i64_rem_u b;
          local_set b remainder);
      local_get b remainder;
      i32_wrap_i64 b)

(* The limb of [x] that holds bit [i]: the array and the index. *)
let limb_of_bit b x i =
  local_get b x;
  local_get b i;
  i32_const b 5;
  i32_shr_u b

(* The locals of [big_divmod]. *)
type division = {
  quotient : int;
  remainder : int;
  bit : int;  (** The bit of the dividend in turn, from the highest. *)
  k : int;  (** A limb of the remainder. *)
  carry : int;  (** The bit to shift into that limb. *)
  shifted : int;  (** The limb before the shift. *)
}

(* remainder := 2 × remainder + the current bit of the dividend. *)
let shift_in_bit b { remainder; bit; k; carry; shifted; _ } =
  limb_of_bit b 0 bit;
  array_get b limbs_type;
  local_get b bit;
  i32_shr_u b;
  i32_const b 1;
  Builder.i32_and b;
  local_set b carry;
  each_limb b ~i:k ~dest:remainder (fun () ->
      get_limb b remainder k;
      local_set b shifted;
      local_get b remainder;
      local_get b k;
      local_get b shifted;
      i32_const b 1;
      i32_shl b;
      local_get b carry;
      i32_or b;
      array_set b limbs_type;
      local_get b shifted;
      i32_const b 31;
      i32_shr_u b;
      local_set b carry)

let set_quotient_bit b { quotient; bit; _ } =
  limb_of_bit b quotient bit;
  limb_of_bit b quotient bit;
  array_get b limbs_type;
  i32_const b 1;
  local_get b bit;
  i32_shl b;
  i32_or b;
  array_set b limbs_type

(* The quotient and remainder of [n] by a nonzero [d], one bit at a time:
   bounded by the bits of [n] times the limbs of [d]. *)
let big_divmod m =
  helper m "big divmod" [ limbs; limbs ] [ Builder.Any; Builder.Any ]
    (fun f b ->
      let quotient = local f limbs in
      let remainder = local f limbs in
      let bit = local f Builder.I32 in
      let k = local f Builder.I32 in
      let carry = local f Builder.I32 in
      let shifted = local f Builder.I32 in
      let division = { quotient; remainder; bit; k; carry; shifted } in
      local_get b 0;
      call b (limbs_size m);
      local_tee b bit;
      array_new_default b limbs_type;
      local_set b quotient;
      local_get b 1;
      call b (limbs_size m);
      i32_const b 1;
      i32_add b;
      array_new_default b limbs_type;
      local_set b remainder;
      (* [bit] holds the dividend's limbs so far; count its bits. *)
      local_get b bit;
      i32_const b 5;
      i32_shl b;
      local_set b bit;
      count_down b bit (fun () ->
          shift_in_bit b division;
          local_get b remainder;
          local_get b 1;
          call b (big_compare m);
          i32_const b 0;
          Builder.i32_ge_s b;
          when_ b (fun () ->
              local_get b remainder;
              local_get b remainder;
              local_get b 1;
              call b (limbs_sub m);
              set_quotient_bit b division));
      local_get b quotient;
      call b (nat_of_limbs m);
      local_get b remainder;
      call b (nat_of_limbs m))
