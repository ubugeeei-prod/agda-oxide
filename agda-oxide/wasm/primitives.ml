module StringLists = String_lists

let if_else = Control.if_else
let i32_const, f64_const = Builder.(i32_const, f64_const)
let local_get, local_set = Builder.(local_get, local_set)
let local_tee = Builder.local_tee
let call = Builder.call
let i32_eq, i32_and = Builder.(i32_eq, i32_and)
let local = Builder.local
let bool_of_i32 = Builder.bool_of_i32
let box_char, unbox_char = Builder.(box_char, unbox_char)
let box_float, unbox_float = Builder.(box_float, unbox_float)

(* A primitive takes its operands from the stack, each unboxed as it is
   pushed, and leaves its boxed result there. *)
type operation = {
  unary : bool;
  unbox : Buffer.t -> unit;
  compute : unit -> unit;
}

let unary ?(unbox = ignore) compute = { unary = true; unbox; compute }
let binary ?(unbox = ignore) compute = { unary = false; unbox; compute }

(* {1 Characters} *)

(* Code points beyond U+10FFFF wrap and surrogates become U+FFFD. *)
let char_of_nat (m : Builder.module_) f b =
  let code = local f Builder.I32 in
  unary (fun () ->
      call b (Naturals.nat_mod_small m 1114112);
      local_set b code;
      local_get b code;
      i32_const b 0xfffff800;
      i32_and b;
      i32_const b 0xd800;
      i32_eq b;
      if_else b (Some Builder.I32)
        (fun () -> i32_const b 0xfffd)
        (fun () -> local_get b code);
      box_char b)

(* A code point is always a small natural. *)
let nat_of_char b =
  unary ~unbox:unbox_char (fun () ->
      i32_const b 2;
      Builder.i32_add b;
      Builder.ref_i31 b)

let change_case m b table =
  unary ~unbox:unbox_char (fun () ->
      call b (Characters.mapped m table);
      box_char b)

(* {1 Floats} *)

let compare_floats b instruction =
  binary ~unbox:unbox_float (fun () ->
      instruction b;
      bool_of_i32 b)

let combine_floats b instruction =
  binary ~unbox:unbox_float (fun () ->
      instruction b;
      box_float b)

let map_float b instruction =
  unary ~unbox:unbox_float (fun () ->
      instruction b;
      box_float b)

(* A test that reads its operand from the stack and again from a local. *)
let test_float f b test =
  let x = local f Builder.F64 in
  unary ~unbox:unbox_float (fun () ->
      local_tee b x;
      test x;
      bool_of_i32 b)

let is_infinite b =
  unary ~unbox:unbox_float (fun () ->
      Builder.f64_abs b;
      f64_const b Float.infinity;
      Builder.f64_eq b;
      bool_of_i32 b)

let is_nan f b =
  test_float f b (fun x ->
      local_get b x;
      Builder.f64_ne b)

(* Zero with the sign bit set. *)
let is_negative_zero f b =
  test_float f b (fun x ->
      f64_const b 0.;
      Builder.f64_eq b;
      local_get b x;
      Builder.i64_reinterpret_f64 b;
      Builder.i64_const b 0L;
      Builder.i64_lt_s b;
      i32_and b)

(* Number.isSafeInteger: integral and at most 2⁵³ - 1 in magnitude. *)
let is_safe_integer f b =
  test_float f b (fun x ->
      local_get b x;
      Builder.f64_trunc b;
      Builder.f64_eq b;
      local_get b x;
      Builder.f64_abs b;
      f64_const b 9007199254740991.;
      Builder.f64_le b;
      i32_and b)

(* {1 Selection}

   [compute] asks for its runtime helper only when it runs, after the
   operands, since a helper takes its index on first use. *)

let operation (ctx : Operands.context) (f : Builder.fn) (op : Erase.primitive) =
  let b = f.code and m = ctx.m in
  match op with
  | Erase.Nat_add ->
      binary (fun () -> Operands.inline_add f b ~slow:(Naturals.nat_add m))
  | Erase.Nat_sub -> binary (fun () -> call b (Naturals.nat_monus m))
  | Erase.Nat_mul -> binary (fun () -> call b (Naturals.nat_mul m))
  | Erase.Nat_equal ->
      binary (fun () ->
          Operands.inline_compare f b ~slow:(Naturals.nat_equal m) i32_eq;
          bool_of_i32 b)
  | Erase.Nat_less ->
      binary (fun () ->
          Operands.inline_compare f b ~slow:(Naturals.nat_less m)
            Builder.i32_lt_u;
          bool_of_i32 b)
  | Erase.Nat_div_helper ->
      binary (fun () -> call b (Naturals.nat_div_mod m ~div:true))
  | Erase.Nat_mod_helper ->
      binary (fun () -> call b (Naturals.nat_div_mod m ~div:false))
  | Erase.Char_to_nat -> nat_of_char b
  | Erase.Nat_to_char -> char_of_nat m f b
  | Erase.Char_equal ->
      binary ~unbox:unbox_char (fun () ->
          i32_eq b;
          bool_of_i32 b)
  | Erase.Char_property name ->
      unary ~unbox:unbox_char (fun () ->
          Characters.char_property m b name;
          bool_of_i32 b)
  | Erase.Char_upper -> change_case m b "toUpper"
  | Erase.Char_lower -> change_case m b "toLower"
  | Erase.Show_char -> unary (fun () -> call b (Formatting.show_char m))
  | Erase.Show_string -> unary (fun () -> call b (Formatting.show_string m))
  | Erase.Show_nat -> unary (fun () -> call b (Formatting.show_nat m))
  | Erase.Show_int { positive } ->
      unary (fun () -> call b (Formatting.show_int m ~positive))
  | Erase.String_to_list { nil; cons } ->
      unary (fun () -> call b (StringLists.to_list m ~nil ~cons))
  | Erase.String_from_list { cons; _ } ->
      unary (fun () -> call b (StringLists.from_list m ~cons))
  | Erase.String_uncons { nothing; just; pair } ->
      Hashtbl.replace ctx.records Builder.pair_datatype pair;
      unary (fun () -> call b (StringLists.uncons m ~nothing ~just))
  | Erase.String_append -> binary (fun () -> call b (Strings.string_append m))
  | Erase.String_equal ->
      binary (fun () ->
          call b (Strings.string_equal m);
          bool_of_i32 b)
  | Erase.Float_equal -> compare_floats b Builder.f64_eq
  | Erase.Float_less -> compare_floats b Builder.f64_lt
  | Erase.Float_le -> compare_floats b Builder.f64_le
  | Erase.Float_infinite -> is_infinite b
  | Erase.Float_nan -> is_nan f b
  | Erase.Float_negative_zero -> is_negative_zero f b
  | Erase.Float_safe_integer -> is_safe_integer f b
  | Erase.Float_add -> combine_floats b Builder.f64_add
  | Erase.Float_sub -> combine_floats b Builder.f64_sub
  | Erase.Float_mul -> combine_floats b Builder.f64_mul
  | Erase.Float_div -> combine_floats b Builder.f64_div
  | Erase.Float_negate -> map_float b Builder.f64_neg
  | Erase.Float_sqrt -> map_float b Builder.f64_sqrt
  | Erase.Float_from_nat ->
      unary (fun () ->
          call b (Naturals.nat_to_float m);
          box_float b)
  | Erase.Word_to_nat ->
      unary ~unbox:Builder.unbox_word (fun () -> call b (Limbs.nat_of_u64 m))
  | Erase.Word_from_nat ->
      unary (fun () ->
          call b (Naturals.nat_to_word m);
          Builder.box_word b)
  | Erase.Force ->
      (* [Lower] emits a saturated [primForce] as an application. *)
      Builder.refuse "a force arity"
