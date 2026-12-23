let when_, until, repeat_while = Control.(when_, until, repeat_while)
let if_else, increase, decrease = Control.(if_else, increase, decrease)
let units_type = Builder.units_type
let i32_const, i64_const = Builder.(i32_const, i64_const)
let local_get, local_set = Builder.(local_get, local_set)
let local_tee = Builder.local_tee
let global_get, global_set = Builder.(global_get, global_set)
let call = Builder.call
let array_new_default, array_get_u = Builder.(array_new_default, array_get_u)
let array_set, array_len = Builder.(array_set, array_len)
let array_copy = Builder.array_copy
let i32_add, i32_sub = Builder.(i32_add, i32_sub)
let local = Builder.local
let helper = Builder.helper

(* {1 A growable buffer of code units}

   [show] and its relatives write into one module-wide array. They call no
   compiled code while they write, so the buffer is never shared. *)

let units m =
  Builder.named_global m "buffer" (Builder.Ref_null units_type) (fun b ->
      Builder.ref_null b units_type)

let length m =
  Builder.named_global m "buffer length" Builder.I32 (fun b -> i32_const b 0)

let reset m =
  helper m "buffer reset" [] [] (fun _ b ->
      let units = units m and length = length m in
      global_get b units;
      Builder.ref_is_null b;
      when_ b (fun () ->
          i32_const b 64;
          array_new_default b units_type;
          global_set b units);
      i32_const b 0;
      global_set b length)

(* Move the full buffer to an array of twice its length. *)
let double b ~units ~length ~grown =
  global_get b length;
  i32_const b 2;
  Builder.i32_mul b;
  array_new_default b units_type;
  local_tee b grown;
  i32_const b 0;
  global_get b units;
  i32_const b 0;
  global_get b length;
  array_copy b units_type;
  local_get b grown;
  global_set b units

let push m =
  helper m "buffer push" [ Builder.I32 ] [] (fun f b ->
      let units = units m and length = length m in
      let grown = local f (Builder.Ref_null units_type) in
      global_get b length;
      global_get b units;
      array_len b;
      Builder.i32_ge_u b;
      when_ b (fun () -> double b ~units ~length ~grown);
      global_get b units;
      global_get b length;
      local_get b 0;
      array_set b units_type;
      global_get b length;
      i32_const b 1;
      i32_add b;
      global_set b length)

let push_code m =
  helper m "buffer push code" [ Builder.I32 ] [] (fun _ b ->
      let push = push m in
      Surrogates.needs_pair b 0;
      if_else b None
        (fun () ->
          Surrogates.high_of b 0;
          call b push;
          Surrogates.low_of b 0;
          call b push)
        (fun () ->
          local_get b 0;
          call b push))

let take m =
  helper m "buffer take" [] [ Builder.Any ] (fun f b ->
      let units = units m and length = length m in
      match m.strings with
      | Builder.Js_strings ->
          global_get b units;
          i32_const b 0;
          global_get b length;
          call b (Strings.js m "fromCharCodeArray");
          Builder.any_of_extern b
      | Builder.Owned_strings ->
          let copy = local f (Builder.Ref_null units_type) in
          Strings.copy_units b
            ~source:(fun () -> global_get b units)
            ~offset:(fun () -> i32_const b 0)
            ~length:(fun () -> global_get b length)
            ~into:copy)

(* Reverse the units of the buffer from [start] to its end. *)
let reverse m =
  helper m "buffer reverse" [ Builder.I32 ] [] (fun f b ->
      let units = units m and length = length m in
      let i = local f Builder.I32
      and j = local f Builder.I32
      and t = local f Builder.I32 in
      local_get b 0;
      local_set b i;
      global_get b length;
      i32_const b 1;
      i32_sub b;
      local_set b j;
      until b
        (fun () ->
          local_get b i;
          local_get b j;
          Builder.i32_ge_s b)
        (fun () ->
          global_get b units;
          local_get b i;
          array_get_u b units_type;
          local_set b t;
          global_get b units;
          local_get b i;
          global_get b units;
          local_get b j;
          array_get_u b units_type;
          array_set b units_type;
          global_get b units;
          local_get b j;
          local_get b t;
          array_set b units_type;
          increase b i ~by:1;
          decrease b j ~by:1))

(* The decimal digits of an unsigned [i64]. *)
let push_decimal m =
  helper m "buffer push decimal" [ Builder.I64 ] [] (fun f b ->
      let start = local f Builder.I32 in
      global_get b (length m);
      local_set b start;
      repeat_while b (fun () ->
          local_get b 0;
          i64_const b 10L;
          Builder.i64_rem_u b;
          Builder.i32_wrap_i64 b;
          i32_const b 48;
          i32_add b;
          call b (push m);
          local_get b 0;
          i64_const b 10L;
          Builder.i64_div_u b;
          local_tee b 0;
          i64_const b 0L;
          Builder.i64_ne b);
      local_get b start;
      call b (reverse m))

let push_ascii m b text =
  String.iter
    (fun c ->
      i32_const b (Char.code c);
      call b (push m))
    text
