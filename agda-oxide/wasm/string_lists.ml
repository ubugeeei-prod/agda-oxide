let if_else, when_ = Control.(if_else, when_)
let until, increase, decrease = Control.(until, increase, decrease)
let primitive_datatype = Builder.primitive_datatype
let units_type = Builder.units_type
let i32_const = Builder.i32_const
let local_get, local_set = Builder.(local_get, local_set)
let call = Builder.call
let i32_eqz = Builder.i32_eqz
let local = Builder.local
let helper = Builder.helper
let construct_fields, data_field = Builder.(construct_fields, data_field)
let string_length, string_unit = Strings.(string_length, string_unit)

(* {1 Strings as lists of characters}

   The constructors' tags come from the program's [Maybe] and [List]. *)

let uncons m ~nothing ~just =
  helper m (Printf.sprintf "uncons %d %d" nothing just)
    [ Builder.Any ] [ Builder.Any ] (fun f b ->
      let n = local f Builder.I32
      and code = local f Builder.I32
      and width = local f Builder.I32 in
      let zero = local f Builder.I32 in
      local_get b 0;
      call b (string_length m);
      Builder.local_tee b n;
      i32_eqz b;
      when_ b (fun () ->
          construct_fields b ~datatype:primitive_datatype ~tag:nothing ~arity:0
            ignore;
          Builder.return_ b);
      Strings.decode m b ~string:0 ~index:zero ~length:n ~code ~width;
      construct_fields b ~datatype:primitive_datatype ~tag:just ~arity:1
        (fun () ->
          construct_fields b ~datatype:Builder.pair_datatype ~tag:0 ~arity:2
            (fun () ->
              local_get b code;
              Builder.box_char b;
              local_get b 0;
              local_get b width;
              local_get b n;
              call b (Strings.string_slice m))))

(* With the last unit of a character in local [code] and its index in [i],
   take the high surrogate before a low one as well. *)
let include_high_surrogate m b ~i ~code ~high =
  local_get b code;
  Surrogates.is_low b;
  local_get b i;
  i32_const b 0;
  Builder.i32_gt_u b;
  Builder.i32_and b;
  when_ b (fun () ->
      local_get b 0;
      local_get b i;
      i32_const b 1;
      Builder.i32_sub b;
      call b (string_unit m);
      Builder.local_tee b high;
      Surrogates.is_high b;
      when_ b (fun () ->
          Surrogates.combine b ~high ~low:code;
          local_set b code;
          decrease b i ~by:1))

(* The list is built from its end, so the string is read backwards. *)
let to_list m ~nil ~cons =
  helper m (Printf.sprintf "to list %d %d" nil cons)
    [ Builder.Any ] [ Builder.Any ] (fun f b ->
      let i = local f Builder.I32
      and code = local f Builder.I32
      and high = local f Builder.I32 in
      let list = local f Builder.Any in
      local_get b 0;
      call b (string_length m);
      local_set b i;
      construct_fields b ~datatype:primitive_datatype ~tag:nil ~arity:0 ignore;
      local_set b list;
      until b
        (fun () ->
          local_get b i;
          i32_eqz b)
        (fun () ->
          decrease b i ~by:1;
          local_get b 0;
          local_get b i;
          call b (string_unit m);
          local_set b code;
          include_high_surrogate m b ~i ~code ~high;
          construct_fields b ~datatype:primitive_datatype ~tag:cons ~arity:2
            (fun () ->
              local_get b code;
              Builder.box_char b;
              local_get b list);
          local_set b list);
      local_get b list)

(* Run [body] with each character of the list in parameter 0 as the code point
   in local [code]. *)
let each_character b ~cons ~list ~code body =
  local_get b 0;
  local_set b list;
  until b
    (fun () ->
      local_get b list;
      Builder.data_tag b;
      i32_const b cons;
      Builder.i32_ne b)
    (fun () ->
      local_get b list;
      data_field b 0;
      Builder.unbox_char b;
      local_set b code;
      body ();
      local_get b list;
      data_field b 1;
      local_set b list)

(* One walk counts the units and another writes them. *)
let from_list m ~cons =
  helper m (Printf.sprintf "from list %d" cons) [ Builder.Any ] [ Builder.Any ]
    (fun f b ->
      let count = local f Builder.I32
      and code = local f Builder.I32
      and list = local f Builder.Any in
      let units = local f (Builder.Ref_null units_type) in
      let count_units () =
        local_get b count;
        i32_const b 1;
        Surrogates.needs_pair b code;
        Builder.i32_add b;
        Builder.i32_add b;
        local_set b count
      in
      let write_unit push =
        local_get b units;
        local_get b count;
        push b code;
        Builder.array_set b units_type;
        increase b count ~by:1
      in
      let write_units () =
        Surrogates.needs_pair b code;
        if_else b None
          (fun () ->
            write_unit Surrogates.high_of;
            write_unit Surrogates.low_of)
          (fun () -> write_unit local_get)
      in
      each_character b ~cons ~list ~code count_units;
      local_get b count;
      Builder.array_new_default b units_type;
      local_set b units;
      i32_const b 0;
      local_set b count;
      each_character b ~cons ~list ~code write_units;
      local_get b units;
      local_get b count;
      call b (Strings.string_of_units m))
