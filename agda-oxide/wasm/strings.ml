let if_else, when_, until, repeat_while, increase, decrease =
  Control.(if_else, when_, until, repeat_while, increase, decrease)

let units_type = Builder.units_type
let i32_const, i64_const = Builder.(i32_const, i64_const)
let local_get, local_set = Builder.(local_get, local_set)
let local_tee = Builder.local_tee
let global_get, global_set = Builder.(global_get, global_set)
let call, cast = Builder.(call, cast)
let array_new_default, array_get_u = Builder.(array_new_default, array_get_u)
let array_set, array_len = Builder.(array_set, array_len)
let array_copy, any_of_extern = Builder.(array_copy, any_of_extern)
let extern_of_any = Builder.extern_of_any
let return_ = Builder.return_
let i32_eqz, i32_eq = Builder.(i32_eqz, i32_eq)
let i32_add, i32_sub, i32_and = Builder.(i32_add, i32_sub, i32_and)
let local = Builder.local
let helper = Builder.helper

(* {1 Strings}

   Under [Js_strings] a string is a JavaScript string reached through
   [any.convert_extern] and handled by the [wasm:js-string] builtins; under
   [Owned_strings] it is an [(array (mut i16))] of UTF-16 code units that no
   code mutates after it is built. Both are UTF-16, so everything else below
   is written once over five operations: length, code unit, concatenation,
   slice and conversion from a fresh array of code units. *)

let builtin (m : Builder.module_) field =
  match Hashtbl.find_opt m.helpers ("wasm:js-string " ^ field) with
  | Some index -> index
  | None -> invalid_arg ("Wasm_emit: builtin not imported: " ^ field)

let js_builtins =
  [
    ("length", [ Builder.Extern ], [ Builder.I32 ]);
    ("charCodeAt", [ Builder.Extern; Builder.I32 ], [ Builder.I32 ]);
    ("concat", [ Builder.Extern; Builder.Extern ], [ Builder.Ref_extern ]);
    ( "substring",
      [ Builder.Extern; Builder.I32; Builder.I32 ],
      [ Builder.Ref_extern ] );
    ("equals", [ Builder.Extern; Builder.Extern ], [ Builder.I32 ]);
    ( "fromCharCodeArray",
      [ Builder.Ref_null units_type; Builder.I32; Builder.I32 ],
      [ Builder.Ref_extern ] );
  ]

let import_builtins m =
  List.iter
    (fun (field, params, results) ->
      let index =
        Builder.import_function m ~module_name:"wasm:js-string" ~field params
          results
      in
      Hashtbl.replace m.helpers ("wasm:js-string " ^ field) index)
    js_builtins

let js m field = builtin m field

let string_length m =
  helper m "string length" [ Builder.Any ] [ Builder.I32 ] (fun _ b ->
      local_get b 0;
      match m.strings with
      | Builder.Js_strings ->
          extern_of_any b;
          call b (js m "length")
      | Builder.Owned_strings ->
          cast b units_type;
          array_len b)

let string_unit m =
  helper m "string unit" [ Builder.Any; Builder.I32 ] [ Builder.I32 ]
    (fun _ b ->
      local_get b 0;
      match m.strings with
      | Builder.Js_strings ->
          extern_of_any b;
          local_get b 1;
          call b (js m "charCodeAt")
      | Builder.Owned_strings ->
          cast b units_type;
          local_get b 1;
          array_get_u b units_type)

(* A copy of [length] units of [source] from [offset] in a new array. *)
let copy_units b ~source ~offset ~length ~into =
  length ();
  array_new_default b units_type;
  local_tee b into;
  i32_const b 0;
  source ();
  offset ();
  length ();
  array_copy b units_type

let string_slice m =
  helper m "string slice" [ Builder.Any; Builder.I32; Builder.I32 ]
    [ Builder.Any ] (fun f b ->
      match m.strings with
      | Builder.Js_strings ->
          local_get b 0;
          extern_of_any b;
          local_get b 1;
          local_get b 2;
          call b (js m "substring");
          any_of_extern b
      | Builder.Owned_strings ->
          let copy = local f (Builder.Ref_null units_type) in
          local_get b 1;
          i32_eqz b;
          local_get b 2;
          local_get b 0;
          call b (string_length m);
          i32_eq b;
          i32_and b;
          when_ b (fun () ->
              local_get b 0;
              return_ b);
          copy_units b
            ~source:(fun () ->
              local_get b 0;
              cast b units_type)
            ~offset:(fun () -> local_get b 1)
            ~length:(fun () ->
              local_get b 2;
              local_get b 1;
              i32_sub b)
            ~into:copy;
          local_get b copy)

(* A string of the first [n] units of a fresh array, which the caller no
   longer changes. *)
let string_of_units m =
  helper m "string of units" [ Builder.Ref_null units_type; Builder.I32 ]
    [ Builder.Any ] (fun f b ->
      match m.strings with
      | Builder.Js_strings ->
          local_get b 0;
          i32_const b 0;
          local_get b 1;
          call b (js m "fromCharCodeArray");
          any_of_extern b
      | Builder.Owned_strings ->
          let copy = local f (Builder.Ref_null units_type) in
          local_get b 1;
          local_get b 0;
          array_len b;
          i32_eq b;
          when_ b (fun () ->
              local_get b 0;
              return_ b);
          copy_units b
            ~source:(fun () -> local_get b 0)
            ~offset:(fun () -> i32_const b 0)
            ~length:(fun () -> local_get b 1)
            ~into:copy;
          local_get b copy)

let string_append m =
  helper m "string append" [ Builder.Any; Builder.Any ] [ Builder.Any ]
    (fun f b ->
      match m.strings with
      | Builder.Js_strings ->
          local_get b 0;
          extern_of_any b;
          local_get b 1;
          extern_of_any b;
          call b (js m "concat");
          any_of_extern b
      | Builder.Owned_strings ->
          let left = local f Builder.I32 and right = local f Builder.I32 in
          let result = local f (Builder.Ref_null units_type) in
          let length = string_length m in
          local_get b 0;
          call b length;
          local_tee b left;
          i32_eqz b;
          when_ b (fun () ->
              local_get b 1;
              return_ b);
          local_get b 1;
          call b length;
          local_tee b right;
          i32_eqz b;
          when_ b (fun () ->
              local_get b 0;
              return_ b);
          local_get b left;
          local_get b right;
          i32_add b;
          array_new_default b units_type;
          local_tee b result;
          i32_const b 0;
          local_get b 0;
          cast b units_type;
          i32_const b 0;
          local_get b left;
          array_copy b units_type;
          local_get b result;
          local_get b left;
          local_get b 1;
          cast b units_type;
          i32_const b 0;
          local_get b right;
          array_copy b units_type;
          local_get b result)

let string_equal m =
  helper m "string equal" [ Builder.Any; Builder.Any ] [ Builder.I32 ]
    (fun f b ->
      match m.strings with
      | Builder.Js_strings ->
          local_get b 0;
          extern_of_any b;
          local_get b 1;
          extern_of_any b;
          call b (js m "equals")
      | Builder.Owned_strings ->
          let n = local f Builder.I32 and i = local f Builder.I32 in
          let x = local f (Builder.Ref_null units_type)
          and y = local f (Builder.Ref_null units_type) in
          local_get b 0;
          cast b units_type;
          local_tee b x;
          array_len b;
          local_tee b n;
          local_get b 1;
          cast b units_type;
          local_tee b y;
          array_len b;
          Builder.i32_ne b;
          when_ b (fun () ->
              i32_const b 0;
              return_ b);
          until b
            (fun () ->
              local_get b i;
              local_get b n;
              Builder.i32_ge_u b)
            (fun () ->
              local_get b x;
              local_get b i;
              array_get_u b units_type;
              local_get b y;
              local_get b i;
              array_get_u b units_type;
              Builder.i32_ne b;
              when_ b (fun () ->
                  i32_const b 0;
                  return_ b);
              increase b i ~by:1);
          i32_const b 1)

(* The code point at [index] of a string and its width in units, which
   [decode] leaves in the two locals. A high surrogate followed by a low one
   is one code point. *)
let decode m b ~string ~index ~length ~code ~width =
  local_get b string;
  local_get b index;
  call b (string_unit m);
  local_set b code;
  i32_const b 1;
  local_set b width;
  local_get b code;
  i32_const b 0xfc00;
  i32_and b;
  i32_const b 0xd800;
  i32_eq b;
  local_get b index;
  i32_const b 1;
  i32_add b;
  local_get b length;
  Builder.i32_lt_u b;
  i32_and b;
  when_ b (fun () ->
      let low = width in
      local_get b string;
      local_get b index;
      i32_const b 1;
      i32_add b;
      call b (string_unit m);
      local_set b low;
      local_get b low;
      i32_const b 0xfc00;
      i32_and b;
      i32_const b 0xdc00;
      i32_eq b;
      if_else b None
        (fun () ->
          local_get b code;
          i32_const b 0xd800;
          i32_sub b;
          i32_const b 10;
          Builder.i32_shl b;
          local_get b low;
          i32_const b 0xdc00;
          i32_sub b;
          i32_add b;
          i32_const b 0x10000;
          i32_add b;
          local_set b code;
          i32_const b 2;
          local_set b width)
        (fun () ->
          i32_const b 1;
          local_set b width))

(* {2 A growable buffer of code units}

   [show] and its relatives write into one module-wide array. They call no
   compiled code while they write, so the buffer is never shared. *)

let buffer_global m =
  Builder.named_global m "buffer" (Builder.Ref_null units_type) (fun b ->
      Builder.ref_null b units_type)

let buffer_length m =
  Builder.named_global m "buffer length" Builder.I32 (fun b -> i32_const b 0)

let buffer_reset m =
  helper m "buffer reset" [] [] (fun _ b ->
      let buffer = buffer_global m and length = buffer_length m in
      global_get b buffer;
      Builder.ref_is_null b;
      when_ b (fun () ->
          i32_const b 64;
          array_new_default b units_type;
          global_set b buffer);
      i32_const b 0;
      global_set b length)

let buffer_push m =
  helper m "buffer push" [ Builder.I32 ] [] (fun f b ->
      let buffer = buffer_global m and length = buffer_length m in
      let grown = local f (Builder.Ref_null units_type) in
      global_get b length;
      global_get b buffer;
      array_len b;
      Builder.i32_ge_u b;
      when_ b (fun () ->
          global_get b length;
          i32_const b 2;
          Builder.i32_mul b;
          array_new_default b units_type;
          local_tee b grown;
          i32_const b 0;
          global_get b buffer;
          i32_const b 0;
          global_get b length;
          array_copy b units_type;
          local_get b grown;
          global_set b buffer);
      global_get b buffer;
      global_get b length;
      local_get b 0;
      array_set b units_type;
      global_get b length;
      i32_const b 1;
      i32_add b;
      global_set b length)

let buffer_push_code m =
  helper m "buffer push code" [ Builder.I32 ] [] (fun _ b ->
      let push = buffer_push m in
      local_get b 0;
      i32_const b 0xffff;
      Builder.i32_gt_u b;
      if_else b None
        (fun () ->
          local_get b 0;
          i32_const b 0x10000;
          i32_sub b;
          i32_const b 10;
          Builder.i32_shr_u b;
          i32_const b 0xd800;
          Builder.i32_or b;
          call b push;
          local_get b 0;
          i32_const b 0x3ff;
          i32_and b;
          i32_const b 0xdc00;
          Builder.i32_or b;
          call b push)
        (fun () ->
          local_get b 0;
          call b push))

let buffer_take m =
  helper m "buffer take" [] [ Builder.Any ] (fun f b ->
      let buffer = buffer_global m and length = buffer_length m in
      match m.strings with
      | Builder.Js_strings ->
          global_get b buffer;
          i32_const b 0;
          global_get b length;
          call b (js m "fromCharCodeArray");
          any_of_extern b
      | Builder.Owned_strings ->
          let copy = local f (Builder.Ref_null units_type) in
          copy_units b
            ~source:(fun () -> global_get b buffer)
            ~offset:(fun () -> i32_const b 0)
            ~length:(fun () -> global_get b length)
            ~into:copy;
          local_get b copy)

(* Reverse the units of the buffer from [start] to its end. *)
let buffer_reverse m =
  helper m "buffer reverse" [ Builder.I32 ] [] (fun f b ->
      let buffer = buffer_global m and length = buffer_length m in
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
          global_get b buffer;
          local_get b i;
          array_get_u b units_type;
          local_set b t;
          global_get b buffer;
          local_get b i;
          global_get b buffer;
          local_get b j;
          array_get_u b units_type;
          array_set b units_type;
          global_get b buffer;
          local_get b j;
          local_get b t;
          array_set b units_type;
          increase b i ~by:1;
          decrease b j ~by:1))

(* The decimal digits of an unsigned [i64]. *)
let buffer_push_decimal m =
  helper m "buffer push decimal" [ Builder.I64 ] [] (fun f b ->
      let start = local f Builder.I32 in
      global_get b (buffer_length m);
      local_set b start;
      repeat_while b (fun () ->
          local_get b 0;
          i64_const b 10L;
          Builder.i64_rem_u b;
          Builder.i32_wrap_i64 b;
          i32_const b 48;
          i32_add b;
          call b (buffer_push m);
          local_get b 0;
          i64_const b 10L;
          Builder.i64_div_u b;
          local_tee b 0;
          i64_const b 0L;
          Builder.i64_ne b);
      local_get b start;
      call b (buffer_reverse m))

let push_ascii m b text =
  String.iter
    (fun c ->
      i32_const b (Char.code c);
      call b (buffer_push m))
    text
