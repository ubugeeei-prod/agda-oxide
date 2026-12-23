let if_else, when_ = Control.(if_else, when_)
let until, increase = Control.(until, increase)
let units_type = Builder.units_type
let i32_const = Builder.i32_const
let local_get, local_set = Builder.(local_get, local_set)
let local_tee = Builder.local_tee
let call, cast = Builder.(call, cast)
let array_new_default, array_get_u = Builder.(array_new_default, array_get_u)
let array_len = Builder.array_len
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

let js (m : Builder.module_) field =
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

(* A copy of [length] units of [source] from [offset], in a new array that is
   left on the stack and in local [into]. *)
let copy_units b ~source ~offset ~length ~into =
  length ();
  array_new_default b units_type;
  local_tee b into;
  i32_const b 0;
  source ();
  offset ();
  length ();
  array_copy b units_type;
  local_get b into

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
            ~into:copy)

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
            ~into:copy)

let append_owned m f b =
  let left = local f Builder.I32 and right = local f Builder.I32 in
  let result = local f (Builder.Ref_null units_type) in
  let length = string_length m in
  (* An empty operand gives the other one. *)
  let measure operand ~into ~other =
    local_get b operand;
    call b length;
    local_tee b into;
    i32_eqz b;
    when_ b (fun () ->
        local_get b other;
        return_ b)
  in
  let copy_from operand size =
    local_get b operand;
    cast b units_type;
    i32_const b 0;
    local_get b size;
    array_copy b units_type
  in
  measure 0 ~into:left ~other:1;
  measure 1 ~into:right ~other:0;
  local_get b left;
  local_get b right;
  i32_add b;
  array_new_default b units_type;
  local_tee b result;
  i32_const b 0;
  copy_from 0 left;
  local_get b result;
  local_get b left;
  copy_from 1 right;
  local_get b result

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
      | Builder.Owned_strings -> append_owned m f b)

let equal_owned f b =
  let n = local f Builder.I32 and i = local f Builder.I32 in
  let x = local f (Builder.Ref_null units_type)
  and y = local f (Builder.Ref_null units_type) in
  let load_units operand ~into =
    local_get b operand;
    cast b units_type;
    local_tee b into
  in
  let unit_at string =
    local_get b string;
    local_get b i;
    array_get_u b units_type
  in
  let unequal_when_different () =
    Builder.i32_ne b;
    when_ b (fun () ->
        i32_const b 0;
        return_ b)
  in
  load_units 0 ~into:x;
  array_len b;
  local_tee b n;
  load_units 1 ~into:y;
  array_len b;
  unequal_when_different ();
  until b
    (fun () ->
      local_get b i;
      local_get b n;
      Builder.i32_ge_u b)
    (fun () ->
      unit_at x;
      unit_at y;
      unequal_when_different ();
      increase b i ~by:1);
  i32_const b 1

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
      | Builder.Owned_strings -> equal_owned f b)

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
  Surrogates.is_high b;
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
      Surrogates.is_low b;
      if_else b None
        (fun () ->
          Surrogates.combine b ~high:code ~low;
          local_set b code;
          i32_const b 2;
          local_set b width)
        (fun () ->
          i32_const b 1;
          local_set b width))
