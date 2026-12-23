let data_type, big_type = Builder.(data_type, big_type)
let export = Builder.export
let i31_heap = Builder.i31_heap
let i32_const = Builder.i32_const
let local_get = Builder.local_get
let cast = Builder.cast
let struct_get = Builder.struct_get

(* {1 Readers for the host} *)

(* 0 natural below 2⁶³, 1 Boolean, 2 constructor, 3 erased, 4 character,
   5 string, 6 float, 7 word, 8 closure, 9 natural of 2⁶³ or more. *)
let host_kind b =
  let choose = Control.if_else b (Some Builder.I32) in
  let kind n () = i32_const b n in
  let payload () =
    local_get b 0;
    cast b i31_heap;
    Builder.i31_get_u b
  in
  let immediate () =
    payload ();
    i32_const b Builder.char_mark;
    Builder.i32_and b;
    choose (kind 4) (fun () ->
        (* A small natural is n + 2. *)
        i32_const b 0;
        i32_const b 1;
        payload ();
        i32_const b 2;
        Builder.i32_ge_u b;
        Builder.select b)
  in
  let rec first_match = function
    | [] -> kind 5 ()
    | (heap, answer) :: rest ->
        local_get b 0;
        Builder.test b heap;
        choose answer (fun () -> first_match rest)
  in
  local_get b 0;
  Builder.ref_is_null b;
  choose (kind 3) (fun () ->
      first_match
        [
          (Builder.nat_type, kind 0);
          (i31_heap, immediate);
          (big_type, kind 9);
          (data_type, kind 2);
          (Builder.float_type, kind 6);
          (Builder.word_type, kind 7);
          (Builder.closure_type, kind 8);
        ])

let readers m ~strings =
  let reader name params results body =
    let index = Builder.reserve m params results in
    let f = Builder.new_fn params in
    body f.code;
    Builder.define m index (Builder.finish f);
    export m name index
  in
  reader "__kind" [ Builder.Any ] [ Builder.I32 ] host_kind;
  reader "__nat" [ Builder.Any ] [ Builder.I64 ] (fun b ->
      local_get b 0;
      Builder.call b (Naturals.nat_to_host m));
  (* A natural of kind 9 as its limbs, least significant first. *)
  reader "__nat_limbs" [ Builder.Any ] [ Builder.I32 ] (fun b ->
      local_get b 0;
      cast b big_type;
      struct_get b big_type 0;
      Builder.array_len b);
  reader "__nat_limb" [ Builder.Any; Builder.I32 ] [ Builder.I32 ] (fun b ->
      local_get b 0;
      cast b big_type;
      struct_get b big_type 0;
      local_get b 1;
      Builder.array_get b Builder.limbs_type);
  reader "__bool" [ Builder.Any ] [ Builder.I32 ] (fun b ->
      local_get b 0;
      Builder.i32_of_bool b);
  reader "__char" [ Builder.Any ] [ Builder.I32 ] (fun b ->
      local_get b 0;
      Builder.unbox_char b);
  reader "__float" [ Builder.Any ] [ Builder.F64 ] (fun b ->
      local_get b 0;
      Builder.unbox_float b);
  reader "__word" [ Builder.Any ] [ Builder.I64 ] (fun b ->
      local_get b 0;
      Builder.unbox_word b);
  reader "__datatype" [ Builder.Any ] [ Builder.I32 ] (fun b ->
      local_get b 0;
      cast b data_type;
      struct_get b data_type 0);
  reader "__tag" [ Builder.Any ] [ Builder.I32 ] (fun b ->
      local_get b 0;
      Builder.data_tag b);
  reader "__size" [ Builder.Any ] [ Builder.I32 ] (fun b ->
      local_get b 0;
      cast b data_type;
      struct_get b data_type 2;
      Builder.array_len b);
  reader "__field" [ Builder.Any; Builder.I32 ] [ Builder.Any ] (fun b ->
      local_get b 0;
      cast b data_type;
      struct_get b data_type 2;
      local_get b 1;
      Builder.array_get b Builder.fields_type);
  if strings then (
    export m "__string_length" (Strings.string_length m);
    export m "__string_unit" (Strings.string_unit m);
    export m "__nat_digits" (Formatting.show_nat m))
