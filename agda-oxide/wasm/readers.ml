let data_type, big_type = Builder.(data_type, big_type)
let export = Builder.export
let i31_heap = Builder.i31_heap
let i32_const = Builder.i32_const
let local_get = Builder.local_get
let cast = Builder.cast
let struct_get = Builder.struct_get
let if_ = Builder.if_
let else_, end_ = Builder.(else_, end_)

(* {1 Readers for the host} *)

let readers m ~strings =
  let reader name params results body =
    let index = Builder.reserve m params results in
    let f = Builder.new_fn params in
    body f.code;
    Builder.define m index (Builder.finish f);
    export m name 0x00 index
  in
  (* 0 natural below 2⁶³, 1 Boolean, 2 constructor, 3 erased, 4 character,
     5 string, 6 float, 7 word, 8 closure, 9 natural of 2⁶³ or more. *)
  reader "__kind" [ Builder.Any ] [ Builder.I32 ] (fun b ->
      local_get b 0;
      Builder.byte b 0xd1;
      if_ b (Some Builder.I32);
      i32_const b 3;
      else_ b;
      let tests =
        [
          (Builder.nat_type, fun () -> i32_const b 0);
          ( i31_heap,
            fun () ->
              local_get b 0;
              cast b i31_heap;
              Builder.i31_get_u b;
              i32_const b Builder.char_mark;
              Builder.i32_and b;
              if_ b (Some Builder.I32);
              i32_const b 4;
              else_ b;
              (* A small natural is n + 2. *)
              i32_const b 0;
              i32_const b 1;
              local_get b 0;
              cast b i31_heap;
              Builder.i31_get_u b;
              i32_const b 2;
              Builder.i32_ge_u b;
              Builder.select b;
              end_ b );
          (big_type, fun () -> i32_const b 9);
          (data_type, fun () -> i32_const b 2);
          (Builder.float_type, fun () -> i32_const b 6);
          (Builder.word_type, fun () -> i32_const b 7);
          (Builder.closure_type, fun () -> i32_const b 8);
        ]
      in
      List.iter
        (fun (heap, answer) ->
          local_get b 0;
          Builder.test b heap;
          if_ b (Some Builder.I32);
          answer ();
          else_ b)
        tests;
      i32_const b 5;
      List.iter (fun _ -> end_ b) tests;
      end_ b);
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
    export m "__string_length" 0x00 (Strings.string_length m);
    export m "__string_unit" 0x00 (Strings.string_unit m);
    export m "__nat_digits" 0x00 (Formatting.show_nat m))
