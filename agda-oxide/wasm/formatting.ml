let if_else, when_, until, increase, decrease =
  Control.(if_else, when_, until, increase, decrease)

let primitive_datatype = Builder.primitive_datatype
let units_type, table_type = Builder.(units_type, table_type)
let i32_const = Builder.i32_const
let local_get, local_set = Builder.(local_get, local_set)
let global_get = Builder.global_get
let call = Builder.call
let array_get = Builder.array_get
let return_ = Builder.return_
let i32_eqz, i32_eq, i32_lt_u = Builder.(i32_eqz, i32_eq, i32_lt_u)
let i32_gt_u = Builder.i32_gt_u
let i32_add, i32_sub, i32_and = Builder.(i32_add, i32_sub, i32_and)
let i32_or = Builder.i32_or
let local = Builder.local
let helper = Builder.helper
let construct_fields, data_field = Builder.(construct_fields, data_field)
let string_length, string_unit = Strings.(string_length, string_unit)
let buffer_reset, buffer_take = Strings.(buffer_reset, buffer_take)
let push_ascii = Strings.push_ascii

let control_names =
  [|
    "NUL";
    "SOH";
    "STX";
    "ETX";
    "EOT";
    "ENQ";
    "ACK";
    "a";
    "b";
    "t";
    "n";
    "v";
    "f";
    "r";
    "SO";
    "SI";
    "DLE";
    "DC1";
    "DC2";
    "DC3";
    "DC4";
    "NAK";
    "SYN";
    "ETB";
    "CAN";
    "EM";
    "SUB";
    "ESC";
    "FS";
    "GS";
    "RS";
    "US";
  |]

(* 33 offsets into the names that follow them. *)
let control_table =
  lazy
    (let offsets = Array.make 33 0 and text = Buffer.create 96 in
     Array.iteri
       (fun i name ->
         offsets.(i) <- 33 + Buffer.length text;
         Buffer.add_string text name)
       control_names;
     offsets.(32) <- 33 + Buffer.length text;
     Array.append offsets
       (Array.init (Buffer.length text) (fun i -> Char.code (Buffer.nth text i))))

(* Push Haskell's escape of a code point and answer 1, or push nothing and
   answer 0 when it shows as itself. *)
let escape m =
  helper m "escape" [ Builder.I32 ] [ Builder.I32 ] (fun f b ->
      let push = Strings.buffer_push m in
      let k = local f Builder.I32 and stop = local f Builder.I32 in
      let when_code n text =
        local_get b 0;
        i32_const b n;
        i32_eq b;
        when_ b (fun () ->
            push_ascii m b text;
            i32_const b 1;
            return_ b)
      in
      when_code 34 "\\\"";
      when_code 92 "\\\\";
      when_code 127 "\\DEL";
      local_get b 0;
      i32_const b 32;
      i32_lt_u b;
      when_ b (fun () ->
          i32_const b 92;
          call b push;
          let controls =
            Characters.table m "controls" (Lazy.force control_table)
          in
          global_get b controls;
          local_get b 0;
          array_get b table_type;
          local_set b k;
          global_get b controls;
          local_get b 0;
          i32_const b 1;
          i32_add b;
          array_get b table_type;
          local_set b stop;
          until b
            (fun () ->
              local_get b k;
              local_get b stop;
              Builder.i32_ge_u b)
            (fun () ->
              global_get b controls;
              local_get b k;
              array_get b table_type;
              call b push;
              increase b k ~by:1);
          i32_const b 1;
          return_ b);
      local_get b 0;
      i32_const b 127;
      i32_gt_u b;
      when_ b (fun () ->
          local_get b 0;
          Characters.char_property m b "isPrint";
          i32_eqz b;
          when_ b (fun () ->
              i32_const b 92;
              call b push;
              local_get b 0;
              Builder.i64_extend_i32_u b;
              call b (Strings.buffer_push_decimal m);
              i32_const b 1;
              return_ b));
      i32_const b 0)

let show_char m =
  helper m "show char" [ Builder.Any ] [ Builder.Any ] (fun f b ->
      let code = local f Builder.I32 in
      local_get b 0;
      Builder.unbox_char b;
      local_set b code;
      call b (buffer_reset m);
      push_ascii m b "'";
      local_get b code;
      call b (escape m);
      i32_eqz b;
      when_ b (fun () ->
          local_get b code;
          call b (Strings.buffer_push_code m));
      push_ascii m b "'";
      call b (buffer_take m))

let show_string m =
  helper m "show string" [ Builder.Any ] [ Builder.Any ] (fun f b ->
      let n = local f Builder.I32 and i = local f Builder.I32 in
      let code = local f Builder.I32
      and width = local f Builder.I32
      and next = local f Builder.I32 in
      local_get b 0;
      call b (string_length m);
      local_set b n;
      call b (buffer_reset m);
      push_ascii m b "\"";
      until b
        (fun () ->
          local_get b i;
          local_get b n;
          Builder.i32_ge_u b)
        (fun () ->
          Strings.decode m b ~string:0 ~index:i ~length:n ~code ~width;
          local_get b i;
          local_get b width;
          i32_add b;
          local_set b i;
          local_get b code;
          call b (escape m);
          if_else b None
            (fun () ->
              (* "\SO" before "H" and a numeric escape before a digit need "\&". *)
              local_get b i;
              local_get b n;
              i32_lt_u b;
              when_ b (fun () ->
                  local_get b 0;
                  local_get b i;
                  call b (string_unit m);
                  local_set b next;
                  local_get b code;
                  i32_const b 14;
                  i32_eq b;
                  local_get b next;
                  i32_const b 72;
                  i32_eq b;
                  i32_and b;
                  local_get b code;
                  i32_const b 127;
                  i32_gt_u b;
                  local_get b next;
                  i32_const b 48;
                  i32_sub b;
                  i32_const b 10;
                  i32_lt_u b;
                  i32_and b;
                  i32_or b;
                  when_ b (fun () -> push_ascii m b "\\&")))
            (fun () ->
              local_get b code;
              call b (Strings.buffer_push_code m)));
      push_ascii m b "\"";
      call b (buffer_take m))

let show_nat m =
  helper m "show nat" [ Builder.Any ] [ Builder.Any ] (fun _ b ->
      call b (buffer_reset m);
      local_get b 0;
      call b (Conversion.buffer_push_nat m);
      call b (buffer_take m))

(* [pos n] shows n and [negsuc n] shows -(n + 1). *)
let show_int m ~positive =
  helper m
    ("show int " ^ string_of_int positive)
    [ Builder.Any ] [ Builder.Any ]
    (fun f b ->
      let n = local f Builder.Any in
      call b (buffer_reset m);
      local_get b 0;
      data_field b 0;
      local_set b n;
      local_get b 0;
      Builder.data_tag b;
      i32_const b positive;
      Builder.i32_ne b;
      when_ b (fun () ->
          push_ascii m b "-";
          local_get b n;
          call b (Naturals.nat_suc m);
          local_set b n);
      local_get b n;
      call b (Conversion.buffer_push_nat m);
      call b (buffer_take m))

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
          return_ b);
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
          local_get b code;
          i32_const b 0xfc00;
          i32_and b;
          i32_const b 0xdc00;
          i32_eq b;
          local_get b i;
          i32_const b 0;
          i32_gt_u b;
          i32_and b;
          when_ b (fun () ->
              local_get b 0;
              local_get b i;
              i32_const b 1;
              i32_sub b;
              call b (string_unit m);
              Builder.local_tee b high;
              i32_const b 0xfc00;
              i32_and b;
              i32_const b 0xd800;
              i32_eq b;
              when_ b (fun () ->
                  local_get b high;
                  i32_const b 0xd800;
                  i32_sub b;
                  i32_const b 10;
                  Builder.i32_shl b;
                  local_get b code;
                  i32_const b 0xdc00;
                  i32_sub b;
                  i32_add b;
                  i32_const b 0x10000;
                  i32_add b;
                  local_set b code;
                  decrease b i ~by:1));
          construct_fields b ~datatype:primitive_datatype ~tag:cons ~arity:2
            (fun () ->
              local_get b code;
              Builder.box_char b;
              local_get b list);
          local_set b list);
      local_get b list)

let from_list m ~cons =
  helper m (Printf.sprintf "from list %d" cons) [ Builder.Any ] [ Builder.Any ]
    (fun f b ->
      let n = local f Builder.I32
      and code = local f Builder.I32
      and list = local f Builder.Any in
      let units = local f (Builder.Ref_null units_type) in
      let walk each =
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
            each ();
            local_get b list;
            data_field b 1;
            local_set b list)
      in
      walk (fun () ->
          local_get b n;
          i32_const b 1;
          local_get b code;
          i32_const b 0xffff;
          i32_gt_u b;
          i32_add b;
          i32_add b;
          local_set b n);
      local_get b n;
      Builder.array_new_default b units_type;
      local_set b units;
      i32_const b 0;
      local_set b n;
      let set value =
        local_get b units;
        local_get b n;
        value ();
        Builder.array_set b units_type;
        increase b n ~by:1
      in
      walk (fun () ->
          local_get b code;
          i32_const b 0xffff;
          i32_gt_u b;
          if_else b None
            (fun () ->
              set (fun () ->
                  local_get b code;
                  i32_const b 0x10000;
                  i32_sub b;
                  i32_const b 10;
                  Builder.i32_shr_u b;
                  i32_const b 0xd800;
                  i32_or b);
              set (fun () ->
                  local_get b code;
                  i32_const b 0x3ff;
                  i32_and b;
                  i32_const b 0xdc00;
                  i32_or b))
            (fun () -> set (fun () -> local_get b code)));
      local_get b units;
      local_get b n;
      call b (Strings.string_of_units m))
