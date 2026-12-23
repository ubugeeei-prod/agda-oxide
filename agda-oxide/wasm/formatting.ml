module UnitBuffer = Unit_buffer

let if_else, when_ = Control.(if_else, when_)
let until, increase = Control.(until, increase)
let table_type = Builder.table_type
let i32_const = Builder.i32_const
let local_get, local_set = Builder.(local_get, local_set)
let global_get = Builder.global_get
let call = Builder.call
let array_get = Builder.array_get
let return_ = Builder.return_
let i32_eqz, i32_eq = Builder.(i32_eqz, i32_eq)
let i32_lt_u, i32_gt_u = Builder.(i32_lt_u, i32_gt_u)
let i32_add, i32_sub, i32_and = Builder.(i32_add, i32_sub, i32_and)
let local = Builder.local
let helper = Builder.helper
let push_ascii = UnitBuffer.push_ascii

(* {1 Escapes} *)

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

(* Push the name of the control character in parameter 0: the characters of
   the table from its offset to the next one's. *)
let push_control_name m b ~from ~stop =
  let controls = Characters.table m "controls" (Lazy.force control_table) in
  global_get b controls;
  local_get b 0;
  array_get b table_type;
  local_set b from;
  global_get b controls;
  local_get b 0;
  i32_const b 1;
  i32_add b;
  array_get b table_type;
  local_set b stop;
  until b
    (fun () ->
      local_get b from;
      local_get b stop;
      Builder.i32_ge_u b)
    (fun () ->
      global_get b controls;
      local_get b from;
      array_get b table_type;
      call b (UnitBuffer.push m);
      increase b from ~by:1)

(* Push Haskell's escape of a code point and answer 1, or push nothing and
   answer 0 when it shows as itself. *)
let escape m =
  helper m "escape" [ Builder.I32 ] [ Builder.I32 ] (fun f b ->
      let push = UnitBuffer.push m in
      let from = local f Builder.I32 and stop = local f Builder.I32 in
      let escaped push_escape =
        when_ b (fun () ->
            push_escape ();
            i32_const b 1;
            return_ b)
      in
      let push_backslash () =
        i32_const b (Char.code '\\');
        call b push
      in
      let when_code code text =
        local_get b 0;
        i32_const b code;
        i32_eq b;
        escaped (fun () -> push_ascii m b text)
      in
      when_code (Char.code '"') "\\\"";
      when_code (Char.code '\\') "\\\\";
      when_code 127 "\\DEL";
      local_get b 0;
      i32_const b 32;
      i32_lt_u b;
      escaped (fun () ->
          push_backslash ();
          push_control_name m b ~from ~stop);
      local_get b 0;
      i32_const b 127;
      i32_gt_u b;
      when_ b (fun () ->
          local_get b 0;
          Characters.char_property m b "isPrint";
          i32_eqz b;
          escaped (fun () ->
              push_backslash ();
              local_get b 0;
              Builder.i64_extend_i32_u b;
              call b (UnitBuffer.push_decimal m)));
      i32_const b 0)

(* {1 Shown values} *)

let show_char m =
  helper m "show char" [ Builder.Any ] [ Builder.Any ] (fun f b ->
      let code = local f Builder.I32 in
      local_get b 0;
      Builder.unbox_char b;
      local_set b code;
      call b (UnitBuffer.reset m);
      push_ascii m b "'";
      local_get b code;
      call b (escape m);
      i32_eqz b;
      when_ b (fun () ->
          local_get b code;
          call b (UnitBuffer.push_code m));
      push_ascii m b "'";
      call b (UnitBuffer.take m))

(* Whether "\&" must part the escape of [code] from the unit [next]: "\SO"
   from "H", or a numeric escape from a digit. *)
let needs_separator b ~code ~next =
  local_get b code;
  i32_const b 14;
  i32_eq b;
  local_get b next;
  i32_const b (Char.code 'H');
  i32_eq b;
  i32_and b;
  local_get b code;
  i32_const b 127;
  i32_gt_u b;
  local_get b next;
  i32_const b (Char.code '0');
  i32_sub b;
  i32_const b 10;
  i32_lt_u b;
  i32_and b;
  Builder.i32_or b

let show_string m =
  helper m "show string" [ Builder.Any ] [ Builder.Any ] (fun f b ->
      let length = local f Builder.I32 and i = local f Builder.I32 in
      let code = local f Builder.I32
      and width = local f Builder.I32
      and next = local f Builder.I32 in
      let separate_from_next () =
        local_get b i;
        local_get b length;
        i32_lt_u b;
        when_ b (fun () ->
            local_get b 0;
            local_get b i;
            call b (Strings.string_unit m);
            local_set b next;
            needs_separator b ~code ~next;
            when_ b (fun () -> push_ascii m b "\\&"))
      in
      local_get b 0;
      call b (Strings.string_length m);
      local_set b length;
      call b (UnitBuffer.reset m);
      push_ascii m b "\"";
      until b
        (fun () ->
          local_get b i;
          local_get b length;
          Builder.i32_ge_u b)
        (fun () ->
          Strings.decode m b ~string:0 ~index:i ~length ~code ~width;
          local_get b i;
          local_get b width;
          i32_add b;
          local_set b i;
          local_get b code;
          call b (escape m);
          if_else b None separate_from_next (fun () ->
              local_get b code;
              call b (UnitBuffer.push_code m)));
      push_ascii m b "\"";
      call b (UnitBuffer.take m))

let show_nat m =
  helper m "show nat" [ Builder.Any ] [ Builder.Any ] (fun _ b ->
      call b (UnitBuffer.reset m);
      local_get b 0;
      call b (Conversion.buffer_push_nat m);
      call b (UnitBuffer.take m))

(* [pos n] shows n and [negsuc n] shows -(n + 1). *)
let show_int m ~positive =
  helper m
    ("show int " ^ string_of_int positive)
    [ Builder.Any ] [ Builder.Any ]
    (fun f b ->
      let n = local f Builder.Any in
      call b (UnitBuffer.reset m);
      local_get b 0;
      Builder.data_field b 0;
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
      call b (UnitBuffer.take m))
