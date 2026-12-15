let table_type = Builder.table_type
let i32_const = Builder.i32_const
let local_get, local_set = Builder.(local_get, local_set)
let call = Builder.call
let array_get = Builder.array_get
let if_ = Builder.if_
let br = Builder.br
let end_ = Builder.end_
let i32_lt_u = Builder.i32_lt_u
let i32_add, i32_sub, i32_shl = Builder.(i32_add, i32_sub, i32_shl)
let local = Builder.local
let helper = Builder.helper

(* {2 Tables}

   Unicode tables and the names of control characters are [(array i32)]
   globals that the start function fills from passive data segments. *)

let table (m : Builder.module_) key values =
  match Hashtbl.find_opt m.named_globals key with
  | Some index -> index
  | None ->
      let index =
        Builder.named_global m key (Builder.Ref_null table_type) (fun b ->
            Builder.ref_null b table_type)
      in
      let bytes = Buffer.create (4 * Array.length values) in
      Array.iter (fun v -> Buffer.add_int32_le bytes (Int32.of_int v)) values;
      let segment = Builder.passive m (Buffer.contents bytes) in
      i32_const m.start 0;
      i32_const m.start (Array.length values);
      Builder.gc m.start 0x09 (* array.new_data *);
      Builder.unsigned m.start table_type;
      Builder.unsigned m.start segment;
      Builder.global_set m.start index;
      index

let ranges predicate =
  let out = ref [] and start = ref (-1) in
  for n = 0 to 0x10ffff do
    if predicate n then (if !start < 0 then start := n)
    else if !start >= 0 then (
      out := (n - 1) :: !start :: !out;
      start := -1)
  done;
  if !start >= 0 then out := 0x10ffff :: !start :: !out;
  Array.of_list (List.rev !out)

let pairs mapping =
  let out = ref [] in
  for n = 0 to 0x10ffff do
    let m = mapping n in
    if m <> n then out := m :: n :: !out
  done;
  Array.of_list (List.rev !out)

let unicode_tables =
  lazy
    [
      ("isLower", ranges Unicode.is_lower);
      ("isAlpha", ranges Unicode.is_alpha);
      ("isPrint", ranges Unicode.is_print);
      ("isSpace", ranges Unicode.is_space);
      ("toUpper", pairs Unicode.to_upper);
      ("toLower", pairs Unicode.to_lower);
    ]

let unicode_table m key =
  table m key (List.assoc key (Lazy.force unicode_tables))

(* Whether a code point lies in one of the sorted ranges of a table. *)
let in_ranges m key =
  helper m ("in ranges " ^ key) [ Builder.I32 ] [ Builder.I32 ] (fun f b ->
      let t = local f (Builder.Ref_null table_type) in
      let lo = local f Builder.I32
      and hi = local f Builder.I32
      and mid = local f Builder.I32 in
      Builder.global_get b (unicode_table m key);
      Builder.local_tee b t;
      Builder.array_len b;
      i32_const b 1;
      Builder.i32_shr_u b;
      i32_const b 1;
      i32_sub b;
      local_set b hi;
      let entry offset =
        local_get b t;
        local_get b mid;
        i32_const b 1;
        i32_shl b;
        if offset > 0 then (
          i32_const b offset;
          i32_add b);
        array_get b table_type
      in
      Builder.block b;
      Builder.loop b;
      local_get b lo;
      local_get b hi;
      Builder.i32_gt_s b;
      Builder.br_if b 1;
      local_get b lo;
      local_get b hi;
      i32_add b;
      i32_const b 1;
      Builder.i32_shr_s b;
      local_set b mid;
      local_get b 0;
      entry 0;
      i32_lt_u b;
      if_ b None;
      local_get b mid;
      i32_const b 1;
      i32_sub b;
      local_set b hi;
      br b 1;
      end_ b;
      local_get b 0;
      entry 1;
      Builder.i32_gt_u b;
      if_ b None;
      local_get b mid;
      i32_const b 1;
      i32_add b;
      local_set b lo;
      br b 1;
      end_ b;
      i32_const b 1;
      Builder.return_ b;
      end_ b;
      end_ b;
      i32_const b 0)

(* A simple case mapping: the code point's pair in a sorted table, or the
   code point itself. *)
let mapped m key =
  helper m ("mapped " ^ key) [ Builder.I32 ] [ Builder.I32 ] (fun f b ->
      let t = local f (Builder.Ref_null table_type) in
      let lo = local f Builder.I32
      and hi = local f Builder.I32
      and mid = local f Builder.I32 in
      let key_at = local f Builder.I32 in
      Builder.global_get b (unicode_table m key);
      Builder.local_tee b t;
      Builder.array_len b;
      i32_const b 1;
      Builder.i32_shr_u b;
      i32_const b 1;
      i32_sub b;
      local_set b hi;
      Builder.block b;
      Builder.loop b;
      local_get b lo;
      local_get b hi;
      Builder.i32_gt_s b;
      Builder.br_if b 1;
      local_get b lo;
      local_get b hi;
      i32_add b;
      i32_const b 1;
      Builder.i32_shr_s b;
      local_set b mid;
      local_get b t;
      local_get b mid;
      i32_const b 1;
      i32_shl b;
      array_get b table_type;
      local_set b key_at;
      local_get b 0;
      local_get b key_at;
      i32_lt_u b;
      if_ b None;
      local_get b mid;
      i32_const b 1;
      i32_sub b;
      local_set b hi;
      br b 1;
      end_ b;
      local_get b 0;
      local_get b key_at;
      Builder.i32_gt_u b;
      if_ b None;
      local_get b mid;
      i32_const b 1;
      i32_add b;
      local_set b lo;
      br b 1;
      end_ b;
      local_get b t;
      local_get b mid;
      i32_const b 1;
      i32_shl b;
      i32_const b 1;
      i32_add b;
      array_get b table_type;
      Builder.return_ b;
      end_ b;
      end_ b;
      local_get b 0)

let char_property m b name =
  (* The code point is on the stack; leave an i32 Boolean. *)
  let in_range low count =
    if low <> 0 then (
      i32_const b low;
      i32_sub b);
    i32_const b count;
    i32_lt_u b
  in
  match name with
  | "isDigit" -> in_range 48 10
  | "isAscii" -> in_range 0 128
  | "isLatin1" -> in_range 0 256
  | "isHexDigit" ->
      call b
        (helper m "is hex digit" [ Builder.I32 ] [ Builder.I32 ] (fun _ b ->
             local_get b 0;
             in_range 48 10;
             local_get b 0;
             i32_const b 32;
             Builder.i32_or b;
             in_range 97 6;
             Builder.i32_or b))
  | "isSpace" | "isLower" | "isAlpha" -> call b (in_ranges m name)
  | _ -> call b (in_ranges m "isPrint")
