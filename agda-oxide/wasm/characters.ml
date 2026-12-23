let when_ = Control.when_
let table_type = Builder.table_type
let i32_const = Builder.i32_const
let local_get, local_set = Builder.(local_get, local_set)
let call = Builder.call
let array_get = Builder.array_get
let br = Builder.br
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
      Builder.fill_at_start m index ~array_type:table_type
        ~length:(Array.length values) (Buffer.contents bytes);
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

(* What a search does with an entry: the bounds that it covers and the value
   to answer inside them. Each pushes one value. *)
type entry = { low : unit -> unit; high : unit -> unit; found : unit -> unit }

(* The locals of a search: the table, and the bounds and middle of the pairs
   that are left. *)
type range = { table : int; first : int; last : int; middle : int }

let start_with_all_pairs m b key { table; last; _ } =
  Builder.global_get b (unicode_table m key);
  Builder.local_tee b table;
  Builder.array_len b;
  i32_const b 1;
  Builder.i32_shr_u b;
  i32_const b 1;
  i32_sub b;
  local_set b last

let find_middle b { first; last; middle; _ } =
  local_get b first;
  local_get b last;
  i32_add b;
  i32_const b 1;
  Builder.i32_shr_s b;
  local_set b middle

(* Push word [offset] of the middle pair. *)
let middle_word b { table; middle; _ } offset =
  local_get b table;
  local_get b middle;
  i32_const b 1;
  i32_shl b;
  if offset > 0 then (
    i32_const b offset;
    i32_add b);
  array_get b table_type

(* Search a sorted table of pairs for local 0 and return the value found.
   Otherwise continue after the search. [read] gets a function that pushes a
   word of the middle pair. *)
let search m f b key read =
  let table = local f (Builder.Ref_null table_type) in
  let first = local f Builder.I32 in
  let last = local f Builder.I32 in
  let middle = local f Builder.I32 in
  let range = { table; first; last; middle } in
  start_with_all_pairs m b key range;
  (* Every round returns, leaves the block or goes around again. *)
  Builder.block b;
  Builder.loop b;
  local_get b first;
  local_get b last;
  Builder.i32_gt_s b;
  Builder.br_if b 1;
  find_middle b range;
  let { low; high; found } = read (middle_word b range) in
  local_get b 0;
  low ();
  i32_lt_u b;
  when_ b (fun () ->
      local_get b middle;
      i32_const b 1;
      i32_sub b;
      local_set b last;
      br b 1);
  local_get b 0;
  high ();
  Builder.i32_gt_u b;
  when_ b (fun () ->
      local_get b middle;
      i32_const b 1;
      i32_add b;
      local_set b first;
      br b 1);
  found ();
  Builder.return_ b;
  Builder.end_ b;
  Builder.end_ b

(* Whether a code point lies in one of the sorted ranges of a table. *)
let in_ranges m key =
  helper m ("in ranges " ^ key) [ Builder.I32 ] [ Builder.I32 ] (fun f b ->
      search m f b key (fun word ->
          {
            low = (fun () -> word 0);
            high = (fun () -> word 1);
            found = (fun () -> i32_const b 1);
          });
      i32_const b 0)

(* A simple case mapping: the code point's pair in a sorted table, or the
   code point itself. *)
let mapped m key =
  helper m ("mapped " ^ key) [ Builder.I32 ] [ Builder.I32 ] (fun f b ->
      search m f b key (fun word ->
          let from = local f Builder.I32 in
          word 0;
          local_set b from;
          let from () = local_get b from in
          { low = from; high = from; found = (fun () -> word 1) });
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
