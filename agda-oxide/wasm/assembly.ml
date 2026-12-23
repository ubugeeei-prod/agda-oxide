let unsigned, byte, sized, section = Builder.(unsigned, byte, sized, section)
let vector = Builder.vector
let valtype = Builder.valtype

(* {1 What a program uses} *)

type scan = {
  closures : int list;  (** Closure targets, in order of their slots. *)
  slots : (int, int) Hashtbl.t;  (** Closure target to its table slot. *)
  texts : string list;  (** Text literals, by first use. *)
  foreign : string list;  (** Binding codes, by first use. *)
  uses_strings : bool;
}

let string_primitive (op : Erase.primitive) =
  match op with
  | Erase.Show_char | Erase.Show_string | Erase.Show_nat | Erase.Show_int _
  | Erase.String_to_list _ | Erase.String_from_list _ | Erase.String_uncons _
  | Erase.String_append | Erase.String_equal ->
      true
  | _ -> false

(* What the definitions use, gathered in one traversal, since imports and
   table slots take their indices before any code is emitted. *)
let scan definitions =
  let slots = Hashtbl.create 16 and texts = Hashtbl.create 16 in
  let closures = ref [] and text_order = ref [] and foreign = ref [] in
  let uses_strings = ref false in
  let closure id =
    if not (Hashtbl.mem slots id) then (
      Hashtbl.replace slots id (Hashtbl.length slots);
      closures := id :: !closures)
  in
  let text value =
    uses_strings := true;
    if not (Hashtbl.mem texts value) then (
      Hashtbl.replace texts value ();
      text_order := value :: !text_order)
  in
  let rec scan_expr (e : Erase.expr) =
    match e with
    | Erase.Closure (id, args) ->
        closure id;
        List.iter scan_expr args
    | Erase.Primitive (op, args) ->
        if string_primitive op then uses_strings := true;
        List.iter scan_expr args
    | Erase.Construct (_, args) | Erase.Call (_, args) ->
        List.iter scan_expr args
    | Erase.Apply (fn, args) -> List.iter scan_expr (fn :: args)
    | Erase.Lambda (_, body) -> scan_expr body
    | Erase.Field (record, _, _) -> scan_expr record
    | Erase.If (c, t, f, _) -> List.iter scan_expr [ c; t; f ]
    | Erase.Lazy_record (_, values) -> Array.iter scan_expr values
    | Erase.Literal (Erase.Text value) -> text value
    | Erase.Foreign code ->
        if not (List.mem code !foreign) then foreign := code :: !foreign
    | Erase.Local _ | Erase.Erased | Erase.Literal _ | Erase.Constant _ -> ()
  and scan_stmt (st : Erase.stmt) =
    match st with
    | Erase.Return e -> scan_expr e
    | Erase.Let (_, e, rest) ->
        scan_expr e;
        scan_stmt rest
    | Erase.Switch { arms; default; _ } ->
        List.iter (fun (arm : Erase.arm) -> scan_stmt arm.body) arms;
        Option.iter scan_stmt default
    | Erase.Literal_switch { arms; default; _ } ->
        List.iter
          (fun (value, body) ->
            (match (value : Erase.literal) with
            | Erase.Text value -> text value
            | _ -> ());
            scan_stmt body)
          arms;
        scan_stmt default
    | Erase.Again args -> List.iter scan_expr args
    | Erase.Unreachable -> ()
  in
  List.iter (fun (d : Erase.definition) -> scan_stmt d.body) definitions;
  {
    closures = List.rev !closures;
    slots;
    texts = List.rev !text_order;
    foreign = List.rev !foreign;
    uses_strings = !uses_strings;
  }

let utf16 text =
  let out = Buffer.create (2 * String.length text) in
  let length = String.length text in
  let rec go index =
    if index < length then (
      let decoded = String.get_utf_8_uchar text index in
      Buffer.add_utf_16le_uchar out (Uchar.utf_decode_uchar decoded);
      go (index + Uchar.utf_decode_length decoded))
  in
  go 0;
  Buffer.contents out

(* {1 Sections}

   Each writes one section, in the order of the binary format. An optional
   one is left out when it would be empty. *)

let type_section (m : Builder.module_) output =
  let b = Buffer.create 256 in
  let signatures = List.rev m.signature_list in
  unsigned b (2 + List.length signatures);
  Builder.fixed_type_section b;
  List.iter
    (fun (params, results) ->
      byte b 0x60;
      vector b params valtype;
      vector b results valtype)
    signatures;
  section output 1 b

let import_section (m : Builder.module_) output =
  if m.imports <> [] then (
    let b = Buffer.create 256 in
    vector b (List.rev m.imports) (fun b (module_name, field, import) ->
        sized b module_name;
        sized b field;
        match import with
        | Builder.Import_function t ->
            byte b 0x00;
            unsigned b t
        | Builder.Import_global t ->
            byte b 0x03;
            valtype b t;
            byte b 0x00);
    section output 2 b)

(* The defined functions' signatures and bodies, by index. *)
let iter_functions (m : Builder.module_) f =
  for i = 0 to m.function_count - 1 do
    f (Hashtbl.find m.bodies (m.imported_functions + i))
  done

let function_section (m : Builder.module_) output =
  let b = Buffer.create 256 in
  unsigned b m.function_count;
  iter_functions m (fun (signature, _) -> unsigned b signature);
  section output 3 b

let table_section (m : Builder.module_) output =
  let b = Buffer.create 16 in
  unsigned b 1;
  byte b 0x70 (* funcref *);
  byte b 0x00;
  unsigned b m.element_count;
  section output 4 b

let global_section (m : Builder.module_) output =
  if m.globals <> [] then (
    let b = Buffer.create 64 in
    vector b (List.rev m.globals) (fun b (_, text) -> Buffer.add_string b text);
    section output 6 b)

let export_section (m : Builder.module_) output =
  let b = Buffer.create 256 in
  vector b (List.rev m.exports) (fun b (exported, index) ->
      sized b exported;
      byte b 0x00 (* function *);
      unsigned b index);
  section output 7 b

let start_section ~start output =
  Option.iter
    (fun index ->
      let b = Buffer.create 4 in
      unsigned b index;
      section output 8 b)
    start

let element_section (m : Builder.module_) output =
  let b = Buffer.create 64 in
  unsigned b 1;
  byte b 0x00 (* active, table 0, function indices *);
  Builder.i32_const b 0;
  Builder.end_ b;
  vector b (List.rev m.elements) unsigned;
  section output 9 b

let data_count_section (m : Builder.module_) output =
  if m.data_count > 0 then (
    let b = Buffer.create 4 in
    unsigned b m.data_count;
    section output 12 b)

let code_section (m : Builder.module_) output =
  let b = Buffer.create 4096 in
  unsigned b m.function_count;
  iter_functions m (fun (_, body) -> sized b body);
  section output 10 b

let data_section (m : Builder.module_) output =
  if m.data_count > 0 then (
    let b = Buffer.create 4096 in
    vector b (List.rev m.data) (fun b bytes ->
        byte b 0x01 (* passive *);
        sized b bytes);
    section output 11 b)

(* Function names by index, for stack traces. *)
let name_section (m : Builder.module_) output =
  let names =
    Hashtbl.fold (fun index text acc -> (index, text) :: acc) m.names []
    |> List.sort compare
  in
  if names <> [] then (
    let entries = Buffer.create 1024 in
    vector entries names (fun b (index, text) ->
        unsigned b index;
        sized b text);
    let b = Buffer.create (Buffer.length entries + 16) in
    sized b "name";
    section b 1 entries;
    section output 0 b)

let encode m ~names ~mark_cli_artifact ~start =
  let output = Buffer.create 4096 in
  Buffer.add_string output
    (if mark_cli_artifact then Builder.cli_artifact_header
     else Builder.module_header);
  type_section m output;
  import_section m output;
  function_section m output;
  table_section m output;
  global_section m output;
  export_section m output;
  start_section ~start output;
  element_section m output;
  data_count_section m output;
  code_section m output;
  data_section m output;
  if names then name_section m output;
  Buffer.contents output
