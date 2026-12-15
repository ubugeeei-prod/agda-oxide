let unsigned, byte, name, section = Builder.(unsigned, byte, name, section)
let vector = Builder.vector
let valtype = Builder.valtype

(* {1 Modules} *)

type scan = {
  mutable closures : int list;  (** Closure targets, newest first. *)
  slots : (int, int) Hashtbl.t;
  texts : (string, unit) Hashtbl.t;
  mutable text_order : string list;
  mutable uses_strings : bool;
  mutable foreign_order : string list;  (** Binding codes, newest first. *)
}

let string_primitive (op : Erase.primitive) =
  match op with
  | Erase.Show_char | Erase.Show_string | Erase.Show_nat | Erase.Show_int _
  | Erase.String_to_list _ | Erase.String_from_list _ | Erase.String_uncons _
  | Erase.String_append | Erase.String_equal ->
      true
  | _ -> false

let scan definitions =
  let s =
    {
      closures = [];
      slots = Hashtbl.create 16;
      texts = Hashtbl.create 16;
      text_order = [];
      uses_strings = false;
      foreign_order = [];
    }
  in
  let text value =
    s.uses_strings <- true;
    if not (Hashtbl.mem s.texts value) then (
      Hashtbl.replace s.texts value ();
      s.text_order <- value :: s.text_order)
  in
  let rec scan_expr (e : Erase.expr) =
    match e with
    | Erase.Closure (id, args) ->
        if not (Hashtbl.mem s.slots id) then (
          Hashtbl.replace s.slots id (Hashtbl.length s.slots);
          s.closures <- id :: s.closures);
        List.iter scan_expr args
    | Erase.Primitive (op, args) ->
        if string_primitive op then s.uses_strings <- true;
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
        if not (List.mem code s.foreign_order) then
          s.foreign_order <- code :: s.foreign_order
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
  s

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

let encode (m : Builder.module_) ~names:with_names ~mark_cli_artifact
    ~table_size ~elements ~start =
  let output = Buffer.create 4096 in
  Buffer.add_string output
    (if mark_cli_artifact then Builder.cli_artifact_header
     else Builder.module_header);
  let types = Buffer.create 256 in
  let signatures = List.rev m.signature_list in
  unsigned types (2 + List.length signatures);
  Builder.fixed_type_section types;
  List.iter
    (fun (params, results) ->
      byte types 0x60;
      vector types params valtype;
      vector types results valtype)
    signatures;
  section output 1 types;
  let imports = List.rev m.imports in
  if imports <> [] then (
    let b = Buffer.create 256 in
    vector b imports (fun b (module_name, field, desc) ->
        name b module_name;
        name b field;
        match desc with
        | Builder.Import_function t ->
            byte b 0x00;
            unsigned b t
        | Builder.Import_global t ->
            byte b 0x03;
            valtype b t;
            byte b 0x00);
    section output 2 b);
  let functions = Buffer.create 256 in
  unsigned functions m.function_count;
  for i = 0 to m.function_count - 1 do
    unsigned functions (fst (Hashtbl.find m.bodies (m.imported_functions + i)))
  done;
  section output 3 functions;
  let table = Buffer.create 16 in
  unsigned table 1;
  byte table 0x70 (* funcref *);
  byte table 0x00;
  unsigned table table_size;
  section output 4 table;
  if m.globals <> [] then (
    let b = Buffer.create 64 in
    vector b (List.rev m.globals) (fun b (_, text) -> Buffer.add_string b text);
    section output 6 b);
  let exports = Buffer.create 256 in
  vector exports (List.rev m.exports) (fun b (exported, kind, index) ->
      name b exported;
      byte b kind;
      unsigned b index);
  section output 7 exports;
  (match start with
  | Some index ->
      let b = Buffer.create 4 in
      unsigned b index;
      section output 8 b
  | None -> ());
  let element = Buffer.create 64 in
  unsigned element 1;
  byte element 0x00 (* active, table 0, function indices *);
  Builder.i32_const element 0;
  Builder.end_ element;
  vector element elements unsigned;
  section output 9 element;
  if m.data_count > 0 then (
    let b = Buffer.create 4 in
    unsigned b m.data_count;
    section output 12 b);
  let code = Buffer.create 4096 in
  unsigned code m.function_count;
  for i = 0 to m.function_count - 1 do
    let body = snd (Hashtbl.find m.bodies (m.imported_functions + i)) in
    unsigned code (String.length body);
    Buffer.add_string code body
  done;
  section output 10 code;
  if m.data_count > 0 then (
    let b = Buffer.create 4096 in
    vector b (List.rev m.data) (fun b bytes ->
        byte b 0x01 (* passive *);
        name b bytes);
    section output 11 b);
  (* The name section: function names by index, for stack traces. *)
  let names =
    Hashtbl.fold (fun index text acc -> (index, text) :: acc) m.names []
    |> List.sort compare
  in
  if with_names && names <> [] then (
    let entries = Buffer.create 1024 in
    vector entries names (fun b (index, text) ->
        unsigned b index;
        name b text);
    let body = Buffer.create (Buffer.length entries + 16) in
    name body "name";
    byte body 0x01;
    unsigned body (Buffer.length entries);
    Buffer.add_buffer body entries;
    section output 0 body);
  Buffer.contents output
