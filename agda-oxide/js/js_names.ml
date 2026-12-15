let reserved =
  [
    "arguments";
    "await";
    "break";
    "case";
    "catch";
    "class";
    "const";
    "continue";
    "debugger";
    "default";
    "delete";
    "do";
    "else";
    "enum";
    "eval";
    "export";
    "extends";
    "false";
    "finally";
    "for";
    "function";
    "if";
    "implements";
    "import";
    "in";
    "instanceof";
    "interface";
    "let";
    "new";
    "null";
    "package";
    "private";
    "protected";
    "public";
    "return";
    "static";
    "super";
    "switch";
    "this";
    "throw";
    "true";
    "try";
    "typeof";
    "undefined";
    "var";
    "void";
    "while";
    "with";
    "yield";
    "NaN";
    "Infinity";
    "Object";
    "String";
    "BigInt";
    "Number";
    "Math";
    "Symbol";
    "Array";
    "Error";
    "natToNumber";
    "natFromNumber";
    "natCompare";
  ]

let code_points text f =
  let length = String.length text in
  let rec go index =
    if index < length then (
      let decoded = String.get_utf_8_uchar text index in
      f (Uchar.to_int (Uchar.utf_decode_uchar decoded));
      go (index + Uchar.utf_decode_length decoded))
  in
  go 0

let mangle text =
  let output = Buffer.create (String.length text) in
  code_points text (fun scalar ->
      match scalar with
      | _
        when (scalar >= 0x41 && scalar <= 0x5a)
             || (scalar >= 0x61 && scalar <= 0x7a)
             || (scalar >= 0x30 && scalar <= 0x39)
             || scalar = 0x5f ->
          Buffer.add_char output (Char.chr scalar)
      | _ when scalar > 0x7f && Unicode.is_alpha scalar ->
          Buffer.add_utf_8_uchar output (Uchar.of_int scalar)
      | 0x2d -> Buffer.add_char output '_'
      | 0x2e -> Buffer.add_char output '$'
      | _ -> Printf.bprintf output "$%x$" scalar);
  let name = Buffer.contents output in
  let name =
    if name = "" then "$"
    else match name.[0] with '0' .. '9' -> "$" ^ name | _ -> name
  in
  if List.mem name reserved then name ^ "$" else name

(* Distinct names in first-come order. *)
let uniquely used base =
  let rec pick n =
    let candidate = if n = 0 then base else base ^ "$" ^ string_of_int n in
    if Hashtbl.mem used candidate then pick (n + 1)
    else (
      Hashtbl.replace used candidate ();
      candidate)
  in
  pick 0

let string_literal text =
  let output = Buffer.create (String.length text + 2) in
  Buffer.add_char output '"';
  code_points text (fun scalar ->
      match scalar with
      | 0x22 -> Buffer.add_string output "\\\""
      | 0x5c -> Buffer.add_string output "\\\\"
      | 0x0a -> Buffer.add_string output "\\n"
      | 0x0d -> Buffer.add_string output "\\r"
      | 0x09 -> Buffer.add_string output "\\t"
      | _ when scalar >= 0x20 && scalar < 0x7f ->
          Buffer.add_char output (Char.chr scalar)
      | _ -> Printf.bprintf output "\\u{%x}" scalar);
  Buffer.add_char output '"';
  Buffer.contents output

let character_literal scalar =
  let buffer = Buffer.create 4 in
  Buffer.add_utf_8_uchar buffer (Uchar.of_int scalar);
  string_literal (Buffer.contents buffer)

let float_literal x =
  if Float.is_nan x then "NaN"
  else if Float.is_infinite x then if x < 0. then "(-Infinity)" else "Infinity"
  else if x = 0. && Float.sign_bit x then "(-0)"
  else
    let text = Printf.sprintf "%.17g" x in
    if x < 0. then "(" ^ text ^ ")" else text

let identifier_like name =
  name <> ""
  && (match name.[0] with
     | 'A' .. 'Z' | 'a' .. 'z' | '_' | '$' -> true
     | _ -> false)
  && String.for_all
       (function
         | 'A' .. 'Z' | 'a' .. 'z' | '0' .. '9' | '_' | '$' -> true | _ -> false)
       name
  && not (List.mem name reserved)

let property name = if identifier_like name then name else string_literal name

let access name =
  if identifier_like name then "." ^ name else "[" ^ string_literal name ^ "]"

(* Internal names come first, then exports, so an exported constant never
   shadows a definition. *)
let name_tables program =
  let used = Hashtbl.create 64 in
  List.iter (fun name -> Hashtbl.replace used name ()) reserved;
  let globals = Hashtbl.create 64 in
  List.iter
    (fun (d : Erase.definition) ->
      Hashtbl.replace globals d.id (uniquely used (mangle d.agda_name)))
    (Erase.definitions program);
  let exports =
    List.map
      (fun (export : Erase.export) ->
        let internal = Hashtbl.find_opt globals export.target in
        let base = mangle export.name in
        let name =
          match (internal, export.ty) with
          | Some internal, Erase.Ty_function _ when String.equal internal base
            ->
              base
          | _ -> uniquely used base
        in
        (name, export))
      (Erase.exports program)
  in
  (globals, exports)

let export_name_table program = snd (name_tables program)

let export_names program =
  List.map
    (fun (name, (export : Erase.export)) -> (name, export.name))
    (export_name_table program)

let rec ts_type datatypes (ty : Erase.ty) =
  match ty with
  | Erase.Ty_natural -> "Nat"
  | Erase.Ty_word -> "bigint"
  | Erase.Ty_boolean -> "boolean"
  | Erase.Ty_string | Erase.Ty_character -> "string"
  | Erase.Ty_float -> "number"
  | Erase.Ty_variable name -> name
  | Erase.Ty_data (id, args) -> (
      match Hashtbl.find_opt datatypes id with
      | None -> "unknown"
      | Some name ->
          if args = [] then name
          else
            name ^ "<"
            ^ String.concat ", " (List.map (ts_type datatypes) args)
            ^ ">")
  | Erase.Ty_function (params, result) ->
      "("
      ^ String.concat ", "
          (List.mapi
             (fun i p -> "a" ^ string_of_int i ^ ": " ^ ts_type datatypes p)
             params)
      ^ ") => " ^ ts_type datatypes result
  | Erase.Ty_closure (argument, result) ->
      "((x: " ^ ts_type datatypes argument ^ ") => " ^ ts_type datatypes result
      ^ ")"
  | Erase.Ty_unknown -> "unknown"

let rec ground (ty : Erase.ty) : Erase.ty =
  match ty with
  | Erase.Ty_variable _ -> Erase.Ty_unknown
  | Erase.Ty_data (id, args) -> Erase.Ty_data (id, List.map ground args)
  | Erase.Ty_function (params, result) ->
      Erase.Ty_function (List.map ground params, ground result)
  | Erase.Ty_closure (a, b) -> Erase.Ty_closure (ground a, ground b)
  | other -> other

let generated_header ~module_name =
  "// Generated by ag2o from the Agda module " ^ module_name
  ^ ". Do not edit.\n"

let declarations ~module_name program =
  let buffer = Buffer.create 1024 in
  let add text = Buffer.add_string buffer text in
  add (generated_header ~module_name);
  add
    "/** A natural: a number up to Number.MAX_SAFE_INTEGER, a bigint above. */\n\
     export type Nat = number | bigint;\n\
     /** The number of a natural; throws a RangeError beyond 2⁵³ − 1. */\n\
     export declare function natToNumber(n: Nat): number;\n\
     /** A non-negative safe integer as a natural; throws a RangeError \
     otherwise. */\n\
     export declare function natFromNumber(x: number): Nat;\n\
     export declare function natCompare(a: Nat, b: Nat): -1 | 0 | 1;\n";
  let used = Hashtbl.create 16 in
  Hashtbl.replace used "Nat" ();
  let datatypes = Hashtbl.create 16 in
  List.iter
    (fun (data : Erase.datatype) ->
      let short =
        match String.rindex_opt data.data_name '.' with
        | Some at ->
            String.sub data.data_name (at + 1)
              (String.length data.data_name - at - 1)
        | None -> data.data_name
      in
      Hashtbl.replace datatypes data.data_id (uniquely used (mangle short)))
    (Erase.datatypes program);
  List.iter
    (fun (data : Erase.datatype) ->
      let name = Hashtbl.find datatypes data.data_id in
      let generics =
        if data.generics = [] then ""
        else "<" ^ String.concat ", " data.generics ^ ">"
      in
      let alternative (constructor, (shape : Erase.shape), fields) =
        let fields = List.map (ts_type datatypes) fields in
        match shape with
        | Erase.Tagged { tag; _ } ->
            "{ readonly tag: " ^ string_of_int tag
            ^ String.concat ""
                (List.mapi
                   (fun i f -> "; readonly f" ^ string_of_int i ^ ": " ^ f)
                   fields)
            ^ " } /* " ^ constructor ^ " */"
        | Erase.Record { names; _ } ->
            "{ "
            ^ String.concat "; "
                (List.mapi
                   (fun i f ->
                     "readonly "
                     ^ property
                         (if i < Array.length names then names.(i) else "_")
                     ^ ": " ^ f)
                   fields)
            ^ " }"
        | _ -> "unknown"
      in
      let alternatives = List.map alternative data.constructors in
      add
        ("/** " ^ data.data_name ^ " */\nexport type " ^ name ^ generics
       ^ " =\n  | "
        ^ (if alternatives = [] then "never"
           else String.concat "\n  | " alternatives)
        ^ ";\n"))
    (Erase.datatypes program);
  List.iter
    (fun (name, (export : Erase.export)) ->
      match export.ty with
      | Erase.Ty_function (params, result) ->
          let generics =
            if export.generic = [] then ""
            else "<" ^ String.concat ", " export.generic ^ ">"
          in
          add
            ("export declare function " ^ name ^ generics ^ "("
            ^ String.concat ", "
                (List.mapi
                   (fun i p ->
                     "a" ^ string_of_int i ^ ": " ^ ts_type datatypes p)
                   params)
            ^ "): " ^ ts_type datatypes result ^ ";\n")
      | ty ->
          add
            ("export declare const " ^ name ^ ": "
            ^ ts_type datatypes (ground ty)
            ^ ";\n"))
    (export_name_table program);
  Buffer.contents buffer
