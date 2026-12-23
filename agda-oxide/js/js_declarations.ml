module Names = Js_names

(* {1 Types} *)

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

(* The type with its variables unknown, since a constant export has no type
   parameters. *)
let rec ground (ty : Erase.ty) : Erase.ty =
  match ty with
  | Erase.Ty_variable _ -> Erase.Ty_unknown
  | Erase.Ty_data (id, args) -> Erase.Ty_data (id, List.map ground args)
  | Erase.Ty_function (params, result) ->
      Erase.Ty_function (List.map ground params, ground result)
  | Erase.Ty_closure (a, b) -> Erase.Ty_closure (ground a, ground b)
  | other -> other

(* {1 Declarations} *)

let type_parameters = function
  | [] -> ""
  | names -> "<" ^ String.concat ", " names ^ ">"

(* The object type of a constructor's values. *)
let alternative datatypes (constructor, (shape : Erase.shape), fields) =
  let fields = List.map (ts_type datatypes) fields in
  match shape with
  | Tagged { tag; _ } ->
      let field index ty = "; readonly f" ^ string_of_int index ^ ": " ^ ty in
      "{ readonly tag: " ^ string_of_int tag
      ^ String.concat "" (List.mapi field fields)
      ^ " } /* " ^ constructor ^ " */"
  | Record { names; _ } ->
      let field index ty =
        let name = if index < Array.length names then names.(index) else "_" in
        "readonly " ^ Names.property name ^ ": " ^ ty
      in
      "{ " ^ String.concat "; " (List.mapi field fields) ^ " }"
  | _ -> "unknown"

let datatype_declaration datatypes (data : Erase.datatype) =
  let alternatives =
    match List.map (alternative datatypes) data.constructors with
    | [] -> "never"
    | alternatives -> String.concat "\n  | " alternatives
  in
  "/** " ^ data.data_name ^ " */\nexport type "
  ^ Hashtbl.find datatypes data.data_id
  ^ type_parameters data.generics
  ^ " =\n  | " ^ alternatives ^ ";\n"

let export_declaration datatypes (name, (export : Erase.export)) =
  match export.ty with
  | Ty_function (params, result) ->
      let parameter index ty =
        "a" ^ string_of_int index ^ ": " ^ ts_type datatypes ty
      in
      "export declare function " ^ name
      ^ type_parameters export.generic
      ^ "("
      ^ String.concat ", " (List.mapi parameter params)
      ^ "): " ^ ts_type datatypes result ^ ";\n"
  | ty ->
      "export declare const " ^ name ^ ": "
      ^ ts_type datatypes (ground ty)
      ^ ";\n"

(* The TypeScript name of each datatype: the last part of its Agda name, made
   unique. *)
let datatype_names datatypes =
  let used = Hashtbl.create 16 in
  Hashtbl.replace used "Nat" ();
  let names = Hashtbl.create 16 in
  List.iter
    (fun ({ data_name; data_id; _ } : Erase.datatype) ->
      let short =
        match String.rindex_opt data_name '.' with
        | Some at ->
            String.sub data_name (at + 1) (String.length data_name - at - 1)
        | None -> data_name
      in
      Hashtbl.replace names data_id Names.(uniquely used (mangle short)))
    datatypes;
  names

let declarations ~module_name program =
  let buffer = Buffer.create 1024 in
  let add text = Buffer.add_string buffer text in
  add (Names.generated_header ~module_name);
  add
    "/** A natural: a number up to Number.MAX_SAFE_INTEGER, a bigint above. */\n\
     export type Nat = number | bigint;\n\
     /** The number of a natural; throws a RangeError beyond 2⁵³ − 1. */\n\
     export declare function natToNumber(n: Nat): number;\n\
     /** A non-negative safe integer as a natural; throws a RangeError \
     otherwise. */\n\
     export declare function natFromNumber(x: number): Nat;\n\
     export declare function natCompare(a: Nat, b: Nat): -1 | 0 | 1;\n";
  let names = datatype_names (Erase.datatypes program) in
  List.iter
    (fun data -> add (datatype_declaration names data))
    (Erase.datatypes program);
  List.iter
    (fun export -> add (export_declaration names export))
    (snd (Names.name_tables program));
  Buffer.contents buffer
