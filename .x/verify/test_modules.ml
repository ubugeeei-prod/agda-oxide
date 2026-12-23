module Names = Set.Make (String)

type source = File of string | Generated

type t = {
  dune : string;
  roots : string list;
  modules : (string * source) list;
}

exception Invalid of string

let fail dune message = raise (Invalid (dune ^ ": " ^ message))

(* The values of the field [key] of a stanza. *)
let field key fields =
  List.find_map
    (function
      | Sexp.Group (Sexp.Atom label :: values) when label = key -> Some values
      | _ -> None)
    fields

(* Dune accepts a module name in either capitalization. *)
let module_names dune what values =
  List.map
    (function
      | Sexp.Atom name
        when name <> ""
             && String.for_all
                  (function
                    | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> true
                    | _ -> false)
                  name ->
          String.uncapitalize_ascii name
      | _ -> fail dune ("a test stanza must list its " ^ what ^ " by name"))
    values

(* The files that the rules of a Dune file write. *)
let rec rule_targets = function
  | Sexp.Atom _ -> []
  | Sexp.Group (Sexp.Atom ("target" | "targets") :: targets) ->
      List.filter_map
        (function Sexp.Atom name -> Some name | Sexp.Group _ -> None)
        targets
  | Sexp.Group values -> List.concat_map rule_targets values

let includes_subdirectories =
  List.exists (function
    | Sexp.Group [ Sexp.Atom "include_subdirs"; Sexp.Atom mode ] -> mode <> "no"
    | _ -> false)

(* Where a stanza of [directory] finds the source of a module. *)
let find_source ~files ~directory ~nested ~generated dune name =
  let file = name ^ ".ml" in
  let beside = Filename.concat directory file in
  let below path =
    nested
    && Filename.basename path = file
    && String.starts_with ~prefix:(directory ^ "/") path
  in
  if List.mem beside files then File beside
  else
    match List.find_opt below files with
    | Some path -> File path
    | None when List.mem file generated -> Generated
    | None -> fail dune ("no source for the test module " ^ name)

let stanzas_of ~files dune forms =
  let rec collect directory forms =
    let nested = includes_subdirectories forms in
    let generated = List.concat_map rule_targets forms in
    let stanza fields =
      let values key what =
        Option.map (module_names dune what) (field key fields)
      in
      let roots =
        match (values "name" "roots", values "names" "roots") with
        | Some roots, _ | None, Some roots -> roots
        | None, None -> fail dune "a test stanza has no name"
      in
      let modules =
        match values "modules" "modules" with
        | Some modules -> modules
        | None -> fail dune "a test stanza must list its modules by name"
      in
      let source = find_source ~files ~directory ~nested ~generated dune in
      { dune; roots; modules = List.map (fun m -> (m, source m)) modules }
    in
    List.concat_map
      (function
        | Sexp.Group (Sexp.Atom ("test" | "tests") :: fields) ->
            [ stanza fields ]
        | Sexp.Group (Sexp.Atom "subdir" :: Sexp.Atom name :: forms) ->
            collect (Filename.concat directory name) forms
        | _ -> [])
      forms
  in
  collect (Filename.dirname dune) forms

let read ~read ~files dune =
  Result.bind (Dependency_policy.stanzas ~read dune) (fun forms ->
      try Ok (stanzas_of ~files dune forms)
      with Invalid message -> Error message)

let sources stanza =
  List.filter_map
    (function _, File path -> Some path | _, Generated -> None)
    stanza.modules

let unreached ~references stanza =
  let rec visit reached = function
    | [] -> reached
    | name :: rest when Names.mem name reached -> visit reached rest
    | name :: rest -> (
        let reached = Names.add name reached in
        match List.assoc_opt name stanza.modules with
        | Some (File path) ->
            let next = List.map String.uncapitalize_ascii (references path) in
            visit reached (List.rev_append next rest)
        | Some Generated | None -> visit reached rest)
  in
  let reached = visit Names.empty stanza.roots in
  List.filter_map
    (fun (name, _) -> if Names.mem name reached then None else Some name)
    stanza.modules

let check ~references stanzas =
  let problem stanza =
    match unreached ~references stanza with
    | [] -> None
    | modules ->
        Some
          (Printf.sprintf "%s: test %s never runs %s" stanza.dune
             (String.concat ", " stanza.roots)
             (String.concat ", " modules))
  in
  match List.filter_map problem stanzas with
  | [] ->
      Ok
        (List.fold_left
           (fun count stanza -> count + List.length stanza.modules)
           0 stanzas)
  | problems ->
      Error
        ("test modules that no root of their stanza reaches:\n"
        ^ String.concat "\n" problems)
