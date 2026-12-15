(* The Agda checks of the colocated specifications and the lib/agda library
   modules: their invocation, their scheduling groups, and the stamps that
   let an unchanged check be reused. *)

let prelude = "lib/proof_prelude"
let prelude_source = "lib/proof_prelude/proof_prelude.agda"
let has_prelude () = Sys.file_exists prelude_source

type libraries = (Agda_library.t * Agda_library.t list) list

let library_owner (libraries : libraries) path =
  List.find_opt
    (fun ((library : Agda_library.t), _) ->
      String.starts_with ~prefix:(library.directory ^ "/") path)
    libraries

let libraries_file = ".tools/check_cache/agda_libraries"
let core_eval = "agda-oxide/semantics/core/eval"
let core_unify = "agda-oxide/semantics/core/unify"

(* The evaluator umbrella imports eval_levels, which reads the unifier's
   level-order model and its imports. *)
let extra_includes path =
  match Filename.basename path with
  | ("eval.agda" | "eval_levels.agda") when Filename.dirname path = core_eval ->
      [ core_unify ]
  | _ -> []

let includes ?(libraries = []) path =
  match library_owner libraries path with
  | Some (library, dependencies) ->
      List.map
        (fun (library : Agda_library.t) -> library.directory)
        (library :: dependencies)
  | None ->
      let directory = Filename.dirname path in
      let directories = directory :: extra_includes path in
      if has_prelude () && directory <> prelude then directories @ [ prelude ]
      else directories

let invocation ?(libraries = []) ~agda path =
  match library_owner libraries path with
  | Some ((library : Agda_library.t), _) ->
      [
        agda;
        "--library-file=" ^ libraries_file;
        "--library=" ^ library.name;
        "--ignore-interfaces";
        "--double-check";
        path;
      ]
  | None ->
      [
        agda;
        "--no-libraries";
        "--ignore-interfaces";
        "--safe";
        "--without-K";
        "--double-check";
      ]
      @ List.concat_map (fun directory -> [ "-i"; directory ]) (includes path)
      @ [ path ]

let groups paths =
  let module Directories = Map.Make (String) in
  List.fold_right
    (fun path groups ->
      (* Checking the evaluator umbrella can write interfaces in both
         directories. Schedule this pair serially. *)
      let directory = Filename.dirname path in
      let group = if directory = core_eval then core_unify else directory in
      Directories.update group
        (function None -> Some [ path ] | Some paths -> Some (path :: paths))
        groups)
    paths Directories.empty
  |> Directories.bindings |> List.map snd
  |> List.sort (fun left right ->
         Int.compare (List.length right) (List.length left))

let cache = ".tools/check_cache/agda"

let key ~checker arguments inputs =
  Digest.to_hex
    (Digest.string
       (String.concat "\000"
          (("agx-proof-cache-v1" :: checker :: arguments) @ inputs)))

let contains text fragment =
  let length = String.length fragment in
  let rec search position =
    position + length <= String.length text
    && (String.sub text position length = fragment || search (position + 1))
  in
  search 0

let agda_source path =
  Filename.check_suffix path ".agda"
  || Filename.check_suffix path ".agda-lib"
  || contains (Filename.basename path) ".lagda"

(* Each call reads the files again, so a later observation sees edits made
   in between. *)
let directory_inputs ~list directory =
  list directory |> List.filter agda_source
  |> List.concat_map (fun path -> [ path; Digest.to_hex (Digest.file path) ])

let observe ~list =
  let observed = Hashtbl.create 32 in
  fun directory ->
    match Hashtbl.find_opt observed directory with
    | Some inputs -> inputs
    | None ->
        let inputs = directory_inputs ~list directory in
        Hashtbl.add observed directory inputs;
        inputs

let inputs ?libraries observation path =
  List.concat_map observation (includes ?libraries path)

let resolve_program program =
  if String.contains program '/' then Some program
  else
    Option.value ~default:"" (Sys.getenv_opt "PATH")
    |> String.split_on_char ':'
    |> List.find_map (fun directory ->
           let candidate =
             Filename.concat (if directory = "" then "." else directory) program
           in
           if Sys.file_exists candidate && not (Sys.is_directory candidate) then
             Some candidate
           else None)

let checker agda =
  match resolve_program agda with
  | Some path -> Ok (path ^ "\000" ^ Digest.to_hex (Digest.file path))
  | None -> Error ("Agda executable not found: " ^ agda)
