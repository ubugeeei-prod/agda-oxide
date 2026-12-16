type entry =
  | File of string
  | Block of { path : string; comment : string }
  | Member of { path : string; keys : string list }
  | Extension of { command : string; id : string }

type t = {
  editor : Host_paths.editor;
  assets : string;
  server : string;
  entries : entry list;
}

let header = "ag2o editor manifest 1"

let fields = function
  | File path -> [ "file"; path ]
  | Block { path; comment } -> [ "block"; path; comment ]
  | Member { path; keys } -> "member" :: path :: keys
  | Extension { command; id } -> [ "extension"; command; id ]

let line words = String.concat "\t" words ^ "\n"

let render { editor; assets; server; entries } =
  String.concat ""
    ([
       header ^ "\n";
       line [ "editor"; Host_paths.editor_name editor ];
       line [ "assets"; assets ];
       line [ "server"; server ];
     ]
    @ List.map (fun entry -> line (fields entry)) entries)

let entry = function
  | [ "file"; path ] -> Ok (File path)
  | [ "block"; path; comment ] -> Ok (Block { path; comment })
  | "member" :: path :: (_ :: _ as keys) -> Ok (Member { path; keys })
  | [ "extension"; command; id ] -> Ok (Extension { command; id })
  | words -> Error ("unknown manifest entry: " ^ String.concat " " words)

let parse text =
  let lines =
    String.split_on_char '\n' text
    |> List.filter (fun line -> line <> "")
    |> List.map (String.split_on_char '\t')
  in
  match lines with
  | [ first ]
    :: [ "editor"; name ]
    :: [ "assets"; assets ]
    :: [ "server"; server ]
    :: rest
    when first = header -> (
      match Host_paths.editor_of_name name with
      | None -> Error ("unknown editor in manifest: " ^ name)
      | Some editor ->
          List.fold_left
            (fun entries words ->
              Result.bind entries (fun entries ->
                  Result.map (fun entry -> entry :: entries) (entry words)))
            (Ok []) rest
          |> Result.map (fun entries ->
                 { editor; assets; server; entries = List.rev entries }))
  | _ -> Error "not an ag2o editor manifest"
