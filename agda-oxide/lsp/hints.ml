(* Inlay hints and code lenses: what the check of a document knows, shown in
   its text. *)

let max_hints = 1024

(* The types of the document's variables at their binding sites, unless the
   binder is followed by its written type. *)
let inlay_hints index document params =
  let first, last =
    Edits.selection_offsets document
      (Edits.selected_range (Wire.required params "range"))
      ~error:"invalid UTF-16 inlay hint position"
  in
  let bytes = Source.bytes (Workspace.source document) in
  let written stop =
    let rec skip offset =
      if offset >= String.length bytes then false
      else
        match bytes.[offset] with
        | ' ' | '\t' -> skip (offset + 1)
        | ':' -> true
        | _ -> false
    in
    skip stop
  in
  let seen = Hashtbl.create 64 in
  let hints = ref [] and count = ref 0 in
  List.iter
    (fun ({ symbol; _ } : Navigation.occurrence) ->
      match symbol with
      | { kind = Navigation.Variable; site = Some site; type_ = Some type_; _ }
        when String.equal bytes (Source.bytes site.source)
             && site.site_start >= first
             && site.site_start + site.site_length <= last
             && (not (Hashtbl.mem seen site.site_start))
             && not (written (site.site_start + site.site_length)) ->
          Hashtbl.add seen site.site_start ();
          incr count;
          if !count <= max_hints then
            let stop = site.site_start + site.site_length in
            let position =
              Index.position (Workspace.positions document) ~offset:stop
            in
            hints :=
              ( stop,
                Wire.object_
                  [
                    ("position", Wire.point position.#line position.#character);
                    ("label", Json.string (": " ^ type_));
                    ("kind", Json.int 1);
                    ("paddingLeft", Json.bool true);
                  ] )
              :: !hints
      | _ -> ())
    (Navigation.occurrences index);
  Json.array
    (List.map snd (List.sort (fun (a, _) (b, _) -> compare a b) !hints))

(* The line of a published diagnostic. *)
let line diagnostic =
  match Json.member diagnostic "range" with
  | Some range -> (
      match Json.member range "start" with
      | Some start -> Option.bind (Json.member start "line") Json.integer
      | None -> None)
  | None -> None

let severity diagnostic =
  Option.value ~default:1
    (Option.bind (Json.member diagnostic "severity") Json.integer)

(* One lens above each declared name: whether its lines have an error, how
   many goals they hold, or that they check. A declaration spans the lines
   up to the next declared name. *)
let code_lenses document ~published ~goals =
  let symbols =
    match Outline.symbols document with
    | Json.Array symbols -> symbols
    | _ -> []
  in
  (* Declarations that start a line, not constructors or fields inside one. *)
  let start_line symbol =
    Option.bind (Json.member symbol "location") (fun location ->
        Option.bind (Json.member location "range") (fun range ->
            Option.bind (Json.member range "start") (fun start ->
                match
                  Option.bind (Json.member start "character") Json.integer
                with
                | Some 0 -> Option.bind (Json.member start "line") Json.integer
                | Some _ | None -> None)))
  in
  let lines = List.sort_uniq compare (List.filter_map start_line symbols) in
  let goal_lines =
    List.map
      (fun (start, _) ->
        (Index.position (Workspace.positions document) ~offset:start).#line)
      goals
  in
  let lens first =
    let last =
      match List.find_opt (fun other -> other > first) lines with
      | Some next -> next - 1
      | None -> max_int
    in
    let within line = line >= first && line <= last in
    let errors =
      List.filter
        (fun diagnostic ->
          severity diagnostic = 1
          &&
          match line diagnostic with Some line -> within line | None -> false)
        published
    in
    let holes = List.length (List.filter within goal_lines) in
    let title =
      match (errors, holes) with
      | _, holes when holes > 0 ->
          Printf.sprintf "◯ %d goal%s" holes (if holes = 1 then "" else "s")
      | _ :: _, _ -> "✗ does not check"
      | [], _ -> "✓ checks"
    in
    Wire.object_
      [
        ( "range",
          Wire.object_
            [ ("start", Wire.point first 0); ("end", Wire.point first 0) ] );
        ( "command",
          Wire.object_
            [ ("title", Json.string title); ("command", Json.string "") ] );
      ]
  in
  Json.array (List.map lens lines)
