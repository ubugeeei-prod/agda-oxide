(* References, rename and workspace symbols over the open documents, from
   the names each document's check resolved. *)

let max_locations = 4096

let selected index document value =
  Navigation.selected index
    (Workspace.source document)
    ~offset:(Wire.position_offset document value)

(* Every occurrence of the site in the documents, by document, with the
   declaration itself when it lies in one of them. *)
let occurrences indexed (site : Navigation.site) =
  let count = ref 0 in
  let spans (document, index) =
    let bytes = Source.bytes (Workspace.source document) in
    let uses =
      List.filter_map
        (fun ({ start; length; symbol } : Navigation.occurrence) ->
          match symbol.site with
          | Some other when Navigation.same_site site other ->
              Some (start, length)
          | Some _ | None -> None)
        (Navigation.occurrences index)
    in
    let declaration =
      if String.equal bytes (Source.bytes site.source) then
        [ (site.site_start, site.site_length) ]
      else []
    in
    let spans = List.sort_uniq compare (declaration @ uses) in
    count := !count + List.length spans;
    if !count > max_locations then Wire.resource ();
    (document, spans)
  in
  List.map spans indexed |> List.filter (fun (_, spans) -> spans <> [])

(* Each document with the index of its current check. *)
let indexed sync (files @ local) documents =
  let rec index = function
    | [] -> []
    | document :: rest ->
        (document, Sync.navigation sync files document) :: index rest
  in
  index documents [@nontail]

let candidates documents document =
  document
  :: List.filter
       (fun other -> Workspace.uri other <> Workspace.uri document)
       documents

let references ~documents sync (files @ local) document params =
  match
    selected
      (Sync.navigation sync files document)
      document
      (Wire.required params "position")
  with
  | None | Some { symbol = { site = None; _ }; _ } -> Json.null
  | Some { symbol = { site = Some site; kind; _ }; _ } ->
      let documents =
        if kind = Navigation.Variable then [ document ]
        else candidates documents document
      in
      let include_declaration =
        Json.object_member
          (Wire.object_path params [ "context" ])
          "includeDeclaration"
        <> Some (Json.bool false)
      in
      Json.array
        (List.concat_map
           (fun (target, spans) ->
             List.filter_map
               (fun (start, length) ->
                 let declaration =
                   start = site.site_start
                   && String.equal
                        (Source.bytes (Workspace.source target))
                        (Source.bytes site.source)
                 in
                 if declaration && not include_declaration then None
                 else
                   Some
                     (Wire.object_
                        [
                          ("uri", Json.string (Workspace.uri target));
                          ("range", Wire.range target start length);
                        ]))
               spans)
           (occurrences (indexed sync files documents) site))

(* A name Agda can parse where the old one stood: no spaces, brackets, or
   other reserved characters, and no operator holes. *)
let valid_name name =
  name <> ""
  && (not (String.contains name '_'))
  && Utf8.valid name
  && String.for_all
       (function
         | ' ' | '\t' | '\n' | '\r' | '(' | ')' | '{' | '}' | ';' | '.' | '"'
         | '@' ->
             false
         | _ -> true)
       name

(* Rename a name declared in an open document; the occurrence under the
   cursor must spell the declared name. *)
let renamed sync (files @ local) document params =
  match
    selected
      (Sync.navigation sync files document)
      document
      (Wire.required params "position")
  with
  | Some { start; length; symbol = { site = Some site; name; _ } as symbol }
    when (not (String.contains name '_'))
         && Navigation.builtin_module ~path:site.path = None
         && Source.slice (Workspace.source document) ~start ~length = Some name
    ->
      Some (start, length, site, symbol)
  | Some _ | None -> None

let prepare_rename sync (files @ local) document params =
  match renamed sync files document params with
  | Some (start, length, _, _) -> Wire.range document start length
  | None -> Json.null

(* A qualified use spells more than the name; renaming it would drop the
   qualifier. *)
let require_unqualified (symbol : Navigation.symbol) (target, spans) =
  let source = Workspace.source target in
  List.iter
    (fun (start, length) ->
      if Source.slice source ~start ~length <> Some symbol.name then
        Wire.failed "a qualified use of this name cannot be renamed")
    spans

let declares (site : Navigation.site) (target, _) =
  String.equal
    (Source.bytes (Workspace.source target))
    (Source.bytes site.source)

let rename ~documents sync (files @ local) document params =
  let name = Wire.text (Wire.required params "newName") in
  if not (valid_name name) then Wire.invalid "invalid name";
  match renamed sync files document params with
  | None -> Wire.failed "this name cannot be renamed"
  | Some (_, _, site, symbol) ->
      let documents =
        if symbol.kind = Navigation.Variable then [ document ]
        else candidates documents document
      in
      let changes = occurrences (indexed sync files documents) site in
      List.iter (require_unqualified symbol) changes;
      if not (List.exists (declares site) changes) then
        Wire.failed "the declaration is not in an open document";
      let edits (target, spans) =
        Wire.versioned_edits target
          (List.map
             (fun (start, length) -> Wire.text_edit target ~start ~length name)
             spans)
      in
      Wire.workspace_edit (List.map edits changes)

(* The symbols of the open documents whose name contains the query, ignoring
   ASCII case. *)
let workspace_symbols documents params =
  let query =
    String.lowercase_ascii (Wire.text (Wire.required params "query"))
  in
  let contains name =
    let name = String.lowercase_ascii name in
    let width = String.length query in
    let rec find offset =
      offset + width <= String.length name
      && (String.sub name offset width = query || find (offset + 1))
    in
    find 0
  in
  Json.array
    (List.concat_map
       (fun document ->
         match Outline.symbols document with
         | Json.Array symbols ->
             List.filter
               (fun symbol ->
                 match Json.member symbol "name" with
                 | Some (Json.String name) -> contains name
                 | _ -> false)
               symbols
         | _ -> [])
       documents)
