(* Hover, go to definition, highlights, and the read-only builtin
   documents, from what the checker resolved in a document. *)

module Highlight = Highlight

(* The byte offset of a request's UTF-16 position in the document. *)
let offset document value =
  let position = Wire.require_object (Wire.required value "position") in
  let line = Wire.integer (Wire.required position "line") in
  let character = Wire.integer (Wire.required position "character") in
  if line < 0 || character < 0 then Wire.invalid "negative editor position";
  try Index.byte_offset_clamped (Workspace.positions document) ~line ~character
  with Invalid_argument _ -> Wire.invalid "invalid UTF-16 position"

let occurrence index document value =
  Navigation.at_cursor index ~offset:(offset document value)

let hover index document value =
  match occurrence index document value with
  | None -> Json.null
  | Some occurrence ->
      Wire.object_
        [
          ( "contents",
            Wire.object_
              [
                ("kind", Json.string "markdown");
                ("value", Json.string (Navigation.hover occurrence));
              ] );
          ("range", Wire.range document occurrence.start occurrence.length);
        ]

(* A range in a source snapshot that is not an open document. *)
let source_range source start length =
  let index = Index.create source in
  let point offset =
    let position = Index.position index ~offset in
    Wire.point position.#line position.#character
  in
  Wire.object_ [ ("start", point start); ("end", point (start + length)) ]

(* Where a site is, for the client: the document itself, an open document,
   a local file, or an embedded builtin module. The range is computed from
   the snapshot the checker read, unless the client has the same bytes open. *)
let location workspace document (site : Navigation.site) =
  let uri =
    match Navigation.builtin_module ~path:site.path with
    | Some name -> Some (Navigation.builtin_uri name)
    | None ->
        if
          String.equal site.path "<source>"
          || Sync.file_path (Workspace.uri document) = Some site.path
        then Some (Workspace.uri document)
        else Sync.file_uri site.path
  in
  Option.map
    (fun uri ->
      let range =
        match Workspace.find workspace ~uri with
        | Some target
          when String.equal
                 (Source.bytes (Workspace.source target))
                 (Source.bytes site.source) ->
            Wire.range target site.site_start site.site_length
        | Some _ | None ->
            source_range site.source site.site_start site.site_length
      in
      Wire.object_ [ ("uri", Json.string uri); ("range", range) ])
    uri

let definition workspace index document value =
  match occurrence index document value with
  | None -> Json.null
  | Some occurrence -> (
      match occurrence.symbol.site with
      | None -> Json.null
      | Some site -> (
          match location workspace document site with
          | Some location -> location
          | None -> Json.null))

let same_site (first : Navigation.site) (second : Navigation.site) =
  first.site_start = second.site_start
  && first.site_length = second.site_length
  && String.equal first.path second.path
  && String.equal first.site_module second.site_module

let document_highlight index document value =
  let byte = offset document value in
  let occurrences = lazy (Navigation.occurrences index) in
  let bytes = Source.bytes (Workspace.source document) in
  let same_snapshot (site : Navigation.site) =
    String.equal bytes (Source.bytes site.source)
  in
  let selected =
    match Navigation.at_cursor index ~offset:byte with
    | Some occurrence -> Some occurrence.symbol
    | None ->
        (* Some pattern binders have a declaration site on their uses but
           no occurrence of their own. The site can still select the binder. *)
        List.find_map
          (fun ({ symbol; _ } : Navigation.occurrence) ->
            match symbol with
            | { kind = Navigation.Variable; site = Some site; _ }
              when site.site_start <= byte
                   && byte - site.site_start <= site.site_length
                   && same_snapshot site ->
                Some symbol
            | _ -> None)
          (Lazy.force occurrences)
  in
  match selected with
  | None | Some { site = None; _ } | Some { kind = Navigation.Literal; _ } ->
      Json.null
  | Some { site = Some target; kind; qualified; _ } ->
      let limit = 4096 in
      let rec collect remaining spans = function
        | [] -> List.rev spans
        | {
            Navigation.start;
            length;
            symbol =
              { site = Some site; kind = other_kind; qualified = other_name; _ };
          }
          :: rest
          when kind = other_kind && same_site target site
               && String.equal qualified other_name ->
            if remaining = 0 then Wire.resource ();
            collect (remaining - 1) ((start, length) :: spans) rest
        | _ :: rest -> collect remaining spans rest
      in
      let spans = collect limit [] (Lazy.force occurrences) in
      let declaration = (target.site_start, target.site_length) in
      let spans =
        if
          kind = Navigation.Variable && same_snapshot target
          && not (List.mem declaration spans)
        then (
          if List.compare_length_with spans limit = 0 then Wire.resource ();
          List.merge
            (fun (left, _) (right, _) -> Int.compare left right)
            [ declaration ] spans)
        else spans
      in
      Json.array
        (List.map
           (fun (start, length) ->
             Wire.object_ [ ("range", Wire.range document start length) ])
           spans)

(* The text of an embedded builtin module, by its [agx-builtin] URI. *)
let virtual_document value =
  let uri = Wire.text (Wire.required value "uri") in
  match
    Option.bind (Navigation.builtin_uri_module uri) Check.builtin_source
  with
  | Some text ->
      Wire.object_
        [
          ("uri", Json.string uri);
          ("languageId", Json.string "agda");
          ("text", Json.string text);
        ]
  | None -> Wire.invalid "unknown builtin document"
