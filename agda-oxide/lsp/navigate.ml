(* Hover, go to definition, import links, highlights, and read-only builtin
   documents, from what the checker resolved in a document. *)

module Highlight = Highlight

(* The byte offset of a request's UTF-16 position in the document. *)
let offset document value =
  Wire.position_offset document (Wire.required value "position")

let occurrence index document value =
  Navigation.at_cursor index ~offset:(offset document value)

type hover_format = Markdown | Plaintext

(* Render from the symbol so punctuation in Agda names and comments survives. *)
let plain_hover (symbol : Navigation.symbol) =
  let buffer = Buffer.create 256 in
  let add text = Buffer.add_string buffer text in
  let field label value =
    add label;
    add value
  in
  let optional label = function
    | None -> ()
    | Some value -> field label value
  in
  let named =
    symbol.kind <> Navigation.Variable && symbol.kind <> Navigation.Literal
  in
  (match symbol.kind with
  | Navigation.Module -> field "module " symbol.qualified
  | kind ->
      add symbol.name;
      optional " : " symbol.type_;
      field "\n" (String.capitalize_ascii (Navigation.kind_name kind));
      if named then field " " symbol.qualified;
      if kind <> Navigation.Variable then
        optional "\nModule " symbol.module_name);
  (match symbol.site with
  | Some site ->
      if Option.is_some (Navigation.builtin_module ~path:site.path) then
        add " (embedded)"
  | None -> if named then add " (provided by the checker)");
  List.iter
    (fun name ->
      field
        (if String.equal name symbol.name then "\nprimitive " else "\nBUILTIN ")
        name)
    symbol.builtins;
  optional "\n\n" (Option.bind symbol.site Navigation.documentation);
  Buffer.contents buffer

(* How to type each character of a name that is not ASCII, from Agda's
   input table: the shortest key whose default is the character, else the
   shortest that offers it. At most 8 characters. *)
let input_keys name =
  let characters =
    let rec scalars offset acc =
      if offset >= String.length name || List.length acc >= 8 then List.rev acc
      else
        let byte = Char.code name.[offset] in
        let width =
          if byte < 0x80 then 1
          else if byte < 0xe0 then 2
          else if byte < 0xf0 then 3
          else 4
        in
        let width = min width (String.length name - offset) in
        let scalar = String.sub name offset width in
        scalars (offset + width)
          (if width = 1 || List.mem scalar acc then acc else scalar :: acc)
    in
    scalars 0 []
  in
  if characters = [] then []
  else
    let entries = Input.entries () in
    let shortest (pick @ local) =
      let rec search best = function
        | [] -> best
        | (key, candidates) :: rest ->
            let best =
              if pick candidates then
                match best with
                | Some known when String.length known <= String.length key ->
                    best
                | _ -> Some key
              else best
            in
            search best rest
      in
      search None entries [@nontail]
    in
    List.filter_map
      (fun character ->
        let key =
          match
            shortest (function first :: _ -> first = character | [] -> false)
          with
          | Some key -> Some key
          | None -> shortest (fun candidates -> List.mem character candidates)
        in
        Option.map (fun key -> (character, key)) key)
      characters

(* Where a declaration is, as a Markdown link a client opens. *)
let definition_link (location : Json.t) =
  match (Json.member location "uri", Json.member location "range") with
  | Some (Json.String uri), Some range -> (
      match
        Option.bind (Json.member range "start") (fun start ->
            Option.bind (Json.member start "line") Json.integer)
      with
      | Some line ->
          let file =
            match String.rindex_opt uri '/' with
            | Some slash ->
                String.sub uri (slash + 1) (String.length uri - slash - 1)
            | None -> uri
          in
          Some (Printf.sprintf "[%s:%d](%s#L%d)" file (line + 1) uri (line + 1))
      | None -> None)
  | _ -> None

(* A command link's argument, percent-encoded JSON as VS Code reads it. *)
let command_link title command arguments =
  let json = Json.render (Json.array arguments) in
  let buffer = Buffer.create (String.length json * 3) in
  String.iter
    (fun char ->
      match char with
      | 'A' .. 'Z' | 'a' .. 'z' | '0' .. '9' | '-' | '_' | '.' | '~' ->
          Buffer.add_char buffer char
      | _ -> Buffer.add_string buffer (Printf.sprintf "%%%02X" (Char.code char)))
    json;
  Printf.sprintf "[%s](command:%s?%s)" title command (Buffer.contents buffer)

let hover ?(format = Markdown) ?(location @ local = fun _ -> None)
    ?(commands = false) index document value =
  match occurrence index document value with
  | None -> Json.null
  | Some occurrence ->
      let written =
        Option.value ~default:""
          (Source.slice
             (Workspace.source document)
             ~start:occurrence.start ~length:occurrence.length)
      in
      let definition =
        match occurrence.symbol.site with
        | Some site -> location site
        | None -> None
      in
      let footer =
        (match input_keys written with
        | [] -> []
        | keys ->
            [
              "Input: "
              ^ String.concat " \xc2\xb7 "
                  (List.map
                     (fun (character, key) ->
                       Printf.sprintf "`%s` `\\%s`" character key)
                     keys);
            ])
        @ (match Option.bind definition definition_link with
          | Some link -> [ "Defined at " ^ link ]
          | None -> [])
        @
        if commands then
          let position = Json.object_member value "position" in
          let target =
            Wire.object_
              [
                ("uri", Json.string (Workspace.uri document));
                ("position", Option.value position ~default:Json.null);
              ]
          in
          [
            String.concat " \xc2\xb7 "
              ((match definition with
               | Some definition ->
                   [
                     command_link "Go to definition" "ag2o.revealDefinition"
                       [ definition ];
                   ]
               | None -> [])
              @ [
                  command_link "Show in infoview" "ag2o.showInfoview" [ target ];
                ]);
          ]
        else []
      in
      let kind, text =
        match format with
        | Markdown ->
            ( "markdown",
              match footer with
              | [] -> Navigation.hover occurrence
              | lines ->
                  Navigation.hover occurrence
                  ^ "\n\n---\n\n" ^ String.concat "  \n" lines )
        | Plaintext -> ("plaintext", plain_hover occurrence.symbol)
      in
      Wire.object_
        [
          ( "contents",
            Wire.object_
              [ ("kind", Json.string kind); ("value", Json.string text) ] );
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

let import_uri ~(file_uri @ local) path =
  match Navigation.builtin_module ~path with
  | Some name -> Some (Navigation.builtin_uri name)
  | None -> file_uri path

(* Force the cached index only when the document actually imports a module.
   An adjacent occurrence cannot supply the target of an unresolved name. *)
let import_target ~(file_uri @ local) resolutions ~start ~length =
  let index = Check.navigation_index resolutions in
  match Navigation.find index ~offset:start with
  | Some
      {
        start = first;
        length = width;
        symbol = { kind = Navigation.Module; site = Some site; _ };
      }
    when first = start && width = length ->
      import_uri ~file_uri site.path
  | _ when Navigation.truncated index -> Wire.resource ()
  | _ -> None

(* Where a site is, for the client: the document itself, an open document,
   a local file, or an embedded builtin module. The range is computed from
   the snapshot the checker read, unless the client has the same bytes open. *)
let location ~(file_uri @ local) workspace document (site : Navigation.site) =
  let resolve path =
    if
      String.equal path "<source>"
      || Sync.file_path (Workspace.uri document) = Some path
    then Some (Workspace.uri document)
    else file_uri path
  in
  let uri = import_uri ~file_uri:resolve site.path in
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

let definition ?(file_uri @ local = Sync.file_uri) workspace index document
    value =
  match occurrence index document value with
  | None -> Json.null
  | Some occurrence -> (
      match occurrence.symbol.site with
      | None -> Json.null
      | Some site -> (
          match location ~file_uri workspace document site with
          | Some location -> location
          | None -> Json.null))

(* [ag2o/hoverInfo]: what a hover shows, as values a hover card renders. *)
let hover_info ?(location @ local = fun _ -> None) index document value =
  match occurrence index document value with
  | None -> Json.null
  | Some occurrence ->
      let symbol = occurrence.symbol in
      let display text = Wire.object_ [ ("text", Json.string text) ] in
      let optional name = function
        | Some value -> [ (name, value) ]
        | None -> []
      in
      let written =
        Option.value ~default:""
          (Source.slice
             (Workspace.source document)
             ~start:occurrence.start ~length:occurrence.length)
      in
      let members list =
        Json.array
          (List.map
             (fun (member : Navigation.member) ->
               Wire.object_
                 ([ ("name", Json.string member.member_name) ]
                 @ optional "type" (Option.map display member.member_type)))
             list)
      in
      Wire.object_
        ([
           ("version", Json.int (Workspace.version document));
           ("range", Wire.range document occurrence.start occurrence.length);
           ("name", Json.string symbol.name);
           ("kind", Json.string (Navigation.caption_kind symbol.kind));
           ( "signature",
             display
               (match symbol.type_ with
               | Some type_ -> Navigation.signature symbol.name type_
               | None -> symbol.name) );
         ]
        @ (match symbol.kind with
          | Navigation.Variable | Navigation.Literal -> []
          | _ -> [ ("qualified", Json.string symbol.qualified) ])
        @ optional "module" (Option.map Json.string symbol.module_name)
        @ (match symbol.relation with
          | Navigation.Constructor_of parent | Navigation.Field_of parent ->
              [ ("parent", Json.string parent) ]
          | Navigation.Constructors list -> [ ("constructors", members list) ]
          | Navigation.Fields list -> [ ("fields", members list) ]
          | Navigation.Unrelated -> [])
        @ (match symbol.builtins with
          | [] -> []
          | names -> [ ("builtins", Json.array (List.map Json.string names)) ])
        @ optional "documentation"
            (Option.map Json.string
               (Option.bind symbol.site Navigation.documentation))
        @ optional "definition"
            (match symbol.site with Some site -> location site | None -> None)
        @
        match input_keys written with
        | [] -> []
        | keys ->
            [
              ( "input",
                Json.array
                  (List.map
                     (fun (character, key) ->
                       Wire.object_
                         [
                           ("character", Json.string character);
                           ("key", Json.string ("\\" ^ key));
                         ])
                     keys) );
            ])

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
