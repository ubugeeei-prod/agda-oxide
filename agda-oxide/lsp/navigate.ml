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
        Option.bind (Wire.member_at range [ "start"; "line" ]) Json.integer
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

let written document (occurrence : Navigation.occurrence) =
  Option.value ~default:""
    (Source.slice
       (Workspace.source document)
       ~start:occurrence.start ~length:occurrence.length)

let middle_dot = " \xc2\xb7 "

let input_note written =
  let key (character, key) = Printf.sprintf "`%s` `\\%s`" character key in
  match input_keys written with
  | [] -> []
  | keys -> [ "Input: " ^ String.concat middle_dot (List.map key keys) ]

(* Links that run a client command on the hovered name. *)
let command_note document value definition =
  let position = Json.object_member value "position" in
  let target =
    Wire.object_
      [
        ("uri", Json.string (Workspace.uri document));
        ("position", Option.value position ~default:Json.null);
      ]
  in
  let reveal =
    match definition with
    | Some definition ->
        [
          command_link "Go to definition" "ag2o.revealDefinition" [ definition ];
        ]
    | None -> []
  in
  String.concat middle_dot
    (reveal @ [ command_link "Show in infoview" "ag2o.showInfoview" [ target ] ])

let hover ?(format = Markdown) ?(location @ local = fun _ -> None)
    ?(commands = false) index document value =
  match occurrence index document value with
  | None -> Json.null
  | Some occurrence ->
      let definition =
        match occurrence.symbol.site with
        | Some site -> location site
        | None -> None
      in
      let footer () =
        input_note (written document occurrence)
        @ (match Option.bind definition definition_link with
          | Some link -> [ "Defined at " ^ link ]
          | None -> [])
        @ if commands then [ command_note document value definition ] else []
      in
      let kind, text =
        match format with
        | Plaintext -> ("plaintext", plain_hover occurrence.symbol)
        | Markdown -> (
            let text = Navigation.hover occurrence in
            ( "markdown",
              match footer () with
              | [] -> text
              | lines -> text ^ "\n\n---\n\n" ^ String.concat "  \n" lines ))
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

let display text = Wire.object_ [ ("text", Json.string text) ]
let optional name = function Some value -> [ (name, value) ] | None -> []

let members list =
  Json.array
    (List.map
       (fun (member : Navigation.member) ->
         Wire.object_
           (("name", Json.string member.member_name)
           :: optional "type" (Option.map display member.member_type)))
       list)

let relation_fields = function
  | Navigation.Constructor_of parent | Navigation.Field_of parent ->
      [ ("parent", Json.string parent) ]
  | Navigation.Constructors list -> [ ("constructors", members list) ]
  | Navigation.Fields list -> [ ("fields", members list) ]
  | Navigation.Unrelated -> []

let input_fields written =
  let input (character, key) =
    Wire.object_
      [
        ("character", Json.string character); ("key", Json.string ("\\" ^ key));
      ]
  in
  match input_keys written with
  | [] -> []
  | keys -> [ ("input", Json.array (List.map input keys)) ]

(* [ag2o/hoverInfo]: what a hover shows, as values a hover card renders. *)
let hover_info ?(location @ local = fun _ -> None) index document value =
  match occurrence index document value with
  | None -> Json.null
  | Some ({ symbol; _ } as occurrence) ->
      let signature =
        match symbol.type_ with
        | Some type_ -> Navigation.signature symbol.name type_
        | None -> symbol.name
      in
      let qualified =
        match symbol.kind with
        | Navigation.Variable | Navigation.Literal -> []
        | _ -> [ ("qualified", Json.string symbol.qualified) ]
      in
      let builtins =
        match symbol.builtins with
        | [] -> []
        | names -> [ ("builtins", Json.array (List.map Json.string names)) ]
      in
      let documentation = Option.bind symbol.site Navigation.documentation in
      let definition =
        match symbol.site with Some site -> location site | None -> None
      in
      Wire.object_
        ([
           ("version", Json.int (Workspace.version document));
           ("range", Wire.range document occurrence.start occurrence.length);
           ("name", Json.string symbol.name);
           ("kind", Json.string (Navigation.caption_kind symbol.kind));
           ("signature", display signature);
         ]
        @ qualified
        @ optional "module" (Option.map Json.string symbol.module_name)
        @ relation_fields symbol.relation
        @ builtins
        @ optional "documentation" (Option.map Json.string documentation)
        @ optional "definition" definition
        @ input_fields (written document occurrence))

let max_highlights = 4096

(* Every occurrence of the symbol, with a variable's binder in this document
   even when it has no occurrence of its own. *)
let highlighted_spans index document (symbol : Navigation.symbol)
    (site : Navigation.site) =
  let same ({ symbol = other; _ } : Navigation.occurrence) =
    other.kind = symbol.kind
    && (match other.site with
       | Some found -> Navigation.same_site site found
       | None -> false)
    && String.equal symbol.qualified other.qualified
  in
  let uses =
    List.filter_map
      (fun (occurrence : Navigation.occurrence) ->
        if same occurrence then Some (occurrence.start, occurrence.length)
        else None)
      (Navigation.occurrences index)
  in
  let binder = (site.site_start, site.site_length) in
  let binder_is_missing =
    symbol.kind = Navigation.Variable
    && String.equal
         (Source.bytes (Workspace.source document))
         (Source.bytes site.source)
    && not (List.mem binder uses)
  in
  let spans =
    if binder_is_missing then
      List.merge
        (fun (left, _) (right, _) -> Int.compare left right)
        [ binder ] uses
    else uses
  in
  if List.compare_length_with spans max_highlights > 0 then Wire.resource ();
  spans

let document_highlight index document value =
  match
    Navigation.selected index
      (Workspace.source document)
      ~offset:(offset document value)
  with
  | None
  | Some { symbol = { site = None; _ } | { kind = Navigation.Literal; _ }; _ }
    ->
      Json.null
  | Some { symbol = { site = Some site; _ } as symbol; _ } ->
      let highlight (start, length) =
        Wire.object_ [ ("range", Wire.range document start length) ]
      in
      Json.array
        (List.map highlight (highlighted_spans index document symbol site))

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
