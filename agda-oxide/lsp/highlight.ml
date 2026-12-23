(* Semantic tokens: what lexing knows about every token, refined by the kind
   of each name the checker resolved, in the protocol's relative encoding. *)

(* Token types and modifiers, in legend order. *)
type role =
  | Keyword
  | Symbol
  | Comment
  | Pragma
  | Hole
  | Text
  | Number
  | Module
  | Datatype
  | Record
  | Constructor
  | Function
  | Field
  | Variable
  | Postulate
  | Primitive
  | Sort
  | Macro

let roles =
  [|
    (Keyword, "keyword");
    (Symbol, "operator");
    (Comment, "comment");
    (Pragma, "pragma");
    (Hole, "hole");
    (Text, "string");
    (Number, "number");
    (Module, "namespace");
    (Datatype, "type");
    (Record, "struct");
    (Constructor, "enumMember");
    (Function, "function");
    (Field, "property");
    (Variable, "variable");
    (Postulate, "postulate");
    (Primitive, "primitive");
    (Sort, "sort");
    (Macro, "macro");
  |]

let index role =
  let rec find position =
    if fst roles.(position) = role then position else find (position + 1)
  in
  find 0

let declaration = 1
let library = 2

let legend =
  Wire.object_
    [
      ( "tokenTypes",
        Json.array
          (Array.to_list (Array.map (fun (_, name) -> Json.string name) roles))
      );
      ( "tokenModifiers",
        Json.array [ Json.string "declaration"; Json.string "defaultLibrary" ]
      );
    ]

(* Five integers per token, plus nine JSON nodes for the response envelope,
   including field names. Fail before constructing an unencodable reply. *)
let max_tokens = (100_000 - 9) / 5
let empty = Wire.object_ [ ("data", Json.array []) ]

(* The role lexing alone gives a token, if any. Names wait for the checker. *)
let lexical tokens token =
  match Lex.kind tokens token with
  | Lex.Keyword | Lex.Forall | Lex.Lambda -> Some Keyword
  | Lex.Arrow | Lex.Colon | Lex.Equals | Lex.Bar | Lex.Underscore -> Some Symbol
  | Lex.Line_comment | Lex.Block_comment -> Some Comment
  | Lex.Pragma -> Some Pragma
  | Lex.Hole -> Some Hole
  | Lex.String | Lex.Character | Lex.Markup_text -> Some Text
  | Lex.Markup_open | Lex.Markup_close | Lex.Tag_open | Lex.End_tag_open
  | Lex.Tag_close | Lex.Self_close ->
      Some Symbol
  | Lex.Decimal | Lex.Natural | Lex.Negative | Lex.Exponent -> Some Number
  | Lex.Name | Lex.Whitespace | Lex.Newline | Lex.Bom | Lex.Left_paren
  | Lex.Right_paren | Lex.Left_brace | Lex.Right_brace | Lex.Dot | Lex.Semicolon
  | Lex.At | Lex.Invalid | Lex.End | Lex.Left_instance | Lex.Right_instance ->
      None

let checked = function
  | Navigation.Module -> Some Module
  | Navigation.Datatype -> Some Datatype
  | Navigation.Record -> Some Record
  | Navigation.Constructor | Navigation.Pattern_synonym -> Some Constructor
  | Navigation.Function -> Some Function
  | Navigation.Field -> Some Field
  | Navigation.Variable | Navigation.Generalizable -> Some Variable
  | Navigation.Postulate -> Some Postulate
  | Navigation.Primitive -> Some Primitive
  | Navigation.Sort -> Some Sort
  | Navigation.Macro -> Some Macro
  | Navigation.Literal -> None

(* A check that stops at an error resolves nothing after it. Two sources
   keep the rest of the document colored there, past the frontier: the last
   resolved byte of the current check.

   The previous revision's classes survive where its bytes survive: in the
   common prefix and common suffix of the two sources, shifted by the size
   difference in the suffix. Only classes past the frontier are carried, and
   never over a current one.

   A name that is still unclassified takes the role its spelling has
   everywhere else in the document, when that is one global role. A
   variable's spelling never lends its role. *)
let frontier (highlights : Navigation.highlight list) =
  List.fold_left
    (fun last (highlight : Navigation.highlight) ->
      max last (highlight.offset + highlight.width))
    0 highlights

(* The lengths of the common prefix of two texts, and of the common suffix of
   what follows it. *)
let common_ends before after =
  let before_length = String.length before
  and after_length = String.length after in
  let limit = min before_length after_length in
  let rec prefix index =
    if index < limit && before.[index] = after.[index] then prefix (index + 1)
    else index
  in
  let prefix = prefix 0 in
  let rec suffix count =
    if
      count < limit - prefix
      && before.[before_length - 1 - count] = after.[after_length - 1 - count]
    then suffix (count + 1)
    else count
  in
  (prefix, suffix 0)

let carry ~previous:(old_source, old_highlights) ~source
    (highlights : Navigation.highlight list) =
  let prefix, suffix =
    common_ends (Source.bytes old_source) (Source.bytes source)
  in
  let old_length = Source.length old_source in
  let shift = Source.length source - old_length in
  let edge = frontier highlights in
  let moved (highlight : Navigation.highlight) =
    if highlight.offset + highlight.width <= prefix then Some highlight
    else if highlight.offset >= old_length - suffix then
      Some { highlight with offset = highlight.offset + shift }
    else None
  in
  let carried =
    List.filter_map
      (fun highlight ->
        match moved highlight with
        | Some (highlight : Navigation.highlight) when highlight.offset >= edge
          ->
            Some { highlight with declaration = false }
        | Some _ | None -> None)
      old_highlights
  in
  List.sort
    (fun (left : Navigation.highlight) right ->
      Int.compare left.offset right.offset)
    (highlights @ carried)

let spelling_roles tokens (highlights : Navigation.highlight list) =
  let roles = Hashtbl.create 64 and variables = Hashtbl.create 64 in
  let source = Source.bytes (Lex.source tokens) in
  List.iter
    (fun (highlight : Navigation.highlight) ->
      if highlight.offset + highlight.width <= String.length source then
        let spelling = String.sub source highlight.offset highlight.width in
        match highlight.role with
        | Navigation.Variable | Navigation.Generalizable | Navigation.Literal
        | Navigation.Module ->
            Hashtbl.replace variables spelling ()
        | role -> (
            match Hashtbl.find_opt roles spelling with
            | None ->
                Hashtbl.replace roles spelling (Some (role, highlight.library))
            | Some (Some (known, _)) when known = role -> ()
            | Some _ -> Hashtbl.replace roles spelling None))
    highlights;
  fun spelling ->
    if Hashtbl.mem variables spelling then None
    else Option.join (Hashtbl.find_opt roles spelling)

(* Under [--html-syntax], the names inside a tag: the tag after [<] or [</]
   is a type, and an attribute is a property, whatever the checker resolves
   them to. Names in a splice inside the tag are Agda again. Lexing alone
   decides this, so markup keeps its colors past an error. *)
type markup_frame = Tag of bool ref | Brace

let markup_roles tokens ~first ~past =
  let roles = Array.make (if Lex.markup tokens then past - first else 0) None in
  (if Lex.markup tokens then
     let frames = ref [] in
     (* Earlier tags supply context for a range that starts inside one. *)
     for token = 0 to past - 1 do
       match (Lex.kind tokens token, !frames) with
       | (Lex.Tag_open | Lex.End_tag_open), _ ->
           frames := Tag (ref true) :: !frames
       | (Lex.Tag_close | Lex.Self_close), Tag _ :: rest -> frames := rest
       | Lex.Left_brace, _ :: _ -> frames := Brace :: !frames
       | Lex.Right_brace, Brace :: rest -> frames := rest
       | Lex.Name, Tag expecting :: _ ->
           if token >= first then
             roles.(token - first) <-
               Some (if !expecting then Datatype else Field);
           expecting := false
       | _ -> ()
     done);
  fun token -> if Array.length roles = 0 then None else roles.(token - first)

(* The role and modifiers that the checker's highlight gives a name. *)
let resolved_role (highlight : Navigation.highlight) =
  Option.map
    (fun role ->
      let modifiers =
        (if highlight.declaration then declaration else 0)
        lor if highlight.library then library else 0
      in
      (role, modifiers))
    (checked highlight.role)

(* The role and modifiers of a spelling that has one global role. *)
let spelled_role spelled spelling =
  Option.bind (spelled spelling) (fun (role, from_library) ->
      Option.map
        (fun role -> (role, if from_library then library else 0))
        (checked role))

(* The highlights from the first that ends after the byte [start]. *)
let rec ending_after start = function
  | (highlight : Navigation.highlight) :: rest
    when highlight.offset + highlight.width <= start ->
      ending_after start rest
  | highlights -> highlights

(* Each token's role, in source order: a resolved name takes the checker's
   kind; another token keeps what lexing says. A qualified name lends its
   kind to every name token within it. *)
let classify tokens ~first ~past (highlights : Navigation.highlight list)
    ~(emit @ local) =
  let edge = frontier highlights in
  let markup = markup_roles tokens ~first ~past in
  let spelled = lazy (spelling_roles tokens highlights) in
  let name_role token ~start ~stop highlights =
    let resolved =
      match highlights with
      | (highlight : Navigation.highlight) :: _
        when highlight.offset <= start
             && stop <= highlight.offset + highlight.width ->
          resolved_role highlight
      | _ -> None
    in
    if Option.is_none resolved && start >= edge then
      spelled_role (Lazy.force spelled) (Lex.text tokens token)
    else resolved
  in
  let role token ~start ~stop highlights =
    let plain role = (role, 0) in
    match markup token with
    | Some role -> Some (plain role)
    | None ->
        let semantic =
          if Lex.kind tokens token = Lex.Name then
            name_role token ~start ~stop highlights
          else None
        in
        if Option.is_some semantic then semantic
        else Option.map plain (lexical tokens token)
  in
  let rec walk token highlights =
    if token < past then (
      let position = Lex.token tokens token in
      let start = position.#start in
      let stop = start + position.#length in
      let highlights = ending_after start highlights in
      (match role token ~start ~stop highlights with
      | Some (role, modifiers) when stop > start ->
          emit start stop role modifiers
      | Some _ | None -> ());
      walk (token + 1) highlights)
  in
  walk first highlights [@nontail]

(* Tokens partition the source. Include both boundary tokens in full when
   a nonempty byte range overlaps them. Multiline tokens are transmitted
   as separate line segments, so trim the run of lines independently. *)
let token_at tokens offset =
  let rec find low high =
    if low = high then low
    else
      let middle = low + ((high - low) / 2) in
      let token = Lex.token tokens middle in
      if token.#start + token.#length <= offset then find (middle + 1) high
      else find low middle
  in
  find 0 (Lex.count tokens)

let bounds tokens positions = function
  | None -> (0, Lex.count tokens, 0, max_int)
  | Some (start, stop) ->
      let first = Index.position positions ~offset:start in
      let last = Index.position positions ~offset:stop in
      let ending =
        Index.byte_offset_clamped positions ~line:first.#line ~character:max_int
      in
      let first_line =
        if start = ending then first.#line + 1 else first.#line
      in
      let last_line =
        if last.#character = 0 then last.#line - 1 else last.#line
      in
      ( token_at tokens start,
        token_at tokens (stop - 1) + 1,
        first_line,
        last_line )

(* The protocol's encoding: for each token on one line, the line and start
   relative to the previous token, its length, role, and modifiers, all in
   UTF-16 units. A token over several lines is split at the line breaks. *)
let encode positions tokens range highlights =
  let first, past, first_line, last_line = bounds tokens positions range in
  let data = ref [] and emitted = ref 0 in
  let previous_line = ref 0 and previous_character = ref 0 in
  let emit line character length role modifiers =
    if length > 0 then (
      if !emitted = max_tokens then
        raise
          (Wire.Request_error (-32001, "response resource budget exhausted"));
      incr emitted;
      let delta_line = line - !previous_line in
      let delta_character =
        if delta_line = 0 then character - !previous_character else character
      in
      data :=
        modifiers :: index role :: length :: delta_character :: delta_line
        :: !data;
      previous_line := line;
      previous_character := character)
  in
  classify tokens ~first ~past highlights
    ~emit:(fun start stop role modifiers ->
      let first = Index.position positions ~offset:start in
      let last = Index.position positions ~offset:stop in
      if first.#line = last.#line then
        emit first.#line first.#character
          (last.#character - first.#character)
          role modifiers
      else
        for line = max first_line first.#line to min last_line last.#line do
          let from = if line = first.#line then first.#character else 0 in
          let until =
            if line = last.#line then last.#character
            else
              let ending =
                Index.byte_offset_clamped positions ~line ~character:max_int
              in
              (Index.position positions ~offset:ending).#character
          in
          emit line from (until - from) role modifiers
        done);
  List.rev_map Json.int !data

(* The tokens of a document, and the classes to carry into its next
   revision. *)
let tokens ?previous ?range document highlights =
  let source = Workspace.source document in
  let highlights =
    match previous with
    | Some (old_source, classes)
      when old_source == source && classes == highlights ->
        highlights
    | Some previous -> carry ~previous ~source highlights
    | None -> highlights
  in
  match Workspace.tokens document with
  | Error error when error.kind = Check.Resource -> Wire.resource ()
  | Error _ -> (empty, (source, highlights))
  | Ok tokens ->
      let data =
        encode (Workspace.positions document) tokens range highlights
      in
      (Wire.object_ [ ("data", Json.array data) ], (source, highlights))
