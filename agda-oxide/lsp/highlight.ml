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

let max_tokens = 262_144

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

(* Each token's role, in source order: a resolved name takes the checker's
   kind; another token keeps what lexing says. A qualified name lends its
   kind to every name token within it. *)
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

let carry ~previous:(old_source, old_highlights) ~source
    (highlights : Navigation.highlight list) =
  let old_bytes = Source.bytes old_source and bytes = Source.bytes source in
  let old_length = String.length old_bytes and length = String.length bytes in
  let limit = min old_length length in
  let rec prefix index =
    if index < limit && old_bytes.[index] = bytes.[index] then prefix (index + 1)
    else index
  in
  let prefix = prefix 0 in
  let rec suffix count =
    if
      count < limit - prefix
      && old_bytes.[old_length - 1 - count] = bytes.[length - 1 - count]
    then suffix (count + 1)
    else count
  in
  let suffix = suffix 0 in
  let shift = length - old_length in
  let edge = frontier highlights in
  let moved (highlight : Navigation.highlight) =
    let stop = highlight.offset + highlight.width in
    if stop <= prefix then Some highlight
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

let markup_roles tokens =
  let count = Lex.count tokens in
  let roles = Array.make (if Lex.markup tokens then count else 0) None in
  (if Lex.markup tokens then
     let frames = ref [] in
     for token = 0 to count - 1 do
       match (Lex.kind tokens token, !frames) with
       | (Lex.Tag_open | Lex.End_tag_open), _ ->
           frames := Tag (ref true) :: !frames
       | (Lex.Tag_close | Lex.Self_close), Tag _ :: rest -> frames := rest
       | Lex.Left_brace, _ :: _ -> frames := Brace :: !frames
       | Lex.Right_brace, Brace :: rest -> frames := rest
       | Lex.Name, Tag expecting :: _ ->
           roles.(token) <- Some (if !expecting then Datatype else Field);
           expecting := false
       | _ -> ()
     done);
  fun token -> if token < Array.length roles then roles.(token) else None

let classify tokens (highlights : Navigation.highlight list) =
  let edge = frontier highlights in
  let markup = markup_roles tokens in
  let spelled = spelling_roles tokens highlights in
  let count = Lex.count tokens in
  let rec walk token highlights roles =
    if token >= count then List.rev roles
    else
      let position = Lex.token tokens token in
      let start = position.#start
      and stop = position.#start + position.#length in
      let rec current = function
        | (highlight : Navigation.highlight) :: rest
          when highlight.offset + highlight.width <= start ->
            current rest
        | highlights -> highlights
      in
      let highlights = current highlights in
      let semantic =
        match highlights with
        | highlight :: _
          when highlight.offset <= start
               && stop <= highlight.offset + highlight.width
               && position.#kind = Lex.Name ->
            Option.map
              (fun role ->
                let modifiers =
                  (if highlight.declaration then declaration else 0)
                  lor if highlight.library then library else 0
                in
                (role, modifiers))
              (checked highlight.role)
        | _ -> None
      in
      let semantic =
        match semantic with
        | None when position.#kind = Lex.Name && start >= edge ->
            Option.bind
              (spelled (Lex.text tokens token))
              (fun (role, from_library) ->
                Option.map
                  (fun role -> (role, if from_library then library else 0))
                  (checked role))
        | _ -> semantic
      in
      let role =
        match (markup token, semantic) with
        | Some role, _ -> Some (role, 0)
        | None, Some _ -> semantic
        | None, None ->
            Option.map (fun role -> (role, 0)) (lexical tokens token)
      in
      let roles =
        match role with
        | Some (role, modifiers) when position.#length > 0 ->
            (start, stop, role, modifiers) :: roles
        | Some _ | None -> roles
      in
      walk (token + 1) highlights roles
  in
  walk 0 highlights []

(* The protocol's encoding: for each token on one line, the line and start
   relative to the previous token, its length, role, and modifiers, all in
   UTF-16 units. A token over several lines is split at the line breaks. *)
let encode positions classified =
  let data = ref [] and emitted = ref 0 in
  let previous_line = ref 0 and previous_character = ref 0 in
  let emit line character length role modifiers =
    if length > 0 && !emitted < max_tokens then (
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
  List.iter
    (fun (start, stop, role, modifiers) ->
      let first = Index.position positions ~offset:start in
      let last = Index.position positions ~offset:stop in
      if first.#line = last.#line then
        emit first.#line first.#character
          (last.#character - first.#character)
          role modifiers
      else
        for line = first.#line to last.#line do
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
        done)
    classified;
  (List.rev !data, !emitted >= max_tokens)

(* The tokens of a document, and the classes to carry into its next
   revision. *)
let tokens ?previous document highlights =
  let source = Workspace.source document in
  let highlights =
    match previous with
    | Some previous -> carry ~previous ~source highlights
    | None -> highlights
  in
  match Workspace.tokens document with
  | Error _ -> (Wire.object_ [ ("data", Json.array []) ], (source, highlights))
  | Ok tokens ->
      let data, _ =
        encode (Workspace.positions document) (classify tokens highlights)
      in
      ( Wire.object_ [ ("data", Json.array (List.map Json.int data)) ],
        (source, highlights) )
