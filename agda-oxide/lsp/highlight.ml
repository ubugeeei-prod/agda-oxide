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
  | Lex.String | Lex.Character -> Some Text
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
let classify tokens (highlights : Navigation.highlight list) =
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
      let role =
        match semantic with
        | Some _ -> semantic
        | None -> Option.map (fun role -> (role, 0)) (lexical tokens token)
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

let tokens document highlights =
  match Workspace.tokens document with
  | Error _ -> Wire.object_ [ ("data", Json.array []) ]
  | Ok tokens ->
      let data, _ =
        encode (Workspace.positions document) (classify tokens highlights)
      in
      Wire.object_ [ ("data", Json.array (List.map Json.int data)) ]
