(* Inlay hints and code lenses: what the check of a document knows, shown in
   its text. *)

let max_hints = 1024
let max_per_line = 2

type options = {
  pattern_variables : bool;
  let_bindings : bool;
  implicit_arguments : bool;
  max_length : int;
}

let default_options =
  {
    pattern_variables = true;
    let_bindings = true;
    implicit_arguments = false;
    max_length = 30;
  }

(* [initializationOptions.ag2o.inlayHints]; a missing or malformed member
   keeps its default. *)
let parse_options options =
  let hints =
    Option.bind options (fun options ->
        Wire.member_at options [ "ag2o"; "inlayHints" ])
  in
  let member name = Option.bind hints (fun hints -> Json.member hints name) in
  let flag name default =
    match member name with Some (Json.Bool value) -> value | _ -> default
  in
  {
    pattern_variables =
      flag "patternVariables" default_options.pattern_variables;
    let_bindings = flag "letBindings" default_options.let_bindings;
    implicit_arguments =
      flag "implicitArguments" default_options.implicit_arguments;
    max_length =
      (match Option.bind (member "maxLength") Json.integer with
      | Some length when length >= 4 && length <= 1000 -> length
      | _ -> default_options.max_length);
  }

type category = Pattern | Binding

(* A binder that may get a hint: its category, the top-level declaration
   it belongs to, and the group of binders it shares one hint with. *)
type site = { category : category; declaration : int; group : int }

(* The binders whose types a reader cannot see: variables inside
   constructor patterns and with-patterns, unannotated lambda binders, and
   let or where definitions without a signature. A clause's top-level
   variable patterns are not among them: the signature above shows their
   types. Nothing inside a type signature is. *)
type sites = {
  tokens : Lex.t;
  table : (int, site) Hashtbl.t;  (** By the byte offset of the binder. *)
  mutable groups : int;
}

let next_group sites =
  sites.groups <- sites.groups + 1;
  sites.groups

let add_site sites ~declaration ~group category token =
  if Lex.kind sites.tokens token = Lex.Name then
    Hashtbl.replace sites.table (Lex.token sites.tokens token).#start
      { category; declaration; group }

(* Every name token of a pattern, in one group. *)
let add_pattern sites ~declaration (expr : Parse.expr) =
  let group = next_group sites in
  for token = expr.first to expr.last do
    add_site sites ~declaration ~group Pattern token
  done

(* An argument of a clause, unless it is only a variable. *)
let add_argument sites ~declaration (argument : Parse.expr) =
  match argument.form with
  | Parse.Ident | Parse.Underscore
  | Parse.Braces { form = Parse.Ident; _ }
  | Parse.Double_braces { form = Parse.Ident; _ } ->
      ()
  | _ -> add_pattern sites ~declaration argument

(* The names that the signatures of a block give types to. *)
let signed_names tokens declarations =
  let signed = Hashtbl.create 8 in
  List.iter
    (fun (item : Parse.declaration) ->
      match item.decl with
      | Parse.Signature { names; _ } ->
          List.iter
            (fun token -> Hashtbl.replace signed (Lex.text tokens token) ())
            names
      | _ -> ())
    declarations;
  signed

let rec add_expression sites ~declaration (expr : Parse.expr) =
  let expression = add_expression sites ~declaration in
  match expr.form with
  | Parse.Lambda (bindings, body) ->
      let group = next_group sites in
      List.iter
        (fun (binding : Parse.binding) ->
          if Option.is_none binding.type_ then
            List.iter (add_site sites ~declaration ~group Pattern) binding.names)
        bindings;
      expression body
  | Parse.Let (declarations, body) ->
      add_block sites ~declaration declarations;
      expression body
  | Parse.Ext_lambda (_, clauses) ->
      List.iter
        (fun (clause : Parse.lam_clause) ->
          List.iter (add_pattern sites ~declaration) clause.patterns;
          Option.iter expression clause.body)
        clauses
  | Parse.Raw_app items -> List.iter expression items
  | Parse.Paren inner | Parse.Braces inner | Parse.Double_braces inner ->
      expression inner
  | _ -> ()

(* Local definitions: one without a signature in its block is a binding
   whose type is not written. *)
and add_block sites ~declaration declarations =
  let tokens = sites.tokens in
  let signed = signed_names tokens declarations in
  List.iter
    (fun (item : Parse.declaration) ->
      match item.decl with
      | Parse.Clause clause ->
          (match clause.lhs with
          | { form = Parse.Ident; first; _ }
            when not (Hashtbl.mem signed (Lex.text tokens first)) ->
              add_site sites ~declaration ~group:(next_group sites) Binding
                first
          | _ -> ());
          add_clause sites ~declaration clause
      | _ -> ())
    declarations

and add_clause sites ~declaration (clause : Parse.clause) =
  (match clause.lhs.form with
  | Parse.Raw_app (_ :: arguments) ->
      List.iter (add_argument sites ~declaration) arguments
  | _ -> ());
  List.iter (add_pattern sites ~declaration) clause.with_patterns;
  Option.iter (add_expression sites ~declaration) clause.rhs;
  match clause.where_ with
  | Some (Parse.Local_where body | Parse.Named_where { body; _ }) ->
      add_block sites ~declaration body
  | None -> ()

let rec add_declarations sites declarations =
  List.iter
    (fun (item : Parse.declaration) ->
      match item.decl with
      | Parse.Clause clause -> add_clause sites ~declaration:item.token clause
      | Parse.Module { body; _ } | Parse.Block (_, body) ->
          add_declarations sites body
      | _ -> ())
    declarations

let sites syntax =
  let sites =
    { tokens = Parse.tokens syntax; table = Hashtbl.create 64; groups = 0 }
  in
  add_declarations sites (Parse.declarations syntax);
  sites.table

(* A label of at most [length] characters, cut with an ellipsis, and the
   full text as its tooltip when it is cut. *)
let label ~length text =
  (* The byte offset after [count] characters, if the text is longer. *)
  let rec after offset count =
    if offset >= String.length text then None
    else if count = 0 then Some offset
    else
      let byte = Char.code text.[offset] in
      let width =
        if byte < 0x80 then 1
        else if byte < 0xe0 then 2
        else if byte < 0xf0 then 3
        else 4
      in
      after (offset + width) (count - 1)
  in
  match after 0 length with
  | None -> (text, None)
  | Some _ -> (
      match after 0 (length - 1) with
      | Some cut -> (String.sub text 0 cut ^ "…", Some text)
      | None -> (text, None))

(* Whether the source gives a type to the binder that ends at [offset]. *)
let rec annotated bytes offset =
  offset < String.length bytes
  &&
  match bytes.[offset] with
  | ' ' | '\t' -> annotated bytes (offset + 1)
  | ':' -> true
  | _ -> false

let inlay_hint options (position : Index.position) type_ =
  let text, tooltip = label ~length:options.max_length (": " ^ type_) in
  let tooltip =
    match tooltip with
    | Some full -> [ ("tooltip", Json.string full) ]
    | None -> []
  in
  Wire.object_
    ([
       ("position", Wire.point position.#line position.#character);
       ("label", Json.string text);
       ("kind", Json.int 1);
       ("paddingLeft", Json.bool true);
     ]
    @ tooltip)

(* The hints of one reply, and what they already show: a group of binders gets
   one hint, a line at most [max_per_line], and a variable whose name and type
   were already shown in the same declaration none. *)
type hints = {
  document : Workspace.document;
  options : options;
  binders : (int, site) Hashtbl.t;
  shown : (int * string * string, unit) Hashtbl.t;
  grouped : (int, unit) Hashtbl.t;
  per_line : (int, int) Hashtbl.t;
  mutable found : (int * Json.t) list;  (** By the offset after the binder. *)
  mutable count : int;
}

let enabled options = function
  | Pattern -> options.pattern_variables
  | Binding -> options.let_bindings

let add_hint hints ~group ~shows ~stop type_ =
  let position =
    Index.position (Workspace.positions hints.document) ~offset:stop
  in
  let line = position.#line in
  let on_line =
    Option.value ~default:0 (Hashtbl.find_opt hints.per_line line)
  in
  if on_line < max_per_line && hints.count < max_hints then (
    hints.count <- hints.count + 1;
    Hashtbl.replace hints.per_line line (on_line + 1);
    Hashtbl.replace hints.shown shows ();
    Hashtbl.replace hints.grouped group ();
    hints.found <-
      (stop, inlay_hint hints.options position type_) :: hints.found)

(* Hint the type of the binder at the bytes [start] to [stop], if a reader
   cannot see it. *)
let consider hints (symbol : Navigation.symbol) ~start ~stop type_ =
  match Hashtbl.find_opt hints.binders start with
  | Some { category; declaration; group } ->
      let bytes = Source.bytes (Workspace.source hints.document) in
      let shows = (declaration, symbol.name, type_) in
      if
        enabled hints.options category
        && (category = Binding || symbol.kind = Navigation.Variable)
        && (not (annotated bytes stop))
        && (not (Hashtbl.mem hints.shown shows))
        && not (Hashtbl.mem hints.grouped group)
      then add_hint hints ~group ~shows ~stop type_
  | None -> ()

(* The types of binders a reader cannot see, at their binding sites, within
   the requested range: see [sites]. *)
let inlay_hints ?(options = default_options) index document params =
  let first, last =
    Edits.selection_offsets document
      (Edits.selected_range (Wire.required params "range"))
      ~error:"invalid UTF-16 inlay hint position"
  in
  let hints =
    {
      document;
      options;
      binders =
        (match Workspace.syntax document with
        | Ok syntax -> sites syntax
        | Error _ -> Hashtbl.create 0);
      shown = Hashtbl.create 64;
      grouped = Hashtbl.create 64;
      per_line = Hashtbl.create 64;
      found = [];
      count = 0;
    }
  in
  let length = Source.length (Workspace.source document) in
  let seen = Hashtbl.create 64 in
  List.iter
    (fun ({ symbol; _ } : Navigation.occurrence) ->
      match symbol with
      | { site = Some site; type_ = Some type_; _ } ->
          let start = site.site_start in
          let stop = start + site.site_length in
          if
            (* Error recovery checks the document with failed declarations
               blanked, which keeps every byte position. *)
            Source.length site.source = length
            && start >= first && stop <= last
            && not (Hashtbl.mem seen start)
          then (
            Hashtbl.add seen start ();
            consider hints symbol ~start ~stop type_)
      | _ -> ())
    (Navigation.occurrences index);
  hints.found
  |> List.sort (fun (left, _) (right, _) -> Int.compare left right)
  |> List.map snd |> Json.array

(* The line of a published diagnostic. *)
let line diagnostic =
  Option.bind
    (Wire.member_at diagnostic [ "range"; "start"; "line" ])
    Json.integer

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
    match Wire.member_at symbol [ "location"; "range"; "start" ] with
    | None -> None
    | Some start -> (
        let field name = Option.bind (Json.member start name) Json.integer in
        match field "character" with
        | Some 0 -> field "line"
        | Some _ | None -> None)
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
    let failed =
      List.exists
        (fun diagnostic ->
          severity diagnostic = 1 && Option.exists within (line diagnostic))
        published
    in
    let holes = List.length (List.filter within goal_lines) in
    let title =
      if holes > 0 then
        Printf.sprintf "◯ %d goal%s" holes (if holes = 1 then "" else "s")
      else if failed then "✗ does not check"
      else "✓ checks"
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
