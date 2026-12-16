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
  let member fields name = Json.object_member fields name in
  match options with
  | Some (Json.Object fields) -> (
      match member fields "ag2o" with
      | Some (Json.Object ag2o) -> (
          match member ag2o "inlayHints" with
          | Some (Json.Object hints) ->
              let flag name default =
                match member hints name with
                | Some (Json.Bool value) -> value
                | _ -> default
              in
              {
                pattern_variables =
                  flag "patternVariables" default_options.pattern_variables;
                let_bindings = flag "letBindings" default_options.let_bindings;
                implicit_arguments =
                  flag "implicitArguments" default_options.implicit_arguments;
                max_length =
                  (match
                     Option.bind (member hints "maxLength") Json.integer
                   with
                  | Some length when length >= 4 && length <= 1000 -> length
                  | _ -> default_options.max_length);
              }
          | _ -> default_options)
      | _ -> default_options)
  | _ -> default_options

type category = Pattern | Binding

(* A binder that may get a hint: its category, the top-level declaration
   it belongs to, and the group of binders it shares one hint with. *)
type site = { category : category; declaration : int; group : int }

(* The binders whose types a reader cannot see: variables inside
   constructor patterns and with-patterns, unannotated lambda binders, and
   let or where definitions without a signature. A clause's top-level
   variable patterns are not among them: the signature above shows their
   types. Nothing inside a type signature is. *)
let sites syntax =
  let tokens = Parse.tokens syntax in
  let table = Hashtbl.create 64 in
  let groups = ref 0 in
  let group () =
    incr groups;
    !groups
  in
  let add ~declaration ~group category token =
    if Lex.kind tokens token = Lex.Name then
      Hashtbl.replace table (Lex.token tokens token).#start
        { category; declaration; group }
  in
  (* Every name token of a pattern, in one group. *)
  let pattern ~declaration (expr : Parse.expr) =
    let group = group () in
    for token = expr.first to expr.last do
      add ~declaration ~group Pattern token
    done
  in
  let rec expression ~declaration (expr : Parse.expr) =
    match expr.form with
    | Parse.Lambda (bindings, body) ->
        let group = group () in
        List.iter
          (fun (binding : Parse.binding) ->
            if Option.is_none binding.type_ then
              List.iter (add ~declaration ~group Pattern) binding.names)
          bindings;
        expression ~declaration body
    | Parse.Let (declarations, body) ->
        block ~declaration declarations;
        expression ~declaration body
    | Parse.Ext_lambda (_, clauses) ->
        List.iter
          (fun (clause : Parse.lam_clause) ->
            List.iter (pattern ~declaration) clause.patterns;
            Option.iter (expression ~declaration) clause.body)
          clauses
    | Parse.Raw_app items -> List.iter (expression ~declaration) items
    | Parse.Paren inner | Parse.Braces inner | Parse.Double_braces inner ->
        expression ~declaration inner
    | _ -> ()
  (* Local definitions: one without a signature in its block is a binding
     whose type is not written. *)
  and block ~declaration declarations =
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
    List.iter
      (fun (item : Parse.declaration) ->
        match item.decl with
        | Parse.Clause clause ->
            (match clause.lhs.form with
            | Parse.Ident
              when not (Hashtbl.mem signed (Lex.text tokens clause.lhs.first))
              ->
                add ~declaration ~group:(group ()) Binding clause.lhs.first
            | _ -> ());
            clause_ ~declaration clause
        | _ -> ())
      declarations
  and clause_ ~declaration (clause : Parse.clause) =
    (match clause.lhs.form with
    | Parse.Raw_app (_ :: arguments) ->
        List.iter
          (fun (argument : Parse.expr) ->
            match argument.form with
            | Parse.Ident | Parse.Underscore -> ()
            | Parse.Braces { form = Parse.Ident; _ }
            | Parse.Double_braces { form = Parse.Ident; _ } ->
                ()
            | _ -> pattern ~declaration argument)
          arguments
    | _ -> ());
    List.iter (pattern ~declaration) clause.with_patterns;
    Option.iter (expression ~declaration) clause.rhs;
    match clause.where_ with
    | Some (Parse.Local_where body) -> block ~declaration body
    | Some (Parse.Named_where { body; _ }) -> block ~declaration body
    | None -> ()
  in
  let rec top declarations =
    List.iter
      (fun (item : Parse.declaration) ->
        match item.decl with
        | Parse.Clause clause -> clause_ ~declaration:item.token clause
        | Parse.Module { body; _ } | Parse.Block (_, body) -> top body
        | _ -> ())
      declarations
  in
  top (Parse.declarations syntax);
  table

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

(* The types of binders a reader cannot see, at their binding sites, within
   the requested range: see [sites]. A group of binders gets one hint, a line
   at most [max_per_line], and a variable whose name and type were already
   shown in the same declaration none. *)
let inlay_hints ?(options = default_options) index document params =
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
  let sites =
    match Workspace.syntax document with
    | Ok syntax -> sites syntax
    | Error _ -> Hashtbl.create 0
  in
  let enabled = function
    | Pattern -> options.pattern_variables
    | Binding -> options.let_bindings
  in
  let seen = Hashtbl.create 64 in
  let shown = Hashtbl.create 64 in
  let grouped = Hashtbl.create 64 in
  let lines = Hashtbl.create 64 in
  let hints = ref [] and count = ref 0 in
  List.iter
    (fun ({ symbol; _ } : Navigation.occurrence) ->
      match symbol with
      | { kind; site = Some site; type_ = Some type_; name; _ }
      (* Error recovery checks the document with failed declarations
           blanked, which keeps every byte position. *)
        when Source.length site.source = String.length bytes
             && site.site_start >= first
             && site.site_start + site.site_length <= last
             && not (Hashtbl.mem seen site.site_start) -> (
          Hashtbl.add seen site.site_start ();
          match Hashtbl.find_opt sites site.site_start with
          | Some { category; declaration; group }
            when enabled category
                 && (category = Binding || kind = Navigation.Variable)
                 && (not (written (site.site_start + site.site_length)))
                 && (not (Hashtbl.mem shown (declaration, name, type_)))
                 && not (Hashtbl.mem grouped group) ->
              let stop = site.site_start + site.site_length in
              let position =
                Index.position (Workspace.positions document) ~offset:stop
              in
              let line = position.#line in
              let on_line =
                Option.value ~default:0 (Hashtbl.find_opt lines line)
              in
              if on_line < max_per_line && !count < max_hints then (
                incr count;
                Hashtbl.replace lines line (on_line + 1);
                Hashtbl.replace shown (declaration, name, type_) ();
                Hashtbl.replace grouped group ();
                let text, tooltip =
                  label ~length:options.max_length (": " ^ type_)
                in
                hints :=
                  ( stop,
                    Wire.object_
                      ([
                         ( "position",
                           Wire.point position.#line position.#character );
                         ("label", Json.string text);
                         ("kind", Json.int 1);
                         ("paddingLeft", Json.bool true);
                       ]
                      @
                      match tooltip with
                      | Some full -> [ ("tooltip", Json.string full) ]
                      | None -> []) )
                  :: !hints)
          | _ -> ())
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
