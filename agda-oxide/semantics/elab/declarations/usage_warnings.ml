(* WARNING_ON_USAGE and WARNING_ON_IMPORT attach a message to a definition or
   to the module. A client reports it only where the name could occur. *)

(* Include qualified uses, pragma bodies and renaming sources. Looking
   through trivia is conservative, since a match keeps the refusal. *)
let mentions (e : Session.state) name =
  let source = Lex.source e.tokens in
  let bytes = Source.bytes source in
  let length = String.length name and limit = String.length bytes in
  (* Charge the eight-byte scan and each bounded slice comparison. *)
  Term.charge e.core ((limit + 7) lsr 3);
  let rec search start =
    let i = Scan.swar bytes name.[0] ~start ~length:(limit - start) in
    i < limit
    &&
    (Term.tick e.core;
     Source.equal_slice source ~start:i (Source.of_string name) ~other_start:0
       ~length
     || search (i + 1))
  in
  search 0

(* Whether any of several names occurs, in one pass over the source.
   Charge that pass once and each comparison at a matching first byte.
   Without a match this saves one scan charge per further name. *)
let mentions_any (e : Session.state) = function
  | [] -> false
  | [ name ] -> mentions e name
  | names when List.exists (fun name -> String.length name = 0) names ->
      List.exists (mentions e) names
  | names ->
      let source = Lex.source e.tokens in
      let bytes = Source.bytes source in
      let limit = String.length bytes in
      let starts = Array.make 256 [] in
      List.iter
        (fun name ->
          let first = Char.code name.[0] in
          starts.(first) <- Source.of_string name :: starts.(first))
        names;
      Term.charge e.core ((limit + 7) lsr 3);
      let rec search start =
        start < limit
        && (List.exists
              (fun name ->
                Term.tick e.core;
                Source.equal_slice source ~start name ~other_start:0
                  ~length:(Source.length name))
              starts.(Char.code bytes.[start])
           || search (start + 1))
      in
      search 0

let possible e = function
  | Interface.No_usage -> false
  | Undecided -> true
  | Ordinary names -> mentions_any e names

(* All local warning pragmas share the same source. Inspect it just
   once, including notation and renamings following the final pragma. *)
let finish (e : Session.state) =
  let view = e.session.view in
  if
    Interface.has_local_spellings view
    && (mentions e "syntax" || mentions e "renaming")
  then Interface.note_usage_warning view None

let plain_spelling (e : Session.state) name (entry : Session.entity Scope.entry)
    =
  match entry.entity with
  | Session.Global { id; prefix = 0; parameters = 0; reexported = false }
    when e.file_scope && e.nesting = 0
         && String.length name > 0
         && String.length name <= 64
         && String.for_all
              (function
                | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' -> true | _ -> false)
              name -> (
      let global = Term.global e.core id in
      match global.definition with
      | (Term.Axiom | Term.Function _)
        when String.equal global.name (Session.qualified e name) ->
          Some name
      | _ -> None)
  | _ -> None

let rec attach (e : Session.state) message entity =
  let warn id = Interface.warn_on_usage e.session.view id message in
  match entity with
  | Session.Global { id; _ } -> warn id
  | Session.Constructors uses ->
      List.iter (fun { Session.constructor; _ } -> warn constructor) uses
  | Session.Synonym candidates ->
      List.iter
        (fun { Session.synonym_warning_id; _ } -> warn synonym_warning_id)
        candidates
  | Session.Ambiguous fields
    when Option.is_some (Session.field_candidates e entity) ->
      List.iter (attach e message) fields
  | _ -> ()

let warn_on_usage (e : Session.state) ctx token body =
  let kind = "WARNING_ON_USAGE" in
  let tokens = Pragma_text.scan body in
  let ({ path; base } as name : Pragma_text.name), next =
    Pragma_text.name_argument e token kind tokens
  in
  let message = Pragma_text.message_argument e token kind tokens next in
  let note = Interface.note_usage_warning e.session.view in
  if path = [] && Context.lookup ctx base >= 0 then (
    note None;
    Session.warn e token UselessPragma ("Not a defined name: " ^ base))
  else
    let entry =
      Option.bind (Scope.find_module e.scope path) (fun scope ->
          Scope.find scope base)
    in
    let spelling =
      if path = [] && ctx.level = 0 then
        Option.bind entry (plain_spelling e base)
      else None
    in
    note spelling;
    match entry with
    | Some { entity; _ } -> attach e message entity
    | None -> Pragma_text.(not_in_scope e token (spelling name))

let warn_on_import (e : Session.state) token body =
  let tokens = Pragma_text.scan body in
  Pragma_text.(
    message_argument e token "WARNING_ON_IMPORT" tokens (first_argument tokens))
  |> Interface.warn_on_import e.session.view
