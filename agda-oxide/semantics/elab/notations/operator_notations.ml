let parsing_notations scope part =
  let annotate entity (notation : Mixfix.notation) =
    match entity with
    | Session.Notation syntax when notation.parts.(0) = part ->
        let binders =
          List.concat_map (fun (_, _, binders, _) -> binders) syntax.plan
        in
        Mixfix.with_binding_holes notation binders
    | _ -> notation
  in
  Scope.notations ~annotate scope part

(* The operators a name part may belong to: those in scope, and local
   variables whose names have holes. *)
let notations_of e ctx part =
  let scoped = parsing_notations e.Session.scope part in
  match e.field_notations with
  | [] ->
      List.filter_map
        (fun candidate ->
          if String.contains candidate '_' then
            match Mixfix.notation candidate Mixfix.default_fixity with
            | Some notation when Array.exists (String.equal part) notation.parts
              ->
                Some notation
            | _ -> None
          else None)
        ctx.Context.names
      @ scoped
  | fixed ->
      let mentions (notation : Mixfix.notation) =
        Array.exists (String.equal part) notation.parts
      in
      let incompatible (notation : Mixfix.notation) (other : Mixfix.notation) =
        Term.tick e.core;
        String.equal notation.name other.name && notation.fixity <> other.fixity
      in
      let rec field candidate telescope = function
        | [] -> Mixfix.notation candidate Mixfix.default_fixity
        | (anchor, (notation : Mixfix.notation)) :: rest ->
            Term.tick e.core;
            if anchor == telescope && String.equal candidate notation.name then
              if List.exists (incompatible notation) scoped then
                Mixfix.notation notation.name Scope.conflicting
              else Some notation
            else field candidate telescope rest
      in
      let rec named name = function
        | [] -> false
        | (notation : Mixfix.notation) :: rest ->
            Term.tick e.core;
            String.equal name notation.name || named name rest
      in
      let rec visible found names telescope =
        match (names, telescope) with
        | name :: names, _ :: tail ->
            Term.tick e.core;
            if String.contains name '_' && not (named name found) then
              match field name telescope fixed with
              | Some notation when mentions notation ->
                  visible (notation :: found) names tail
              | _ -> visible found names tail
            else visible found names tail
        | [], [] -> found
        | _ -> raise (Term.Internal "operator telescope")
      in
      let locals = visible [] ctx.names ctx.telescope in
      let scoped =
        List.filter
          (fun (notation : Mixfix.notation) -> not (named notation.name locals))
          scoped
      in
      List.rev_append locals scoped

(* A notation of a [syntax] declaration has no sections: as in Agda's
   [notaIsOperator], only an operator's own name can be written with open
   holes. *)
let operator_name scope (notation : Mixfix.notation) =
  match Scope.find scope notation.name with
  | Some { entity = Session.Notation _; _ } -> false
  | _ -> true

(* [_∙] and [∙_] are a part of an operator written with the hole on that side
   left open: its first part for the former, its last for the latter. *)
let opening ~qualified scope (lookup @ local) name =
  let size = String.length name in
  let candidates side part =
    List.filter
      (fun (notation : Mixfix.notation) ->
        let parts = notation.parts in
        operator_name scope notation
        &&
        match side with
        | Mixfix.Before -> notation.leading && String.equal parts.(0) part
        | Mixfix.After ->
            notation.trailing
            && ((not qualified) || Array.length parts = 1)
            && String.equal parts.(Array.length parts - 1) part
        | Mixfix.Within _ -> false)
      (lookup part)
  in
  let found side part =
    match candidates side part with
    | [] -> None
    | notations -> Some (side, part, notations)
  in
  if size < 2 then None
  else if name.[0] = '_' then
    found Mixfix.Before (String.sub name 1 (size - 1)) [@nontail]
  else if name.[size - 1] = '_' then
    found Mixfix.After (String.sub name 0 (size - 1)) [@nontail]
  else None

let qualified_opening scope name =
  opening ~qualified:true scope (Scope.notations scope) name

(* A joined section spells consecutive operator parts with open holes.
   Leading and trailing empty pieces stand for the outer holes. A single
   part with one outer hole is handled by [opening]. *)
let joined ~qualified scope (lookup @ local) name =
  let pieces = String.split_on_char '_' name in
  let leading = String.equal (List.hd pieces) "" in
  let trailing = String.equal (List.nth pieces (List.length pieces - 1)) "" in
  let inner = List.filter (fun piece -> not (String.equal piece "")) pieces in
  let expected =
    List.length inner + (if leading then 1 else 0) + if trailing then 1 else 0
  in
  match inner with
  | first :: _ :: _ when List.length pieces = expected -> (
      let spelled = Array.of_list inner in
      let size = Array.length spelled in
      let follows (notation : Mixfix.notation) =
        let parts = notation.parts in
        let rec from start offset =
          offset = size
          || String.equal parts.(start + offset) spelled.(offset)
             && from start (offset + 1)
        in
        let fits start =
          ((not leading) || (start = 0 && notation.leading))
          && ((not trailing)
             || (start + size = Array.length parts && notation.trailing))
          && from start 0
        in
        let rec at start =
          start + size <= Array.length parts && (fits start || at (start + 1))
        in
        (* A qualifier selects the first part. Accept a joined spelling
           when it carries every delimiter, never a qualified suffix. *)
        if qualified then size = Array.length parts && fits 0 else at 0
      in
      match
        List.filter
          (fun notation -> follows notation && operator_name scope notation)
          (lookup first)
      with
      | [] -> None
      | notations -> Some (pieces, notations))
  | _ -> None

let qualified_operator (expr : Parse.expr) =
  expr.first <> expr.last && match expr.form with Ident -> true | _ -> false

let operator_scope e origin =
  if qualified_operator origin then Session.qualifier e origin
  else Some e.Session.scope

let constructor_notations e scope =
  List.filter (fun (notation : Mixfix.notation) ->
      Term.tick e.Session.core;
      match Scope.find scope notation.name with
      | Some entry -> (
          match Session.alias_target entry.entity with
          | Session.Constructors _ | Session.Synonym _
          | Session.Notation { target = Session.Constructors _; _ } ->
              true
          | _ -> false)
      | _ -> false)

let scoped_notations ~constructors e ctx part =
  if constructors then
    constructor_notations e e.Session.scope (Scope.notations e.scope part)
  else notations_of e ctx part

let qualified_notations ~constructors e scope name =
  parsing_notations scope name
  |> List.filter (fun (notation : Mixfix.notation) ->
         String.equal notation.parts.(0) name)
  |> fun notations ->
  if constructors then constructor_notations e scope notations else notations

let add_tails e tails candidates =
  List.fold_left
    (fun tails (notation : Mixfix.notation) ->
      let mutable found = tails in
      for part = 1 to Array.length notation.parts - 1 do
        Term.tick e.Session.core;
        found <- Session.Spellings.add notation.parts.(part) found
      done;
      found)
    tails candidates

(* The first part can introduce plain delimiters from a module that was
   never opened. Limit them to this sequence of operands. *)
let (qualified_tails @ portable) ?(constructors = false) e
    (atoms : Parse.expr list) =
  List.fold_left
    (fun tails atom ->
      if not (qualified_operator atom) then tails
      else
        match Session.qualifier e atom with
        | None -> tails
        | Some scope ->
            let name = Session.text e atom.last in
            let candidates = qualified_notations ~constructors e scope name in
            let candidates =
              if
                constructors || candidates <> []
                || String.length name < 2
                || name.[0] <> '_'
                || Scope.find scope name <> None
              then candidates
              else
                match qualified_opening scope name with
                | Some (_, _, notations) -> notations
                | None -> []
            in
            add_tails e tails candidates)
    (Session.Spellings.of_list [])
    atoms

let infix_pair e entry =
  List.find_opt
    (fun pair ->
      Term.tick e.Session.core;
      pair.Session.combined == entry)
    e.infix_pairs

let selected_infix e token (entry : Session.entity Scope.entry) =
  match entry.entity with
  | Session.Ambiguous _ when Scope.is_conflicting entry.fixity -> (
      match infix_pair e entry with
      | Some pair ->
          Option.value
            (Session.Ids.find_opt pair.Session.selections token)
            ~default:entry.entity
      | None -> entry.entity)
  | _ -> entry.entity

let fixity_error e token name =
  Session.fail e token
    ("the operator part " ^ name
   ^ " belongs to declarations with different precedence levels or \
      associativity")

let conflicting (n : Mixfix.notation) = Scope.is_conflicting n.fixity

(* Ignore a conflict only when its unqualified spelling is impossible.
   Spaces need no token. Joined sections may supply several parts. *)
let possible e atoms (notation : Mixfix.notation) =
  let present part =
    part = " "
    || List.exists
         (fun (atom : Parse.expr) ->
           Term.tick e.Session.core;
           match atom.form with
           | Parse.Ident when atom.first = atom.last ->
               let name = Session.text e atom.last in
               Term.charge e.core (String.length name);
               name = part
               || String.contains name '_'
                  && List.mem part (String.split_on_char '_' name)
           | _ -> false)
         atoms
  in
  (not (conflicting notation)) || Array.for_all present notation.parts
