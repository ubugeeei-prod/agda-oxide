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

(* In patterns [_∙] is a variable, so sections are off. *)
let classify ?(atoms = []) ?(retry = false) ?(parts = [])
    ?(constructors = false) ~tails ~sections e ctx (atom : Parse.expr) =
  match atom.form with
  | Parse.Ident when atom.first = atom.last -> (
      let name = Session.text e atom.first in
      if Context.lookup ctx name >= 0 && not (List.memq atom parts) then
        Mixfix.Atom atom
      else if
        Scope.find e.Session.scope name <> None && not (List.memq atom parts)
      then Mixfix.Atom atom
      else
        match scoped_notations ~constructors e ctx name with
        | notations when List.exists conflicting notations -> (
            let remaining =
              if sections && (not constructors) && atoms <> [] then
                List.filter (possible e atoms) notations
              else notations
            in
            match remaining with
            | [] when Session.Spellings.mem name tails ->
                Mixfix.Part (atom, name, [])
            | _ :: _ when not (List.exists conflicting remaining) ->
                Mixfix.Part (atom, name, remaining)
            | [ notation ]
              when retry && notation.leading && notation.trailing
                   && Array.length notation.parts = 1
                   && Context.lookup ctx notation.name < 0 ->
                Mixfix.Part (atom, name, remaining)
            | _ -> fixity_error e atom.first name)
        | [] when Session.Spellings.mem name tails ->
            Mixfix.Part (atom, name, [])
        | [] -> (
            match
              if sections then
                opening ~qualified:false e.scope (notations_of e ctx) name
              else None
            with
            | Some (side, part, notations) ->
                Mixfix.Opening (side, atom, part, notations)
            | None -> (
                match
                  if sections then
                    joined ~qualified:false e.scope (notations_of e ctx) name
                  else None
                with
                | Some (parts, notations) ->
                    Mixfix.Joined (atom, parts, notations)
                | None
                  when sections
                       && (not (Session.Spellings.is_empty tails))
                       && String.contains name '_' ->
                    (* A qualified head supplies the notation. Empty candidates
                       prevent the suffix from starting an application. *)
                    let pieces = String.split_on_char '_' name in
                    let rec suffix = function
                      | [] | [ "" ] -> true
                      | part :: rest ->
                          Term.tick e.core;
                          part <> ""
                          && Session.Spellings.mem part tails
                          && suffix rest
                    in
                    if suffix pieces then Mixfix.Joined (atom, pieces, [])
                    else Mixfix.Atom atom
                | None -> Mixfix.Atom atom))
        | notations -> Mixfix.Part (atom, name, notations))
  | Parse.Ident -> (
      match Session.qualifier e atom with
      | None -> Mixfix.Atom atom
      | Some scope -> (
          let part = Session.text e atom.last in
          if Scope.find scope part <> None && not (List.memq atom parts) then
            Mixfix.Atom atom
          else
            let check_fixity notations =
              List.iter
                (fun (notation : Mixfix.notation) ->
                  if Scope.is_conflicting notation.fixity then
                    Session.fail e atom.first
                      "conflicting fixities for a qualified operator")
                notations
            in
            match qualified_notations ~constructors e scope part with
            | [] when not sections -> Mixfix.Atom atom
            | [] -> (
                match qualified_opening scope part with
                | Some (side, part, notations) ->
                    check_fixity notations;
                    if side = Mixfix.Before then
                      Mixfix.Qualified_opening (atom, part, notations)
                    else Mixfix.Opening (side, atom, part, notations)
                | None when not (String.contains part '_') -> Mixfix.Atom atom
                | None -> (
                    match
                      joined ~qualified:true scope (Scope.notations scope) part
                    with
                    | Some (pieces, notations) ->
                        check_fixity notations;
                        Mixfix.Joined (atom, pieces, notations)
                    | None -> Mixfix.Atom atom))
            | notations ->
                check_fixity notations;
                Mixfix.Qualified_part (atom, part, notations)))
  | _ -> Mixfix.Atom atom

(* A token that is a name in scope and also a part of an operator in scope
   can be read either way: with [+] a constructor and [_+_] an operator,
   [a + b] is the operator applied or [a] applied to [+] and [b]. *)
let dual ~recover ~constructors ~tails e ctx (atom : Parse.expr) =
  match atom.form with
  | Parse.Ident when atom.first = atom.last ->
      let name = Session.text e atom.first in
      if Context.lookup ctx name >= 0 then
        (not constructors) && Session.Spellings.mem name tails
      else
        Scope.find e.Session.scope name <> None
        && (Session.Spellings.mem name tails
           ||
           if constructors then
             constructor_notations e e.scope (Scope.notations e.scope name)
             <> []
           else
             Scope.notations e.scope name <> []
             || (e.field_notations <> [] && notations_of e ctx name <> [])
             || recover && String.contains name '_'
                &&
                match
                  joined ~qualified:false e.scope (notations_of e ctx) name
                with
                | None -> false
                | Some (pieces, ops) ->
                    (* ⟦_⟧ may open ⟦_⟧ x ↘ y when ↘ was stranded. *)
                    let written = Session.Spellings.of_list pieces in
                    List.exists
                      (fun (op : Mixfix.notation) ->
                        Term.tick e.core;
                        Array.exists
                          (fun part ->
                            Term.tick e.core;
                            (not (Session.Spellings.mem part written))
                            && Session.Spellings.mem part tails)
                          op.parts)
                      ops)
  | Parse.Ident -> (
      match Session.qualifier e atom with
      | None -> false
      | Some scope ->
          let part = Session.text e atom.last in
          Scope.find scope part <> None
          && qualified_notations ~constructors e scope part <> [])
  | _ -> false

(* Other readings take some tokens as name parts instead of atoms. *)
let (readings @ portable) ?(recover = false)
    ?(tails = Session.Spellings.of_list []) ?(constructors = false) ~sections e
    ctx (atoms : Parse.expr list) =
  let parse parts =
    List.map (classify ~atoms ~parts ~constructors ~tails ~sections e ctx) atoms
    |> Array.of_list |> Mixfix.resolve |> Result.to_option
  in
  let rec subsets = function
    | [] -> [ [] ]
    | atom :: rest ->
        let without = subsets rest in
        without @ List.map (fun parts -> atom :: parts) without
  in
  let tries required optional =
    List.filter_map
      (fun parts ->
        if parts = [] && required = [] then None else parse (required @ parts))
      (subsets optional)
  in
  match List.filter (dual ~recover ~constructors ~tails e ctx) atoms with
  | [] -> []
  | duals when List.length duals <= 4 -> tries [] duals
  | _ when constructors -> raise (Term.Resource_exhausted Term.Steps)
  | duals -> (
      let classify_choice atom =
        let shared = dual ~recover ~constructors:false ~tails e ctx atom in
        let parts = if shared then [ atom ] else [] in
        (classify ~atoms ~parts ~tails ~sections e ctx atom, shared)
      in
      let tokens = Array.of_list (List.map classify_choice atoms) in
      let step () = Term.tick e.Session.core in
      let fixed =
        if Mixfix.all_delimiters_required ~step tokens then
          Result.to_option (Mixfix.resolve (Array.map fst tokens))
        else None
      in
      match fixed with
      | Some tree -> [ tree ]
      | None ->
          let required = Mixfix.forced_binding_heads ~step tokens in
          let ids = Session.Ids.create (List.length required) in
          List.iter
            (fun atom -> Session.Ids.add ids atom.Parse.first ())
            required;
          let optional =
            List.filter
              (fun atom -> not (Session.Ids.mem ids atom.Parse.first))
              duals
          in
          if List.length optional <= 4 then tries required optional
          else
            Session.fail e (List.hd duals).first
              "too many names here are also parts of operators")

(* The resolved name includes its holes. Only an unqualified operator
   can be shadowed by a variable in the local context. *)
let operator_entry e ctx name origin =
  if qualified_operator origin then
    Option.bind (Session.qualifier e origin) (fun scope ->
        Scope.find scope name)
  else if Context.lookup ctx name < 0 then Scope.find e.Session.scope name
  else None

let notation_entry e ctx name origin =
  match operator_entry e ctx name origin with
  | Some { Scope.entity = Session.Notation _; _ } as entry -> entry
  | _ -> None

(* A prefix part may itself be bound in [Σ[ ∂ ∈ A ] B]. Only accept
   a retry if that exact token fills a declared binder hole. *)
let syntax_binds e ctx atom tree =
  let binds name origin arguments =
    match notation_entry e ctx name origin with
    | Some { entity = Session.Notation notation; _ } ->
        let rec find index = function
          | [] -> false
          | Mixfix.Leaf token :: _ when token == atom ->
              List.exists
                (fun (_, _, binders, _) -> List.mem index binders)
                notation.Session.plan
          | _ :: rest -> find (index + 1) rest
        in
        find 0 arguments
    | _ -> false
  in
  let rec visit tree =
    Term.tick e.Session.core;
    Term.enter e.core;
    let found =
      match tree with
      | Mixfix.Operator (name, origin, arguments) ->
          binds name origin arguments || List.exists visit arguments
      | Mixfix.Apply (head, arguments) ->
          visit head || List.exists visit arguments
      | Mixfix.Section (_, _, _, arguments)
      | Mixfix.Section_ends (_, _, _, arguments)
      | Mixfix.Section_holes (_, _, _, arguments) ->
          List.exists visit arguments
      | Mixfix.Leaf _ | Mixfix.Section_operand _ -> false
    in
    Term.restore_depth e.core (Term.depth e.core - 1);
    found
  in
  visit tree

(* A non-associative neighbour can rule out one of two precedence levels.
   Reparse the entire sequence at each level. A second conflict, two
   parses or no parse still rejects the application. *)
let resolve_infix e ctx tails atoms (atom : Parse.expr) name
    (notation : Mixfix.notation) =
  let conflict () = fixity_error e atom.first name in
  match
    Option.bind (Scope.find e.Session.scope notation.name) (infix_pair e)
  with
  | None -> conflict ()
  | Some pair -> (
      let trial (entry : Session.entity Scope.entry) =
        let candidate =
          Option.get (Mixfix.notation notation.name entry.fixity)
        in
        let classify_one token =
          if token == atom then Mixfix.Part (token, name, [ candidate ])
          else classify ~atoms ~tails ~sections:true e ctx token
        in
        let tokens = Array.of_list (List.map classify_one atoms) in
        match Mixfix.resolve tokens with
        | Ok _ -> Some (tokens, entry.entity)
        | Error _ -> None
      in
      match (trial pair.Session.earlier, trial pair.later) with
      | Some (tokens, chosen), None | None, Some (tokens, chosen) ->
          (match Session.Ids.find_opt pair.selections atom.first with
          | Some prior when prior != chosen -> conflict ()
          | Some _ -> ()
          | None -> Session.Ids.add pair.selections atom.first chosen);
          tokens
      | _ -> conflict ())

let (resolve_operators @ portable) ?(sections = true) ?(constructors = false) e
    ctx (atoms : Parse.expr list) =
  let tails = qualified_tails ~constructors e atoms in
  let tokens =
    let retry = sections && (not constructors) && e.Session.infix_pairs <> [] in
    let token = classify ~atoms ~retry ~constructors ~tails ~sections e ctx in
    let tokens = Array.of_list (List.map token atoms) in
    if not retry then tokens
    else
      let rec conflict i =
        if i = Array.length tokens then tokens
        else
          match tokens.(i) with
          | Mixfix.Part (atom, name, [ notation ])
            when Scope.is_conflicting notation.fixity ->
              resolve_infix e ctx tails atoms atom name notation
          | _ -> conflict (i + 1)
      in
      conflict 0
  in
  let ambiguous () =
    Session.fail e (List.hd atoms).first
      "ambiguous: a name here is also a part of an operator, and the sequence \
       can be read either way"
  in
  let resolved =
    match Mixfix.resolve tokens with
    | Error position when position > 0 && sections && not constructors -> (
        match tokens.(position - 1) with
        | Mixfix.Part (atom, _, _) -> (
            let copy = Array.copy tokens in
            copy.(position - 1) <- Mixfix.Atom atom;
            match Mixfix.resolve copy with
            | Ok tree when syntax_binds e ctx atom tree -> Ok tree
            | _ -> Error position)
        | _ -> Error position)
    | result -> result
  in
  match resolved with
  | Ok tree ->
      (* In an expression a second reading makes the sequence ambiguous.
         Patterns are read with names as names; a clause head looks at the
         other readings itself. *)
      if sections && readings ~tails ~constructors ~sections e ctx atoms <> []
      then ambiguous ();
      tree
  | Error position -> (
      (* A delimiter in a multipart name can also be a standalone name.
         If the name-first reading left a multipart token stranded, try
         the same bounded alternatives as for qualified delimiters.
         Keep ordinary constructor patterns on the name-first grammar. *)
      let alternatives parts = function
        | Mixfix.Part (_, _, candidates) | Mixfix.Joined (_, _, candidates) ->
            List.fold_left
              (fun parts (notation : Mixfix.notation) ->
                Term.tick e.core;
                if Array.length notation.parts <= 1 then parts
                else
                  (* A local binder can also share the first part.
                     A stranded later delimiter identifies the opening. *)
                  Array.fold_left
                    (fun names part ->
                      Term.tick e.core;
                      Session.Spellings.add part names)
                    parts notation.parts)
              parts candidates
        | _ -> parts
      in
      let tails =
        if constructors then tails
        else Array.fold_left alternatives tails tokens
      in
      match
        if Session.Spellings.is_empty tails then []
        else
          readings
            ~recover:(sections && not constructors)
            ~tails ~constructors ~sections e ctx atoms
      with
      | [ tree ] -> tree
      | [] ->
          let atom =
            match tokens.(position) with
            | Mixfix.Atom atom
            | Mixfix.Part (atom, _, _)
            | Mixfix.Qualified_part (atom, _, _)
            | Mixfix.Qualified_opening (atom, _, _)
            | Mixfix.Opening (_, atom, _, _)
            | Mixfix.Joined (atom, _, _) ->
                atom
          in
          Session.fail e atom.first "could not parse this operator application"
      | _ -> ambiguous ())
