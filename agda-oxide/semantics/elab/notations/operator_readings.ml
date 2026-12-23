(* How the names of an operator application read: as atoms, or as parts of
   the notations in scope. *)

module Notations = Operator_notations

(* {1 Names} *)

(* A qualified head supplies the notation of a joined suffix such as
   [⟧_⊢_®_]. Empty candidates prevent the suffix from starting an
   application. *)
let joined_suffix (e : Session.state) tails name =
  let rec closes = function
    | [] | [ "" ] -> true
    | part :: rest ->
        Term.tick e.core;
        part <> "" && Session.Spellings.mem part tails && closes rest
  in
  if Session.Spellings.is_empty tails || not (String.contains name '_') then
    None
  else
    let pieces = String.split_on_char '_' name in
    if closes pieces then Some pieces else None

(* A name that is neither in scope nor a part of a notation can join parts
   of one, as a section does. *)
let classify_section ~tails (e : Session.state) ctx (atom : Parse.expr) name =
  let lookup = Notations.notations_of e ctx in
  match Notations.opening ~qualified:false e.scope lookup name with
  | Some (side, part, notations) -> Mixfix.Opening (side, atom, part, notations)
  | None -> (
      match Notations.joined ~qualified:false e.scope lookup name with
      | Some (parts, notations) -> Mixfix.Joined (atom, parts, notations)
      | None -> (
          match joined_suffix e tails name with
          | Some pieces -> Mixfix.Joined (atom, pieces, [])
          | None -> Mixfix.Atom atom))

(* A part of notations whose fixities conflict. Those that the sequence of
   [atoms] cannot spell do not count. With [retry], a lone infix operator
   stands for both of its fixities until [resolve_infix] chooses. *)
let classify_conflict ~atoms ~retry ~constructors ~tails ~sections e ctx
    (atom : Parse.expr) name notations =
  let conflicting = Notations.conflicting in
  let remaining =
    if sections && (not constructors) && atoms <> [] then
      List.filter (Notations.possible e atoms) notations
    else notations
  in
  match remaining with
  | [] when Session.Spellings.mem name tails -> Mixfix.Part (atom, name, [])
  | _ :: _ when not (List.exists conflicting remaining) ->
      Mixfix.Part (atom, name, remaining)
  | [ notation ]
    when retry && notation.Mixfix.leading && notation.trailing
         && Array.length notation.parts = 1
         && Context.lookup ctx notation.name < 0 ->
      Mixfix.Part (atom, name, remaining)
  | _ -> Notations.fixity_error e atom.first name

(* A name after a module qualifier, as in [M.⟦_⟧]. *)
let classify_qualified ~constructors ~sections e scope (atom : Parse.expr) part
    =
  let check_fixity notations =
    if List.exists Notations.conflicting notations then
      Session.fail e atom.first "conflicting fixities for a qualified operator"
  in
  match Notations.qualified_notations ~constructors e scope part with
  | _ :: _ as notations ->
      check_fixity notations;
      Mixfix.Qualified_part (atom, part, notations)
  | [] when not sections -> Mixfix.Atom atom
  | [] -> (
      match Notations.qualified_opening scope part with
      | Some (Mixfix.Before, part, notations) ->
          check_fixity notations;
          Mixfix.Qualified_opening (atom, part, notations)
      | Some (side, part, notations) ->
          check_fixity notations;
          Mixfix.Opening (side, atom, part, notations)
      | None when not (String.contains part '_') -> Mixfix.Atom atom
      | None -> (
          match
            Notations.joined ~qualified:true scope (Scope.notations scope) part
          with
          | Some (pieces, notations) ->
              check_fixity notations;
              Mixfix.Joined (atom, pieces, notations)
          | None -> Mixfix.Atom atom))

(* The token that an atom is in its sequence. A name in scope is an atom
   unless it is one of [parts]. In patterns [_∙] is a variable, so
   [sections] are off. *)
let classify ?(atoms = []) ?(retry = false) ?(parts = [])
    ?(constructors = false) ~tails ~sections e ctx (atom : Parse.expr) =
  match atom.form with
  | Parse.Ident when atom.first = atom.last -> (
      let name = Session.text e atom.first in
      if
        (Context.lookup ctx name >= 0 || Scope.find e.Session.scope name <> None)
        && not (List.memq atom parts)
      then Mixfix.Atom atom
      else
        match Notations.scoped_notations ~constructors e ctx name with
        | [] when Session.Spellings.mem name tails ->
            Mixfix.Part (atom, name, [])
        | [] when sections -> classify_section ~tails e ctx atom name
        | [] -> Mixfix.Atom atom
        | notations when List.exists Notations.conflicting notations ->
            classify_conflict ~atoms ~retry ~constructors ~tails ~sections e ctx
              atom name notations
        | notations -> Mixfix.Part (atom, name, notations))
  | Parse.Ident -> (
      match Session.qualifier e atom with
      | None -> Mixfix.Atom atom
      | Some scope ->
          let part = Session.text e atom.last in
          if Scope.find scope part <> None && not (List.memq atom parts) then
            Mixfix.Atom atom
          else classify_qualified ~constructors ~sections e scope atom part)
  | _ -> Mixfix.Atom atom

(* {1 Readings} *)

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
             Notations.constructor_notations e e.scope
               (Scope.notations e.scope name)
             <> []
           else
             Scope.notations e.scope name <> []
             || e.field_notations <> []
                && Notations.notations_of e ctx name <> []
             || recover && String.contains name '_'
                &&
                match
                  Notations.joined ~qualified:false e.scope
                    (Notations.notations_of e ctx)
                    name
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
          && Notations.qualified_notations ~constructors e scope part <> [])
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
  if Notations.qualified_operator origin then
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
  let conflict () = Notations.fixity_error e atom.first name in
  match
    Option.bind
      (Scope.find e.Session.scope notation.name)
      (Notations.infix_pair e)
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

(* The atoms as names and operator parts. A name that two infix declarations
   share takes the one with which the sequence can be read. *)
let classified ~sections ~constructors ~tails e ctx atoms =
  let retry = sections && (not constructors) && e.Session.infix_pairs <> [] in
  let token = classify ~atoms ~retry ~constructors ~tails ~sections e ctx in
  let tokens = Array.of_list (List.map token atoms) in
  let rec settle index =
    if index = Array.length tokens then tokens
    else
      match tokens.(index) with
      | Mixfix.Part (atom, name, [ notation ])
        when Scope.is_conflicting notation.fixity ->
          resolve_infix e ctx tails atoms atom name notation
      | _ -> settle (index + 1)
  in
  if retry then settle 0 else tokens

(* Read names as names. The part that stops the reading in an expression can
   also be the name that a syntax declaration binds. *)
let read_names_first ~sections ~constructors e ctx tokens =
  match Mixfix.resolve tokens with
  | Error position as stranded when position > 0 && sections && not constructors
    -> (
      match tokens.(position - 1) with
      | Mixfix.Part (atom, _, _) -> (
          let renamed = Array.copy tokens in
          renamed.(position - 1) <- Mixfix.Atom atom;
          match Mixfix.resolve renamed with
          | Ok tree when syntax_binds e ctx atom tree -> Ok tree
          | _ -> stranded)
      | _ -> stranded)
  | result -> result

(* Add the parts of the multipart names that a token can belong to. A local
   binder can also share the first part. A stranded later delimiter
   identifies the opening. *)
let add_parts e parts token =
  let add_part parts part =
    Term.tick e.Session.core;
    Session.Spellings.add part parts
  in
  let add_notation parts (notation : Mixfix.notation) =
    Term.tick e.core;
    if Array.length notation.parts <= 1 then parts
    else Array.fold_left add_part parts notation.parts
  in
  match token with
  | Mixfix.Part (_, _, candidates) | Mixfix.Joined (_, _, candidates) ->
      List.fold_left add_notation parts candidates
  | _ -> parts

let atom_of = function
  | Mixfix.Atom atom
  | Mixfix.Part (atom, _, _)
  | Mixfix.Qualified_part (atom, _, _)
  | Mixfix.Qualified_opening (atom, _, _)
  | Mixfix.Opening (_, atom, _, _)
  | Mixfix.Joined (atom, _, _) ->
      atom

let (resolve_operators @ portable) ?(sections = true) ?(constructors = false) e
    ctx (atoms : Parse.expr list) =
  let tails = Notations.qualified_tails ~constructors e atoms in
  let tokens = classified ~sections ~constructors ~tails e ctx atoms in
  let refuse_ambiguous () =
    Session.fail e (List.hd atoms).first
      "ambiguous: a name here is also a part of an operator, and the sequence \
       can be read either way"
  in
  match read_names_first ~sections ~constructors e ctx tokens with
  | Ok tree ->
      (* In an expression a second reading makes the sequence ambiguous.
         Patterns are read with names as names; a clause head looks at the
         other readings itself. *)
      if sections && readings ~tails ~constructors ~sections e ctx atoms <> []
      then refuse_ambiguous ();
      tree
  | Error position -> (
      (* A delimiter in a multipart name can also be a standalone name.
         If the name-first reading left a multipart token stranded, try
         the same bounded alternatives as for qualified delimiters.
         Keep ordinary constructor patterns on the name-first grammar. *)
      let tails =
        if constructors then tails
        else Array.fold_left (add_parts e) tails tokens
      in
      let recovered =
        if Session.Spellings.is_empty tails then []
        else
          readings
            ~recover:(sections && not constructors)
            ~tails ~constructors ~sections e ctx atoms
      in
      match recovered with
      | [ tree ] -> tree
      | [] ->
          Session.fail e (atom_of tokens.(position)).first
            "could not parse this operator application"
      | _ -> refuse_ambiguous ())
