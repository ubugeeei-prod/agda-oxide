(* Operators. *)

(* The operators a name part may belong to: those in scope, and local
   variables whose names have holes. *)
let notations_of e ctx part =
  let scoped = Scope.notations e.Session.scope part in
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
        Core.tick e.core;
        String.equal notation.name other.name && notation.fixity <> other.fixity
      in
      let rec field candidate telescope = function
        | [] -> Mixfix.notation candidate Mixfix.default_fixity
        | (anchor, (notation : Mixfix.notation)) :: rest ->
            Core.tick e.core;
            if anchor == telescope && String.equal candidate notation.name then
              if List.exists (incompatible notation) scoped then
                Mixfix.notation notation.name Scope.conflicting
              else Some notation
            else field candidate telescope rest
      in
      let rec named name = function
        | [] -> false
        | (notation : Mixfix.notation) :: rest ->
            Core.tick e.core;
            String.equal name notation.name || named name rest
      in
      let rec visible found names telescope =
        match (names, telescope) with
        | name :: names, _ :: tail ->
            Core.tick e.core;
            if String.contains name '_' && not (named name found) then
              match field name telescope fixed with
              | Some notation when mentions notation ->
                  visible (notation :: found) names tail
              | _ -> visible found names tail
            else visible found names tail
        | [], [] -> found
        | _ -> raise (Core.Internal "operator telescope")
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

(* [p_q] is two parts of an operator, one following the other, written with
   the hole between them left open: [,_]] of [[_,_]]. [[_≈_]] of [_[_≈_]]
   leaves the two holes between its three parts open, and [∼⟨_⟩_] of
   [_∼⟨_⟩_] also its last hole: an empty piece at either end stands for the
   operator's outer hole on that side. A single part with an outer hole open
   is an [opening] instead. *)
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

(* Insert references to the binders for the open holes. Their origin is only
   for diagnostics. The spelling remains available to the written operands. *)
let section_ends_operands level left right arguments =
  Mixfix.Section_operand (left, level)
  :: (arguments @ [ Mixfix.Section_operand (right, level + 1) ])

let section_operands level side origin arguments =
  let local = Mixfix.Section_operand (origin, level) in
  let hole =
    match side with
    | Mixfix.Before -> 0
    | Mixfix.After -> List.length arguments
    | Mixfix.Within hole -> hole
  in
  let rec insert index = function
    | rest when index = hole -> local :: rest
    | argument :: rest -> argument :: insert (index + 1) rest
    | [] -> [ local ]
  in
  insert 0 arguments

(* Bind the first of several open holes: the section that remains has the
   inserted operand in place of that hole. *)
let section_first_hole level name origin holes arguments =
  match holes with
  | first :: rest ->
      let arguments =
        section_operands level (Mixfix.Within first) origin arguments
      in
      let rest =
        match rest with
        | [ last ] ->
            Mixfix.Section (Mixfix.Within last, name, origin, arguments)
        | rest -> Mixfix.Section_holes (name, origin, rest, arguments)
      in
      rest
  | [] -> raise (Core.Internal "a section without open holes")

let qualified_operator (expr : Parse.expr) =
  expr.first <> expr.last && match expr.form with Ident -> true | _ -> false

let operator_scope e origin =
  if qualified_operator origin then Session.qualifier e origin
  else Some e.Session.scope

let constructor_notations e scope =
  List.filter (fun (notation : Mixfix.notation) ->
      Core.tick e.Session.core;
      match Scope.find scope notation.name with
      | Some entry -> (
          match Session.alias_target entry.entity with
          | Session.Constructors _ | Session.Synonym _ -> true
          | _ -> false)
      | _ -> false)

let scoped_notations ~constructors e ctx part =
  if constructors then
    constructor_notations e e.Session.scope (Scope.notations e.scope part)
  else notations_of e ctx part

let qualified_notations ~constructors e scope name =
  Scope.notations scope name
  |> List.filter (fun (notation : Mixfix.notation) ->
         String.equal notation.parts.(0) name)
  |> fun notations ->
  if constructors then constructor_notations e scope notations else notations

let add_tails e tails candidates =
  List.fold_left
    (fun tails (notation : Mixfix.notation) ->
      let mutable found = tails in
      for part = 1 to Array.length notation.parts - 1 do
        Core.tick e.Session.core;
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
      Core.tick e.Session.core;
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

(* In a pattern a name like [_∙] can only be a variable, so [sections] is
   off there. *)
let classify ?(retry = false) ?(parts = []) ?(constructors = false) ~tails
    ~sections e ctx (atom : Parse.expr) =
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
        | notations
          when List.exists
                 (fun (notation : Mixfix.notation) ->
                   Scope.is_conflicting notation.fixity)
                 notations -> (
            match notations with
            | [ notation ]
              when retry && notation.leading && notation.trailing
                   && Array.length notation.parts = 1
                   && Context.lookup ctx notation.name < 0 ->
                Mixfix.Part (atom, name, notations)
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
let dual ~constructors ~tails e ctx (atom : Parse.expr) =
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
             || (e.field_notations <> [] && notations_of e ctx name <> []))
  | Parse.Ident -> (
      match Session.qualifier e atom with
      | None -> false
      | Some scope ->
          let part = Session.text e atom.last in
          Scope.find scope part <> None
          && qualified_notations ~constructors e scope part <> [])
  | _ -> false

(* The other readings of a sequence: every way of taking at least one such
   token as a part of an operator that still parses. *)
let (readings @ portable) ?(tails = Session.Spellings.of_list [])
    ?(constructors = false) ~sections e ctx (atoms : Parse.expr list) =
  match List.filter (dual ~constructors ~tails e ctx) atoms with
  | [] -> []
  | duals when constructors && List.length duals > 4 ->
      raise (Core.Resource_exhausted Core.Steps)
  | duals when List.length duals > 4 ->
      Session.fail e (List.hd duals).first
        "too many names here are also parts of operators"
  | duals ->
      let rec subsets = function
        | [] -> [ [] ]
        | atom :: rest ->
            let without = subsets rest in
            without @ List.map (fun parts -> atom :: parts) without
      in
      List.filter_map
        (fun parts ->
          if parts = [] then None
          else
            match
              Mixfix.resolve
                (Array.of_list
                   (List.map
                      (classify ~parts ~constructors ~tails ~sections e ctx)
                      atoms))
            with
            | Ok tree -> Some tree
            | Error _ -> None)
        (subsets duals)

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
    Core.tick e.Session.core;
    Core.enter e.core;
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
    Core.restore_depth e.core (Core.depth e.core - 1);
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
          else classify ~tails ~sections:true e ctx token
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
    let tokens =
      Array.of_list
        (List.map (classify ~retry ~constructors ~tails ~sections e ctx) atoms)
    in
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
      let multipart = function
        | Mixfix.Part (_, _, candidates) ->
            List.exists
              (fun (notation : Mixfix.notation) ->
                Core.tick e.core;
                Array.length notation.parts > 1)
              candidates
        | _ -> false
      in
      match
        if
          Session.Spellings.is_empty tails
          && (constructors || not (Array.exists multipart tokens))
        then []
        else
          (* A binder can share the spelling of a delimiter, as in
             [if then x then yes else no]. Retry only the delimiters
             introduced by a visible operator in this sequence. *)
          let tails =
            if constructors then tails
            else
              Array.fold_left
                (fun tails -> function
                  | Mixfix.Part (_, _, candidates) ->
                      add_tails e tails candidates
                  | _ -> tails)
                tails tokens
          in
          readings ~tails ~constructors ~sections e ctx atoms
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

let tree_of ?sections ?constructors e ctx (expr : Parse.expr) =
  match expr.form with
  | Parse.Raw_app atoms -> resolve_operators ?sections ?constructors e ctx atoms
  | _ -> Mixfix.Leaf expr

(* An extended lambda defines a fresh function. Its left-hand side must
   resolve as an application of that head, left available here as an atom
   which never participates in names or fixities. *)
let (resolve_pattern_arguments @ portable) e ctx (atoms : Parse.expr list) =
  try
    match atoms with
    | [] -> []
    | first :: _ ->
        List.iter (fun _ -> Core.tick e.Session.core) atoms;
        let head =
          { Parse.first = first.first; last = first.first; form = Underscore }
        in
        let atoms = head :: atoms in
        let tails = qualified_tails ~constructors:true e atoms in
        let constructor_like atom =
          let constructor entity =
            match Session.alias_target entity with
            | Session.Constructors _ | Session.Synonym _ -> true
            | _ -> false
          in
          match Session.find_entity e atom with
          | Some (Session.Ambiguous entries) -> List.exists constructor entries
          | Some entity -> constructor entity
          | None -> false
        in
        (* A constructor or synonym can take patterns as arguments. A
           qualified name can stand for one on its own, or serve as an
           operator part, but cannot introduce a variable. *)
        let rec admissible (tree : Parse.expr Mixfix.tree) =
          match tree with
          | Mixfix.Leaf ({ form = Parse.Ident; _ } as atom)
            when atom.first <> atom.last ->
              constructor_like atom
          | Mixfix.Leaf _ -> true
          | Mixfix.Apply
              (Mixfix.Leaf ({ form = Parse.Ident; _ } as atom), arguments) ->
              constructor_like atom && List.for_all admissible arguments
          | Mixfix.Operator (_, _, arguments) ->
              List.for_all admissible arguments
          | Mixfix.Apply _ | Mixfix.Section _ | Mixfix.Section_ends _
          | Mixfix.Section_holes _ | Mixfix.Section_operand _ ->
              false
        in
        let choice = function
          | Mixfix.Apply (Mixfix.Leaf found, arguments) when found == head ->
              if List.for_all admissible arguments then Some arguments else None
          | _ -> None
        in
        let primary =
          Mixfix.resolve
            (Array.of_list
               (List.map
                  (classify ~constructors:true ~tails ~sections:false e ctx)
                  atoms))
        in
        let rec choose selected = function
          | [] -> (
              match selected with
              | Some arguments -> arguments
              | None ->
                  Session.fail e first.first
                    "could not parse these lambda patterns")
          | tree :: rest -> (
              match (selected, choice tree) with
              | _, None -> choose selected rest
              | None, (Some _ as found) -> choose found rest
              | Some _, Some _ ->
                  Session.fail e first.first
                    "ambiguous mixfix patterns in this lambda")
        in
        let selected =
          match primary with Ok tree -> choice tree | Error _ -> None
        in
        choose selected
          (readings ~constructors:true ~tails ~sections:false e ctx atoms)
  with Mixfix.Resource_exhausted -> raise (Core.Resource_exhausted Core.Steps)

let rec first_token e = function
  | Mixfix.Leaf (atom : Parse.expr) | Mixfix.Section_operand (atom, _) ->
      atom.first
  | Mixfix.Apply (head, _) -> first_token e head
  | ( Mixfix.Operator (_, (origin : Parse.expr), arguments)
    | Mixfix.Section (_, _, (origin : Parse.expr), arguments)
    | Mixfix.Section_ends (_, (origin : Parse.expr), _, arguments)
    | Mixfix.Section_holes (_, (origin : Parse.expr), _, arguments) ) as node
    -> (
      (* Allocated at the first operator, so sources without any pay nothing. *)
      if Array.length e.Session.first_tokens = 0 then
        e.first_tokens <- Array.make 1024 None;
      let cache = e.first_tokens in
      let slot = origin.first land (Array.length cache - 1) in
      match cache.(slot) with
      | Some (cached, token) when cached == node -> token
      | _ ->
          let token =
            match arguments with
            | argument :: _ -> min origin.first (first_token e argument)
            | [] -> origin.first
          in
          cache.(slot) <- Some (node, token);
          token)

let tree_token e (tree : Parse.expr Mixfix.tree) = first_token e tree

let nat_literal e token =
  let number = Lex.natural e.Session.tokens token in
  if number >= 0 then Core.Nat number
  else
    let s = Session.text e token in
    let start = if Lex.kind e.tokens token = Lex.Negative then 1 else 0 in
    let radix, first =
      if String.length s > start + 2 && s.[start] = '0' then
        match s.[start + 1] with
        | 'x' -> (16, start + 2)
        | 'b' -> (2, start + 2)
        | _ -> (10, start)
      else (10, start)
    in
    let digits =
      if first = 0 then s else String.sub s first (String.length s - first)
    in
    Core.natural_result (Core.Wide.of_digits ~radix digits)

type argument = {
  arg_visibility : Core.visibility;
  arg_name : string option;
  arg_tree : Parse.expr Mixfix.tree;
  (* Names that a notation binds in this argument, outermost first. *)
  arg_binders : Parse.expr list;
  (* An argument that is no syntax of this source, such as a part of a
     pattern synonym: how to check it against a type. [arg_tree] then only
     says where it stands. *)
  arg_checker : (Session.ctx -> Core.value -> Core.term) option;
}

let argument_of e (tree : Parse.expr Mixfix.tree) =
  match tree with
  | Mixfix.Leaf { form = Parse.Braces inner; _ } -> (
      match inner.form with
      | Parse.Named (name, value) ->
          {
            arg_visibility = Core.Implicit;
            arg_name = Some (Session.text e name);
            arg_tree = Mixfix.Leaf value;
            arg_binders = [];
            arg_checker = None;
          }
      | _ ->
          {
            arg_visibility = Core.Implicit;
            arg_name = None;
            arg_tree = Mixfix.Leaf inner;
            arg_binders = [];
            arg_checker = None;
          })
  | Mixfix.Leaf { form = Parse.Double_braces inner; _ } -> (
      match inner.form with
      | Parse.Named (name, value) ->
          {
            arg_visibility = Core.Instance;
            arg_name = Some (Session.text e name);
            arg_tree = Mixfix.Leaf value;
            arg_binders = [];
            arg_checker = None;
          }
      | _ ->
          {
            arg_visibility = Core.Instance;
            arg_name = None;
            arg_tree = Mixfix.Leaf inner;
            arg_binders = [];
            arg_checker = None;
          })
  | _ ->
      {
        arg_visibility = Core.Explicit;
        arg_name = None;
        arg_tree = tree;
        arg_binders = [];
        arg_checker = None;
      }

let closed_level_term level =
  let rec go term count =
    if count = 0 then term
    else go (Core.App (Core.Def Core.level_suc, term)) (count - 1)
  in
  go (Core.Def Core.level_zero) level

let closed_level level = Core.VLevel (level, [])

(* One binder for every name of every binding: its token, its spelling, its
   visibility, its type when written, whether it is irrelevant, and for
   [((a , b) : T)] the pattern that takes the unnamed variable apart. *)
let lambda_names e (bindings : Parse.binding list) =
  Session.note_binders e bindings;
  List.concat_map
    (fun (binding : Parse.binding) ->
      (match binding.local with
      | Some (Local_open { token; _ } | Local_let (token, _)) ->
          Session.unsupported e token
            "a declaration in a telescope that is not a module's"
      | None -> ());
      match binding.pattern with
      | Some pattern ->
          [
            ( (match binding.names with
              | name :: _ -> name
              | [] -> pattern.first),
              binding.names <> [],
              binding.visibility,
              binding.type_,
              binding.irrelevant,
              Option.is_some binding.erasure,
              Some pattern,
              binding.tactic );
          ]
      | None ->
          List.map
            (fun name ->
              ( name,
                true,
                binding.visibility,
                binding.type_,
                binding.irrelevant,
                Option.is_some binding.erasure,
                None,
                binding.tactic ))
            binding.names)
    bindings
  |> List.map
       (fun
         (name, named, visibility, type_, irrelevant, erased, pattern, tactic)
       ->
         let visibility =
           match visibility with
           | Parse.Explicit -> Core.Explicit
           | Parse.Implicit -> Core.Implicit
           | Parse.Instance -> Core.Instance
         in
         let spelling =
           if
             (not named)
             || (Lex.token e.Session.tokens name).#kind = Lex.Underscore
           then "_"
           else Session.text e name
         in
         (name, spelling, visibility, type_, irrelevant, erased, pattern, tactic))

let visibility_of = function
  | Parse.Explicit -> Core.Explicit
  | Parse.Implicit -> Core.Implicit
  | Parse.Instance -> Core.Instance

let binder_spelling e name =
  if (Lex.token e.Session.tokens name).#kind = Lex.Underscore then "_"
  else Session.text e name

(* Lift each application with [pure] and [_<*>_], then combine alternatives
   with [_<|>_] from the right. The enclosing scope supplies these names. *)
let idiom e ctx (origin : Parse.expr) alternatives =
  let require name =
    if Context.lookup ctx name < 0 && Scope.find e.Session.scope name = None
    then
      Session.fail e origin.first
        (name ^ " needs to be in scope to use idiom brackets")
  in
  let call name arguments = Mixfix.Operator (name, origin, arguments) in
  let lift (branch : Parse.expr) =
    Core.tick e.core;
    let head, arguments =
      match tree_of e ctx branch with
      | Mixfix.Apply (head, arguments) -> (head, arguments)
      | Mixfix.Operator (name, operator, arguments) ->
          (Mixfix.Operator (name, operator, []), arguments)
      | Mixfix.Section _ | Mixfix.Section_ends _ | Mixfix.Section_holes _ ->
          Session.fail e branch.first
            "naked sections are not allowed in idiom brackets"
      | tree -> (tree, [])
    in
    List.fold_left
      (fun left argument ->
        (match argument with
        | Mixfix.Leaf
            { Parse.first; form = Parse.Braces _ | Parse.Double_braces _; _ } ->
            Session.fail e first
              "only regular arguments are allowed in idiom brackets"
        | _ -> ());
        call "_<*>_" [ left; argument ])
      (call "pure" [ head ]) arguments
  in
  match alternatives with
  | [] ->
      require "empty";
      call "empty" []
  | first :: rest -> (
      if rest <> [] then require "_<|>_";
      require "pure";
      require "_<*>_";
      let first = lift first in
      match List.rev_map lift rest with
      | [] -> first
      | last :: rest ->
          let suffix =
            List.fold_left
              (fun right left -> call "_<|>_" [ left; right ])
              last rest
          in
          call "_<|>_" [ first; suffix ])

(* [html⟦ … ⟧] under [--html-syntax]: markup as applications of the names
   of the UI library in scope, as idiom brackets use [pure] and [_<*>_].
   Every node is placed at a markup token, so a diagnostic points into the
   markup and navigation records the written tag and attribute names. *)

(* JSX spellings of the attributes whose [ui.html.Attr] constructors are
   spelled otherwise. Others name their constructor as written. *)
let html_attribute tag spelling =
  match spelling with
  | "className" -> Some "class"
  | "tabindex" | "tabIndex" -> Some "tab-index"
  | "type" when tag = "button" -> Some "button-type"
  | "type" when tag = "input" -> Some "input-type"
  | _ -> None

(* JSX handler names and their [ui.html.Event] constructors. *)
let html_event = function
  | "onClick" -> Some "click"
  | "onInput" -> Some "input-event"
  | "onKeyDown" -> Some "keydown"
  | "onFocus" -> Some "focus"
  | _ -> None

let html_handler spelling =
  String.length spelling > 2
  && String.sub spelling 0 2 = "on"
  && match spelling.[2] with 'A' .. 'Z' -> true | _ -> false

let html e ctx (origin : Parse.expr) (root : Parse.markup) =
  let atom first last form = { Parse.first; Parse.last; Parse.form } in
  let ident token = atom token token Parse.Ident in
  let leaf expr = Mixfix.Leaf expr in
  let call token name arguments =
    Core.tick e.Session.core;
    if Context.lookup ctx name < 0 && Scope.find e.Session.scope name = None
    then Session.fail e token (name ^ " must be in scope to use html syntax");
    Mixfix.Operator (name, ident token, arguments)
  in
  let list token items =
    List.fold_right
      (fun (token, item) rest -> call token "_∷_" [ item; rest ])
      items (call token "[]" [])
  in
  let spelling token = Session.text e token in
  (* A fragment's children take its place among its parent's children. *)
  let rec flatten (children : Parse.markup list) =
    List.concat_map
      (fun (child : Parse.markup) ->
        match child.node with
        | Parse.Html_fragment inner -> flatten inner
        | _ -> [ child ])
      children
  in
  (* A bare attribute stands for [true]. *)
  let truth token = call token "true" [] in
  (* The braces stay in the term, so [{e}] checks as [(e)]. *)
  let spliced (markup : Parse.markup) body =
    leaf (atom markup.markup_first markup.markup_last (Parse.Paren body))
  in
  let rec node (markup : Parse.markup) =
    match markup.node with
    | Parse.Html_text token ->
        call token "text" [ leaf (atom token token Parse.Literal) ]
    | Parse.Html_splice body ->
        call markup.markup_first "show" [ spliced markup body ]
    | Parse.Html_nested element -> node element
    | Parse.Html_fragment children -> (
        (* Where one view is expected, a fragment holds one node. *)
        match flatten children with
        | [ child ] -> node child
        | _ ->
            Session.fail e markup.markup_first
              "this fragment needs exactly one child here: only an element can \
               hold several")
    | Parse.Html_element { tag; attributes; children } -> (
        let name = spelling tag in
        match name with
        | "Suspense" -> boundary markup tag "suspense" attributes children
        | "ErrorBoundary" -> boundary markup tag "catch" attributes children
        | "For" -> keyed markup tag attributes children
        | _ when name.[0] >= 'A' && name.[0] <= 'Z' ->
            component markup tag attributes children
        | _ -> element markup tag name attributes children)
  (* A braced attribute value: an expression, or an element in braces. *)
  and braced (value : Parse.markup) =
    match value.node with
    | Parse.Html_splice body -> spliced value body
    | _ -> node value
  and element markup tag name attributes children =
    let props, handlers =
      List.partition_map
        (fun ({ attribute; value } : Parse.markup_attribute) ->
          let written = spelling attribute in
          if html_handler written then
            let event =
              match html_event written with
              | Some event -> call attribute event []
              | None -> leaf (ident attribute)
            in
            match value with
            | Parse.Html_braced
                ({ node = Parse.Html_splice body; _ } as handler) ->
                Either.Right
                  ( attribute,
                    call attribute "react" [ event; spliced handler body ] )
            | Parse.Html_braced _ | Parse.Html_quoted _ | Parse.Html_bare ->
                Session.fail e attribute
                  ("the handler " ^ written ^ " needs an expression in {…}")
          else
            let key =
              match html_attribute name written with
              | Some constructor -> call attribute constructor []
              | None -> leaf (ident attribute)
            in
            let signal =
              match value with
              | Parse.Html_quoted literal ->
                  call literal "constant"
                    [ leaf (atom literal literal Parse.Literal) ]
              | Parse.Html_braced value -> braced value
              | Parse.Html_bare -> call attribute "constant" [ truth attribute ]
            in
            Either.Left (attribute, call attribute "attr" [ key; signal ]))
        attributes
    in
    let first = markup.Parse.markup_first and last = markup.markup_last in
    let tag = leaf (ident tag) in
    match children with
    | None -> call first "void" [ tag; list last props; list last handlers ]
    | Some children ->
        call first "element"
          [
            tag;
            list last props;
            list last handlers;
            list last
              (List.map
                 (fun (child : Parse.markup) ->
                   (child.markup_first, node child))
                 (flatten children));
          ]
  (* [<Suspense fallback={f}>c</Suspense>] is [suspense (f) (c)], and
     [ErrorBoundary] is [catch] in the same way. *)
  and boundary markup tag name attributes children =
    let written = spelling tag in
    let fallback =
      match attributes with
      | [ { attribute; value = Parse.Html_braced value } ]
        when spelling attribute = "fallback" ->
          braced value
      | _ ->
          Session.fail e tag
            ("<" ^ written ^ "> takes one attribute, fallback={…}")
    in
    match Option.map flatten children with
    | Some [ child ] ->
        call markup.Parse.markup_first name [ fallback; node child ]
    | _ ->
        Session.fail e tag
          ("<" ^ written
         ^ "> needs exactly one child element: wrap several in one element")
  (* [<For each={s} key={f} by={eq}>{g}</For>] is [for (eq) (f) (s) (g)]:
     a list keyed by [f], whose keys [eq] decides, with [g] rendering an
     item. *)
  and keyed markup tag attributes children =
    let value name =
      match
        List.filter
          (fun ({ attribute; _ } : Parse.markup_attribute) ->
            spelling attribute = name)
          attributes
      with
      | [ { value = Parse.Html_braced value; _ } ] -> braced value
      | _ ->
          Session.fail e tag
            "<For> takes each={…}, key={…} and by={…}, once each"
    in
    if
      List.exists
        (fun ({ attribute; _ } : Parse.markup_attribute) ->
          not (List.mem (spelling attribute) [ "each"; "key"; "by" ]))
        attributes
    then
      Session.fail e tag "<For> takes each={…}, key={…} and by={…}, once each";
    let item =
      match Option.map flatten children with
      | Some [ ({ node = Parse.Html_splice body; _ } as child) ] ->
          spliced child body
      | _ ->
          Session.fail e tag
            "<For> takes one child, the function {λ item → …} that renders an \
             item"
    in
    call markup.Parse.markup_first "for"
      [ value "by"; value "key"; value "each"; item ]
  (* [<C a={x} b="s"/>] is [nested (C (x) "s")], with the values in the
     order they are written. *)
  and component markup tag attributes children =
    (match Option.map flatten children with
    | None | Some [] -> ()
    | Some _ ->
        Session.fail e tag
          ("<" ^ spelling tag
         ^ "> is a component: pass its arguments as attributes"));
    let arguments =
      List.map
        (fun ({ attribute; value } : Parse.markup_attribute) ->
          match value with
          | Parse.Html_quoted literal ->
              leaf (atom literal literal Parse.Literal)
          | Parse.Html_braced value -> braced value
          | Parse.Html_bare -> truth attribute)
        attributes
    in
    let head = leaf (ident tag) in
    let applied =
      match arguments with [] -> head | _ -> Mixfix.Apply (head, arguments)
    in
    call markup.Parse.markup_first "nested" [ applied ]
  in
  Core.set_origin e.core origin.first;
  node root
