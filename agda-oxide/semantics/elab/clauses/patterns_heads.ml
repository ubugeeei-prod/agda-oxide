let pattern_operator = Patterns_arguments.pattern_operator

let operator_fields e ctx name origin =
  match Operators.operator_entry e ctx name origin with
  | Some { entity; _ } -> Session.fields_of_entity e (Some entity)
  | None -> []

(* The function a tree would define as a clause head. *)
let rec defined e (tree : Parse.expr Mixfix.tree) =
  match tree with
  | Mixfix.Operator (name, _, _) -> Some name
  | Mixfix.Apply (head, _) -> defined e head
  | Mixfix.Leaf ({ form = Parse.Ident; _ } as atom) when atom.first = atom.last
    ->
      Some (Session.text e atom.first)
  | _ -> None

(* An imported notation can retain the spelling of a different function.
   Only the pending global captured at the syntax declaration can be defined. *)
let pending_notation e (notation : Session.notation) =
  match
    (notation.Session.target, Scope.find e.Session.scope notation.target_name)
  with
  | ( Session.Global { id; _ },
      Some { entity = Session.Global { id = current; _ }; _ } ) ->
      id = current && Session.is_pending e id
  | _ -> false

(* Whether a function of this name waits for its clauses. *)
let awaited e name =
  match Scope.find e.Session.scope name with
  | Some { entity = Session.Global { id; _ }; _ } -> Session.is_pending e id
  | Some { entity = Session.Notation notation; _ } ->
      pending_notation e notation
  | _ -> false

let defines_awaited e tree =
  match defined e tree with Some name -> awaited e name | None -> false

let rec needs_constructor_reading (e : Session.state) = function
  | Mixfix.Operator (name, origin, arguments) -> (
      Term.tick e.core;
      match pattern_operator e origin name with
      | Some
          {
            entity =
              ( Session.Constructors _ | Session.Synonym _
              | Session.Notation { target = Session.Constructors _; _ } );
            _;
          } ->
          List.exists (needs_constructor_reading e) arguments
      | _ -> true)
  | Mixfix.Apply (head, arguments) ->
      Term.tick e.core;
      needs_constructor_reading e head
      || List.exists (needs_constructor_reading e) arguments
  | _ -> false

(* Whether the pattern grammar read the head as an application of an
   awaited function. A part of an ordinary operator can bind a pattern variable
   in the arguments of a prefix function awaiting its clauses. The pattern
   grammar retains constructor operators. Reserve field names for
   copatterns too, even if a projection lacks an operand. *)
let is_awaited_prefix e ctx tree =
  let is_reserved atom (notation : Mixfix.notation) =
    Term.tick e.Session.core;
    Scope.is_conflicting notation.fixity
    || operator_fields e ctx notation.name atom <> []
  in
  let can_bind = function
    | Mixfix.Leaf ({ Parse.form = Parse.Ident; _ } as atom)
      when atom.first = atom.last ->
        Scope.notations e.scope (Session.text e atom.first)
        |> List.exists (is_reserved atom)
        |> not
    | _ -> true
  in
  match tree with
  | Mixfix.Apply (head, arguments) when defines_awaited e head ->
      List.for_all can_bind arguments
  | _ -> false

let pattern_tree e ctx expr =
  Operators.tree_of ~sections:false ~constructors:true e ctx expr

(* The reading of the pattern grammar that [accepts], if there is one. *)
let pattern_reading e ctx expr accepts =
  match pattern_tree e ctx expr with
  | reading when accepts reading -> Some reading
  | _ | (exception Session.Error _) -> None

(* Whether the notation belongs to an ordinary definition of which the opening
   is not among the [written] names. *)
let is_unopened e ctx written atom (notation : Mixfix.notation) =
  Term.tick e.Session.core;
  (not (Session.Spellings.mem notation.parts.(0) written))
  &&
  match Scope.find e.scope notation.name with
  | Some { entity = Session.Global { id; _ }; _ } ->
      (not (Session.is_pending e id || Scope.is_conflicting notation.fixity))
      && operator_fields e ctx notation.name atom = []
  | _ -> false

(* Read a mixfix head that has no other reading, or raise [error]. The head
   needs its own delimiters even in the pattern grammar. A part of another
   ordinary definition, such as [is] in [Reveal_·_is_], can bind a variable if
   its opening is absent. Keep constructors, fields and pending notation on
   this retry. *)
let awaited_mixfix e ctx (expr : Parse.expr) error =
  match expr.form with
  | Parse.Raw_app atoms
    when not (List.exists Operators.qualified_operator atoms) -> (
      let tails = Session.Spellings.of_list [] in
      let written =
        List.fold_left
          (fun names (atom : Parse.expr) ->
            Term.tick e.Session.core;
            match atom.form with
            | Parse.Ident ->
                Session.Spellings.add (Session.text e atom.first) names
            | _ -> names)
          tails atoms
      in
      let has_changed = ref false in
      let classify atom =
        Term.tick e.Session.core;
        match Operators.classify ~tails ~sections:false e ctx atom with
        | Mixfix.Part (_, _, candidates)
          when List.for_all (is_unopened e ctx written atom) candidates ->
            has_changed := true;
            Mixfix.Atom atom
        | token -> token
      in
      let tokens = Array.of_list (List.map classify atoms) in
      if not !has_changed then raise error;
      match Mixfix.resolve tokens with
      | Ok (Mixfix.Operator (name, _, _) as tree) when awaited e name -> tree
      | _ -> raise error
      | exception Mixfix.Resource_exhausted ->
          raise (Term.Resource_exhausted Term.Steps))
  | _ -> raise error

(* A clause head can name the function it defines by an operator. When
   no reading succeeds, a let can still bind a constructor pattern, where
   a part of another operator such as [_↭_] is a variable:
   [let ps , ↭ = …]. *)
let first_reading e ctx expr =
  let is_constructor name =
    match Scope.find e.Session.scope name with
    | Some { entity = Session.Constructors _ | Session.Synonym _; _ } -> true
    | _ -> false
  in
  let accepts tree =
    is_awaited_prefix e ctx tree
    ||
    match tree with
    | Mixfix.Operator (name, origin, _) ->
        (not (Operators.qualified_operator origin)) && is_constructor name
    | _ -> false
  in
  try Operators.tree_of ~sections:false e ctx expr
  with Session.Error _ as error -> (
    match pattern_reading e ctx expr accepts with
    | Some reading -> reading
    | None -> awaited_mixfix e ctx expr error)

(* A clause head defines a function whose signature is waiting. When a name
   in it is also a part of an operator, the reading that does so is the one
   meant: with a constructor [+] in scope, [a + b = …] still defines [_+_]. *)
let lhs_tree e ctx (expr : Parse.expr) =
  let tree = first_reading e ctx expr in
  let is_plain_operator name =
    match tree with
    | Mixfix.Operator (_, origin, _) ->
        (not (Operators.qualified_operator origin))
        && operator_fields e ctx name origin = []
    | _ -> false
  in
  let reading_or_tree accepts =
    Option.value (pattern_reading e ctx expr accepts) ~default:tree
  in
  match (defined e tree, expr.form) with
  | Some name, Parse.Raw_app atoms when not (awaited e name) -> (
      match
        List.filter (defines_awaited e)
          (Operators.readings ~sections:false e ctx atoms)
      with
      | [ reading ] -> reading
      | [] when is_plain_operator name ->
          reading_or_tree (is_awaited_prefix e ctx)
      | _ -> tree)
  | Some name, Parse.Raw_app _ -> (
      match tree with
      | Mixfix.Apply (_, arguments)
        when List.exists (needs_constructor_reading e) arguments ->
          (* An ordinary operator can hide a constructor pattern in an
             argument, as [[_,_]] hides the constructor [[_]] applied to
             a pair. Keep the defining head when trying the pattern grammar. *)
          reading_or_tree (fun reading ->
              defined e reading = Some name && is_awaited_prefix e ctx reading)
      | _ -> tree)
  | _ -> tree
