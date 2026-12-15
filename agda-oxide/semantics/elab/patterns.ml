(* What the head of an applied pattern stands for. Agda's left-hand side
   parser does not take [R.constructor] as the head of an application, as it
   is no constructor name in the operator grammar; alone it is resolved as
   the constructor. *)
let pattern_head e (expr : Parse.expr) =
  if Lex.kind e.Session.tokens expr.last = Lex.Keyword then
    Session.fail e expr.first
      "could not parse the left-hand side: R.constructor cannot be applied in \
       a pattern"
  else Session.pattern_entity e expr.first (Session.find_entity e expr)

(* The constructors a pattern names, remembering any copies. *)
let constructor_pattern e token uses =
  Heads.remember_fixed_constructors e token uses;
  Session.note_constructors e token uses;
  Session.constructor_ids uses

let matches_argument (binder : Core.binder) visibility argument =
  binder.Core.visibility = visibility
  &&
  match argument with
  | None -> true
  | Some written -> String.equal binder.name written

(* Count and elaborate hidden arguments through the same outer modifier.
   Only a modifier immediately outside the braces moves inside them. *)
let[@inline] argument_form (atom : Parse.expr) =
  match atom.form with
  | Parse.As (name, inner) -> #(`As name, inner.form)
  | Parse.Dot inner -> #(`Dot, inner.form)
  | form -> #(`Plain, form)

let pattern_operator e origin name =
  Option.bind (Operators.operator_scope e origin) (fun scope ->
      Scope.find scope name)

let rec pattern_of e ctx (expr : Parse.expr) =
  match expr.form with
  | Parse.Paren inner -> pattern_of e ctx inner
  | Parse.Underscore -> Session.P_wild
  | Parse.Generated key -> (
      match Session.Generated.find_opt key e.Session.generated with
      | Some (Session.Generated_pattern pattern) -> pattern
      | Some (Session.Generated_term _) | None ->
          raise (Core.Internal "a generated pattern outside its declaration"))
  | Parse.Absurd -> Session.P_absurd expr.first
  | Parse.Dot inner -> Session.P_dot inner
  | Parse.As (name, inner) ->
      Session.P_as (Session.text e name, name, pattern_of e ctx inner)
  | Parse.Ident -> (
      match
        Session.pattern_entity e expr.first (Session.find_entity e expr)
      with
      | Some (Session.Constructors uses) ->
          let ids = constructor_pattern e expr.first uses in
          if expr.first <> expr.last then (
            Session.note_components e expr;
            Session.note_constructors e expr.last uses);
          Session.P_con (ids, [], expr.first)
      | Some (Session.Synonym synonym) ->
          Synonyms.pattern e expr.first synonym []
      | _ ->
          if expr.first <> expr.last then
            Session.fail e expr.first
              "a qualified name in a pattern must be a constructor"
          else (
            Session.note_binder e expr.first;
            Session.P_var (Session.text e expr.first, expr.first)))
  | Parse.Raw_app atoms ->
      (* Only constructors and pattern synonyms are operators in a pattern:
         a part of any other operator is a variable here. *)
      resolved_pattern e ctx atoms
        (Operators.resolve_operators ~sections:false ~constructors:true e ctx
           atoms)
  | Parse.Literal -> (
      match (Lex.token e.tokens expr.first).#kind with
      | Lex.Decimal | Lex.Natural | Lex.Negative -> (
          let number = Operators.nat_literal e expr.first in
          if
            Lex.kind e.tokens expr.first = Lex.Negative
            && not (Core.natural_zero number)
          then
            Session.fail e expr.first
              "negative literals cannot be used in patterns";
          match (Session.builtin e "ZERO", Session.builtin e "SUC", number) with
          | Some zero, Some suc, Core.Nat number when number <= 256 ->
              let rec build count =
                if count = 0 then Session.P_con ([ zero ], [], expr.first)
                else
                  Session.P_con
                    ( [ suc ],
                      [
                        {
                          Session.visibility = Core.Explicit;
                          Session.argument = None;
                          Session.pattern = build (count - 1);
                          Session.origin = expr.first;
                        };
                      ],
                      expr.first )
              in
              build number
          | _ -> Session.unsupported e expr.first "this literal pattern")
      | Lex.String | Lex.Character -> (
          match Lex.literal e.tokens expr.first with
          | Error message -> Session.fail e expr.first message
          | Ok (Lex.Text bytes) ->
              Session.P_literal (Core.text bytes, expr.first)
          | Ok (Lex.Scalar scalar) ->
              if scalar >= 0xd800 && scalar <= 0xdfff then
                Session.fail e expr.first
                  "a character literal cannot be a surrogate";
              Session.P_literal (Core.Character scalar, expr.first))
      | _ -> raise (Core.Internal "unrecognized literal pattern"))
  | Parse.Record_expr fields -> record_pattern e ctx expr fields
  | Parse.Equal _ -> Session.unsupported e expr.first "cubical face constraints"
  | _ -> Session.fail e expr.first "this is not a pattern"

(* [record { f = p }] is a record's constructor applied to the written field
   patterns. The written names select the candidate records, and the type the
   pattern is checked against chooses among them, as for an overloaded
   constructor. The patterns are explicit and named by their fields: [align]
   places them by name, and every field that is not written is a wildcard. *)
and record_pattern e ctx (expr : Parse.expr) fields =
  let constructors =
    List.fold_left
      (fun constructors (id, _) ->
        match
          Option.bind (Session.record_origin e id) (Session.datatype_of e)
        with
        | Some info ->
            let constructor = info.Core.constructors.(0) in
            if List.exists (Int.equal constructor) constructors then
              constructors
            else constructor :: constructors
        | None -> raise (Core.Internal "record origin"))
      []
      (Heads.records_with_fields e fields)
  in
  if constructors = [] then
    Session.fail e expr.first "no record in scope has the written fields";
  (* With one candidate record, its projections name the written fields. *)
  (match (Session.navigating e, constructors) with
  | true, [ constructor ] -> (
      match
        Session.datatype_of e (Session.constructor_of e constructor).datatype
      with
      | Some info ->
          Array.iter
            (fun projection ->
              let name =
                Core.short_name
                  (Core.global e.Session.core projection).Core.name
              in
              List.iter
                (fun (token, _) ->
                  if Lex.matches e.Session.tokens token name then
                    Session.note_global e token projection)
                fields)
            info.Core.projections
      | None -> ())
  | _ -> ());
  List.iteri
    (fun index (name, _) ->
      List.iteri
        (fun other (later, _) ->
          if
            other > index
            && Lex.matches e.Session.tokens later (Session.text e name)
          then
            Session.fail e later
              ("duplicate record field: " ^ Session.text e later))
        fields)
    fields;
  Session.P_con
    ( List.rev constructors,
      List.map
        (fun (name, (value : Parse.expr)) ->
          {
            Session.visibility = Core.Explicit;
            Session.argument = Some (Session.text e name);
            Session.pattern = pattern_of e ctx value;
            Session.origin = value.first;
          })
        fields,
      expr.first )

and pattern_of_tree e ctx tree = resolved_pattern e ctx [] tree

and resolved_pattern e ctx atoms (tree : Parse.expr Mixfix.tree) =
  match tree with
  | Mixfix.Leaf atom -> pattern_of e ctx atom
  | Mixfix.Apply
      (Mixfix.Leaf ({ form = Parse.Quote; _ } as keyword), [ Mixfix.Leaf name ])
    when Session.text e keyword.first = "quote" ->
      Session.P_literal
        (fst (Heads.name_literal e ctx keyword.first name), keyword.first)
  | Mixfix.Apply
      ( Mixfix.Leaf { form = Parse.Dot ({ form = Parse.Ident; _ } as head); _ },
        arguments ) -> (
      (* A dotted constructor head binds field patterns. Its constructor
         must be forced by another argument or by record eta. *)
      match pattern_head e head with
      | Some (Session.Constructors uses) ->
          Session.P_forced
            ( constructor_pattern e head.first uses,
              List.map (argument_pattern e ctx) arguments,
              head.first )
      | _ -> Session.fail e head.first "expected a constructor after the dot")
  | Mixfix.Apply (Mixfix.Leaf ({ form = Parse.Ident; _ } as head), arguments)
    -> (
      match pattern_head e head with
      | Some (Session.Constructors uses) ->
          Session.P_con
            ( constructor_pattern e head.first uses,
              List.map (argument_pattern e ctx) arguments,
              head.first )
      | Some (Session.Synonym synonym) ->
          Synonyms.pattern e head.first synonym
            (List.map (argument_pattern e ctx) arguments)
      | _ ->
          retry_operator e ctx atoms head.first
            "only a constructor can be applied to arguments in a pattern")
  | Mixfix.Apply (Mixfix.Leaf { form = Parse.Underscore; first; _ }, _) ->
      retry_operator e ctx atoms first
        "this pattern is not a constructor application"
  | Mixfix.Apply (Mixfix.Leaf { form = Parse.Paren inner; _ }, arguments) -> (
      (* Agda's parser flattens an application in a parenthesised head, so
         [(c x) y] is [c x y]. *)
      let head =
        match inner.form with
        | Parse.Raw_app atoms ->
            Operators.resolve_operators ~sections:false ~constructors:true e ctx
              atoms
        | _ -> Mixfix.Leaf inner
      in
      match head with
      | Mixfix.Apply (head, earlier) ->
          pattern_of_tree e ctx (Mixfix.Apply (head, earlier @ arguments))
      | Mixfix.Leaf _ | Mixfix.Operator _ ->
          pattern_of_tree e ctx (Mixfix.Apply (head, arguments))
      | _ ->
          Session.fail e
            (Operators.tree_token e head)
            "this pattern is not a constructor application")
  | Mixfix.Apply (Mixfix.Operator (name, origin, arguments), trailing) ->
      operator_pattern e ctx name origin arguments trailing
  | Mixfix.Apply (head, _) ->
      Session.fail e
        (Operators.tree_token e head)
        "this pattern is not a constructor application"
  | Mixfix.Operator (name, origin, arguments) ->
      operator_pattern e ctx name origin arguments []
  | Mixfix.Section (_, _, origin, _)
  | Mixfix.Section_ends (_, origin, _, _)
  | Mixfix.Section_holes (_, origin, _, _)
  | Mixfix.Section_operand (origin, _) ->
      (* Unreachable while patterns are resolved without sections. *)
      Session.fail e origin.first "an operator section is not a pattern"

(* A constructor name can also spell a part of another constructor.
   In [_ op _] or [x op y] the name-first reading can apply a wildcard
   or variable. Only after that head has failed, try the same bounded
   alternatives as for a clause head. Keep all constructor checks. *)
and retry_operator e ctx atoms first message =
  let tails = Operators.qualified_tails ~constructors:true e atoms in
  match
    Operators.readings ~tails ~constructors:true ~sections:false e ctx atoms
  with
  | [ Mixfix.Operator (name, origin, arguments) ] ->
      operator_pattern e ctx name origin arguments []
  | _ -> Session.fail e first message
  | exception Mixfix.Resource_exhausted ->
      raise (Core.Resource_exhausted Core.Steps)

(* In [(x · y) a b] only x and y occupy the operator's holes. Trailing
   constructor arguments retain their written visibility and names. *)
and operator_pattern e ctx name origin arguments trailing =
  let operands () =
    let supplied =
      List.map
        (fun argument ->
          {
            Session.visibility = Core.Explicit;
            Session.argument = None;
            Session.pattern = pattern_of_tree e ctx argument;
            Session.origin = Operators.tree_token e argument;
          })
        arguments
    in
    match trailing with
    | [] -> supplied
    | _ -> supplied @ List.map (argument_pattern e ctx) trailing
  in
  match pattern_operator e origin name with
  | Some { entity = Session.Constructors uses; _ } ->
      let ids = constructor_pattern e origin.first uses in
      Session.note_parts e origin.first name;
      Session.P_con (ids, operands (), origin.first)
  | Some { entity = Session.Synonym synonym; _ } ->
      Synonyms.pattern e origin.first synonym (operands ())
  | _ ->
      Session.fail e origin.first
        ("the operator " ^ name ^ " is not a constructor in this pattern")

and argument_pattern e ctx (tree : Parse.expr Mixfix.tree) =
  (* Both [whole@{n}] and [.{n = e}] move their modifier inside
     the braces, preserving the visibility and any argument name.
     Only an unmodified name can be a hidden argument pun. *)
  let hidden modifier visibility (inner : Parse.expr) =
    let pattern value =
      match modifier with
      | `Plain -> pattern_of e ctx value
      | `As name ->
          Session.P_as (Session.text e name, name, pattern_of e ctx value)
      | `Dot -> Session.P_dot value
    in
    match inner.form with
    | Parse.Named (name, value) ->
        {
          Session.visibility;
          Session.argument = Some (Session.text e name);
          Session.pattern = pattern value;
          Session.origin = inner.first;
        }
    | Parse.Ident
      when modifier = `Plain && inner.first = inner.last
           && Options.hidden_argument_puns e.Session.options ->
        let name = Session.text e inner.first in
        (if Context.lookup ctx name < 0 then
           match
             Session.pattern_entity e inner.first (Session.find_entity e inner)
           with
           | Some (Session.Constructors _) ->
               Session.fail e inner.first
                 ("A pun must not use the constructor " ^ name)
           | Some (Session.Synonym _) ->
               Session.fail e inner.first
                 ("A pun must not use the pattern synonym " ^ name)
           | _ -> ());
        {
          Session.visibility;
          Session.argument = Some name;
          Session.pattern =
            (Session.note_binder e inner.first;
             Session.P_var (name, inner.first));
          Session.origin = inner.first;
        }
    | _ ->
        {
          Session.visibility;
          Session.argument = None;
          Session.pattern = pattern inner;
          Session.origin = inner.first;
        }
  in
  let explicit () =
    {
      Session.visibility = Core.Explicit;
      Session.argument = None;
      Session.pattern = pattern_of_tree e ctx tree;
      Session.origin = Operators.tree_token e tree;
    }
  in
  match tree with
  | Mixfix.Leaf atom -> (
      let #(modifier, form) = argument_form atom in
      match form with
      | Parse.Braces inner -> hidden modifier Core.Implicit inner
      | Parse.Double_braces inner -> hidden modifier Core.Instance inner
      | _ -> explicit ())
  | _ -> explicit ()

(* The head of a clause: a function applied to patterns, an ellipsis, or the
   projection of such a head by a record field, applied to further patterns.
   [fst (pair n)] and [pair n .fst] are the same head. *)
type lhs =
  | Lhs_ellipsis
  | Lhs_name of string * int * Parse.expr Mixfix.tree list
  | Lhs_field of lhs * int list * Parse.expr * Parse.expr Mixfix.tree list

let rec lhs_root = function
  | Lhs_ellipsis -> None
  | Lhs_name (name, head, _) -> Some (name, head)
  | Lhs_field (inner, _, _, _) -> lhs_root inner

let extend_lhs e lhs argument =
  match lhs with
  | Lhs_name (name, token, earlier) ->
      Lhs_name (name, token, earlier @ [ argument ])
  | Lhs_field (inner, field, token, after) ->
      Lhs_field (inner, field, token, after @ [ argument ])
  | Lhs_ellipsis ->
      Session.fail e
        (Operators.tree_token e argument)
        "an ellipsis cannot take further patterns"

(* The projections a name in a clause head stands for: a field, or what
   opening a record module made of one, as [open R {{...}}] makes [mempty] of
   [R.mempty]. Agda reads [mempty {{ListMonoid}} = []] as a copattern. *)
let projections_of e ctx (atom : Parse.expr) =
  match Session.fields_of e ctx atom with
  | [] -> (
      match Session.named_entity e ctx atom with
      | Some (Session.Global { id; _ }) -> (
          match Session.projection_origin e id with
          | Some origin when Session.Ids.mem e.Session.session.fields origin ->
              [ origin ]
          | _ -> [])
      | _ -> [])
  | fields -> fields

let clause_projects e ctx (clause : Parse.lam_clause) =
  List.exists
    (fun (atom : Parse.expr) ->
      match atom.form with
      | Parse.Dot inner -> projections_of e ctx inner <> []
      | _ -> false)
    clause.patterns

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

let notation_patterns e token (notation : Session.notation) arguments =
  let holes = Array.of_list arguments in
  List.map
    (function
      | Parse.Explicit, None, [], index ->
          Core.tick e.Session.core;
          let tree = holes.(index) in
          (match tree with
          | Mixfix.Leaf atom -> (
              let #(_, form) = argument_form atom in
              match form with
              | Parse.Braces _ | Parse.Double_braces _ ->
                  Session.fail e atom.first
                    "a syntax hole expects an explicit pattern"
              | _ -> ())
          | _ -> ());
          tree
      | _ ->
          Session.unsupported e token
            "binding or hidden notation in a clause head")
    notation.Session.plan

let awaited e name =
  match Scope.find e.Session.scope name with
  | Some { entity = Session.Global { id; _ }; _ } -> Session.is_pending e id
  | Some { entity = Session.Notation notation; _ } ->
      pending_notation e notation
  | _ -> false

let rec needs_constructor_reading e = function
  | Mixfix.Operator (name, origin, arguments) -> (
      Core.tick e.Session.core;
      match pattern_operator e origin name with
      | Some { entity = Session.Constructors _ | Session.Synonym _; _ } ->
          List.exists (needs_constructor_reading e) arguments
      | _ -> true)
  | Mixfix.Apply (head, arguments) ->
      Core.tick e.Session.core;
      needs_constructor_reading e head
      || List.exists (needs_constructor_reading e) arguments
  | _ -> false

(* A clause head defines a function whose signature is waiting. When a name
   in it is also a part of an operator, the reading that does so is the one
   meant: with a constructor [+] in scope, [a + b = …] still defines [_+_]. *)
let lhs_tree e ctx (expr : Parse.expr) =
  let pending tree =
    match defined e tree with Some name -> awaited e name | None -> false
  in
  let pattern_tree () =
    Operators.tree_of ~sections:false ~constructors:true e ctx expr
  in
  (* A part of an ordinary operator can bind a pattern variable in the
     arguments of a prefix function awaiting its clauses. The pattern
     grammar retains constructor operators. Reserve field names for
     copatterns too, even if a projection lacks an operand. *)
  let pending_prefix = function
    | Mixfix.Apply (head, arguments) when pending head ->
        let reserved atom (notation : Mixfix.notation) =
          Core.tick e.Session.core;
          Scope.is_conflicting notation.fixity
          || operator_fields e ctx notation.name atom <> []
        in
        List.for_all
          (function
            | Mixfix.Leaf ({ Parse.form = Parse.Ident; _ } as atom)
              when atom.first = atom.last ->
                not
                  (List.exists (reserved atom)
                     (Scope.notations e.scope (Session.text e atom.first)))
            | _ -> true)
          arguments
    | _ -> false
  in
  let tree =
    (* A clause head can name the function it defines by an operator. When
       no reading succeeds, a let can still bind a constructor pattern, where
       a part of another operator such as [_↭_] is a variable:
       [let ps , ↭ = …]. *)
    try Operators.tree_of ~sections:false e ctx expr
    with Session.Error _ as error -> (
      let constructor name =
        match Scope.find e.scope name with
        | Some { entity = Session.Constructors _ | Session.Synonym _; _ } ->
            true
        | _ -> false
      in
      match pattern_tree () with
      | tree when pending_prefix tree -> tree
      | Mixfix.Operator (name, origin, _) as tree
        when (not (Operators.qualified_operator origin)) && constructor name ->
          tree
      | _ | (exception Session.Error _) -> raise error)
  in
  match (defined e tree, expr.form) with
  | Some name, Parse.Raw_app atoms when not (awaited e name) -> (
      match
        List.filter pending (Operators.readings ~sections:false e ctx atoms)
      with
      | [ reading ] -> reading
      | []
        when match tree with
             | Mixfix.Operator (_, origin, _) ->
                 (not (Operators.qualified_operator origin))
                 && operator_fields e ctx name origin = []
             | _ -> false -> (
          match pattern_tree () with
          | reading when pending_prefix reading -> reading
          | _ | (exception Session.Error _) -> tree)
      | _ -> tree)
  | Some name, Parse.Raw_app _ -> (
      match tree with
      | Mixfix.Apply (_, arguments)
        when List.exists (needs_constructor_reading e) arguments -> (
          (* An ordinary operator can hide a constructor pattern in an
             argument, as [[_,_]] hides the constructor [[_]] applied to
             a pair. Keep the defining head when trying the pattern grammar. *)
          match pattern_tree () with
          | reading when defined e reading = Some name && pending_prefix reading
            ->
              reading
          | _ | (exception Session.Error _) -> tree)
      | _ -> tree)
  | _ -> tree

let rec lhs_of_tree e ctx (tree : Parse.expr Mixfix.tree) =
  match tree with
  | Mixfix.Leaf { form = Parse.Ellipsis; _ } -> Lhs_ellipsis
  | Mixfix.Leaf ({ form = Parse.Ident; _ } as atom) when atom.first = atom.last
    ->
      Lhs_name (Session.text e atom.first, atom.first, [])
  | Mixfix.Leaf { form = Parse.Underscore; first; _ } ->
      Lhs_name ("_", first, [])
  | Mixfix.Leaf { form = Parse.Paren inner; _ } ->
      lhs_of_tree e ctx (lhs_tree e ctx inner)
  | Mixfix.Apply
      ( Mixfix.Leaf atom,
        (( Mixfix.Leaf { form = Parse.Paren _ | Parse.Ident; _ }
         | Mixfix.Operator _ ) as record)
        :: after )
    when Session.fields_of e ctx atom <> [] ->
      let field = Session.fields_of e ctx atom in
      applied e ctx
        (Lhs_field (lhs_of_tree e ctx record, field, atom, []))
        after
  | Mixfix.Apply
      ( Mixfix.Leaf atom,
        Mixfix.Leaf { form = Parse.Double_braces record; _ } :: after )
    when projections_of e ctx atom <> [] ->
      let field = projections_of e ctx atom in
      applied e ctx
        (Lhs_field (lhs_of_tree e ctx (lhs_tree e ctx record), field, atom, []))
        after
  | Mixfix.Apply (head, arguments) ->
      applied e ctx (lhs_of_tree e ctx head) arguments
  | Mixfix.Operator (name, origin, arguments) -> (
      (* In [R.- f x] only the field is qualified. The first operand
         contains the function being defined and its patterns. *)
      match (operator_fields e ctx name origin, arguments) with
      | (_ :: _ as fields), record :: after ->
          applied e ctx
            (Lhs_field (lhs_of_tree e ctx record, fields, origin, []))
            after
      | _ when Operators.qualified_operator origin ->
          Session.fail e origin.first "a clause cannot define a qualified name"
      | _ -> (
          match Operators.notation_entry e ctx name origin with
          | Some { entity = Session.Notation notation; _ }
            when pending_notation e notation ->
              let patterns =
                notation_patterns e origin.first notation arguments
              in
              Lhs_name (notation.Session.target_name, origin.first, patterns)
          | _
            when List.exists
                   (function
                     | Mixfix.Leaf { Parse.form = Parse.Dot field; _ } ->
                         projections_of e ctx field <> []
                     | _ -> false)
                   arguments ->
              (* A dotted operand of an operator can project the result,
                 just like a dotted argument of an ordinary clause head. *)
              applied e ctx (Lhs_name (name, origin.first, [])) arguments
          | _ -> Lhs_name (name, origin.first, arguments)))
  | Mixfix.Section (_, _, origin, _)
  | Mixfix.Section_ends (_, origin, _, _)
  | Mixfix.Section_holes (_, origin, _, _)
  | Mixfix.Section_operand (origin, _) ->
      Session.fail e origin.first "an operator section is not a pattern"
  | Mixfix.Leaf atom -> Session.fail e atom.first "expected a function clause"

(* Apply a head to its arguments. [.π] with [π] a field projects what stands
   before it; any other argument is a pattern. *)
and applied e ctx lhs arguments =
  match arguments with
  | [] -> lhs
  | Mixfix.Leaf { form = Parse.Dot inner; _ } :: rest
    when projections_of e ctx inner <> [] ->
      let field = projections_of e ctx inner in
      applied e ctx (Lhs_field (lhs, field, inner, [])) rest
  | argument :: rest -> applied e ctx (extend_lhs e lhs argument) rest

let lhs e ctx (clause : Parse.clause) =
  lhs_of_tree e ctx (lhs_tree e ctx clause.lhs)

let with_argument (expr : Parse.expr) =
  let irrelevant, expr =
    match expr.form with Parse.Dot inner -> (true, inner) | _ -> (false, expr)
  in
  match expr.form with
  | Parse.Braces inner -> (Core.Implicit, irrelevant, inner)
  | Parse.Double_braces inner -> (Core.Instance, irrelevant, inner)
  | _ -> (Core.Explicit, irrelevant, expr)

(* Only visible ordinary with-expressions require written patterns. Hidden
   ones alone can still introduce an ellipsis clause. *)
let rec build_nodes ~allow_named e ctx name
    (clauses : (int * Parse.clause * lhs) list) parent =
  match clauses with
  | [] -> []
  | (token, clause, lhs) :: rest ->
      let patterns, inherited =
        match (lhs, parent) with
        | Lhs_ellipsis, Some (parent : Session.node) ->
            (parent.Session.patterns, parent.with_patterns)
        | Lhs_ellipsis, None ->
            Session.fail e token "an ellipsis needs a preceding with clause"
        | Lhs_name (found, head, arguments), _ ->
            if not (String.equal found name) then
              Session.fail e head ("this clause does not define " ^ name);
            (List.map (argument_pattern e ctx) arguments, [])
        | Lhs_field (_, _, field, _), _ ->
            Session.fail e field.first
              ("this projection does not define " ^ name)
      in
      if Option.is_none parent && clause.with_patterns <> [] then
        Session.fail e token "[UnexpectedWithPatterns] Unexpected with patterns";
      let with_patterns =
        inherited @ List.map (pattern_of e ctx) clause.with_patterns
      in
      (match clause.where_ with
      | Some (Parse.Named_where module_) ->
          if
            (not allow_named) || with_patterns <> [] || clause.withs <> []
            || clause.rewrites <> [] || clause.using_ <> []
          then
            Session.unsupported e module_.module_token
              "a named where module in a with, rewrite, using, or auxiliary \
               clause"
      | _ -> ());
      let node =
        {
          Session.token;
          Session.catchall =
            (match clause.catchall with
            | None -> Session.Unmarked
            | Some pragma -> Session.Marked pragma);
          Session.patterns;
          Session.with_patterns;
          Session.rewrites = clause.rewrites;
          Session.using_ = clause.using_;
          Session.withs = clause.withs;
          Session.body = clause.rhs;
          Session.where_ = clause.where_;
          Session.children = [];
          Session.used = false;
        }
      in
      let ordinary =
        List.fold_left
          (fun count (item : Parse.with_expr) ->
            match item.inversion with
            | Some _ -> count
            | None ->
                let visibility, _, _ = with_argument item.expression in
                if visibility = Core.Explicit then count + 1 else count)
          0 clause.withs
      in
      if
        List.for_all
          (fun (item : Parse.with_expr) -> Option.is_some item.inversion)
          clause.withs
      then (
        (* Under a with parent, a following ellipsis clause is a sibling:
           [... | p with () ← e] has no body and no clauses of its own. *)
        (match (clause.withs, clause.rhs, rest, parent) with
        | _ :: _, None, (_, _, Lhs_ellipsis) :: _, None ->
            Session.fail e token "an inline with does not take separate clauses"
        | _ -> ());
        node :: build_nodes ~allow_named e ctx name rest parent)
      else
        let wanted = List.length with_patterns + ordinary in
        let rec split children = function
          | ((_, (child : Parse.clause), child_lhs) as entry) :: rest
            when child_lhs = Lhs_ellipsis
                 || (ordinary > 0 && List.length child.with_patterns >= wanted)
            ->
              split (entry :: children) rest
          | rest -> (List.rev children, rest)
        in
        let children, rest = split [] rest in
        node.Session.children <-
          build_nodes ~allow_named:false e ctx name children (Some node);
        node :: build_nodes ~allow_named:false e ctx name rest parent

let rec unused_node nodes =
  List.find_map
    (fun node ->
      if node.Session.children <> [] then unused_node node.children
      else if node.used then None
      else Some node)
    nodes

(* Constructor field binders, read from the normalized constructor type. *)
let field_binders e constructor =
  let info = Session.constructor_of e constructor in
  let rec skip count term =
    if count = 0 then term
    else
      match term with
      | Core.Pi (_, _, body) -> skip (count - 1) body
      | _ -> raise (Core.Internal "constructor parameter telescope")
  in
  let rec collect count term =
    if count = 0 then []
    else
      match term with
      | Core.Pi (binder, _, body) -> binder :: collect (count - 1) body
      | _ -> raise (Core.Internal "constructor field telescope")
  in
  collect info.Core.fields
    (skip info.parameters (Core.global e.Session.core constructor).Core.type_)

(* A record pattern names each of its explicit patterns by its field. *)
let by_field (pattern : Session.arg_pattern) =
  pattern.Session.visibility = Core.Explicit && Option.is_some pattern.argument

let align_fields e (binders : Core.binder list)
    (patterns : Session.arg_pattern list) =
  let placed =
    List.map
      (fun (binder : Core.binder) ->
        match
          List.find_opt
            (fun (pattern : Session.arg_pattern) ->
              Option.equal String.equal pattern.Session.argument
                (Some binder.Core.name))
            patterns
        with
        | Some pattern -> pattern.Session.pattern
        | None -> Session.P_wild)
      binders
  in
  List.iter
    (fun (pattern : Session.arg_pattern) ->
      if
        not
          (List.exists
             (fun (binder : Core.binder) ->
               Option.equal String.equal pattern.Session.argument
                 (Some binder.Core.name))
             binders)
      then
        Session.fail e pattern.origin
          ("not a field of this record: " ^ Option.get pattern.argument))
    patterns;
  placed

let align e token (binders : Core.binder list)
    (patterns : Session.arg_pattern list) =
  if
    List.exists by_field patterns
    || (patterns = [] && Lex.matches e.Session.tokens token "record")
  then
    (* [record {}] leaves every field a wildcard. *)
    align_fields e binders patterns
  else
    let rec go (binders : Core.binder list)
        (patterns : Session.arg_pattern list) =
      match (binders, patterns) with
      | [], [] -> []
      | [], extra :: _ ->
          Session.fail e extra.Session.origin
            "too many arguments in a constructor pattern"
      | binder :: binders, pattern :: rest
        when binder.Core.visibility = pattern.Session.visibility
             &&
             match pattern.argument with
             | None -> true
             | Some name -> String.equal name binder.name ->
          pattern.pattern :: go binders rest
      | binder :: binders, _ when binder.Core.visibility <> Core.Explicit ->
          Session.P_wild :: go binders patterns
      | _ :: _, [] ->
          Session.fail e token "too few arguments in a constructor pattern"
      | _ :: _, pattern :: _ ->
          Session.fail e pattern.Session.origin "unexpected hidden pattern"
    in
    go binders patterns

let absorb row (pattern, slot) =
  let rec go row = function
    | Session.P_var (name, token) ->
        {
          row with
          Session.bindings =
            { Session.name; Session.slot; Session.token }
            :: row.Session.bindings;
        }
    | Session.P_wild -> row
    | Session.P_dot expr -> { row with Session.dots = (expr, slot) :: row.dots }
    | Session.P_as (name, token, inner) ->
        go
          {
            row with
            Session.bindings =
              { Session.name; Session.slot; Session.token } :: row.bindings;
          }
          inner
    | ( Session.P_con _ | Session.P_forced _ | Session.P_literal _
      | Session.P_absurd _ ) as pattern ->
        { row with Session.active = row.active @ [ (pattern, slot) ] }
  in
  go row pattern

let canonical e ctx slot =
  match
    Core.force e.Session.core (Context.slot_value e.Session.core ctx slot)
  with
  | Core.VCon (constructor, fields) -> Some (constructor, List.rev fields)
  | Core.VDef _ as value -> (
      match Core.path_constructor e.core value with
      | Some (constructor, fields, _) -> Some (constructor, List.rev fields)
      | None -> None)
  | Core.VLit ((Core.Nat _ | Core.Wide_nat _) as number) -> (
      match (Session.builtin e "ZERO", Session.builtin e "SUC") with
      | Some zero, Some suc ->
          if Core.natural_zero number then Some (zero, [])
          else
            Some
              ( suc,
                [ { Core.operand_raw = Core.VLit (Core.natural_pred number) } ]
              )
      | _ -> None)
  | _ -> None
