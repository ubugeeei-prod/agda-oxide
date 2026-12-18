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

let matches_argument (binder : Term.binder) visibility argument =
  binder.visibility = visibility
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

let notation_patterns e token (notation : Session.notation) arguments =
  let holes = Array.of_list arguments in
  List.map
    (function
      | Parse.Explicit, None, [], index ->
          Term.tick e.Session.core;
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
          raise (Term.Internal "a generated pattern outside its declaration"))
  | Parse.Absurd -> Session.P_absurd expr.first
  | Parse.Dot inner -> Session.P_dot inner
  | Parse.As (name, inner) -> (
      let binder = { expr with form = Parse.Ident; last = name } in
      let ignored kind =
        Session.warn e name AsPatternShadowsConstructorOrPatternSynonym
          ("Name bound in @-pattern ignored because it shadows a " ^ kind);
        pattern_of e ctx inner
      in
      match Session.pattern_entity e name (Session.find_entity e binder) with
      | Some (Session.Constructors _) -> ignored "constructor"
      | Some (Session.Synonym _) -> ignored "pattern synonym"
      | _ -> Session.P_as (Session.text e name, name, pattern_of e ctx inner))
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
            && not (Term.natural_zero number)
          then
            Session.fail e expr.first
              "negative literals cannot be used in patterns";
          match (Session.builtin e "ZERO", Session.builtin e "SUC", number) with
          | Some zero, Some suc, Term.Nat number when number <= 256 ->
              let rec build count =
                if count = 0 then Session.P_con ([ zero ], [], expr.first)
                else
                  Session.P_con
                    ( [ suc ],
                      [
                        {
                          Session.visibility = Term.Explicit;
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
              Session.P_literal (Term.text bytes, expr.first)
          | Ok (Lex.Scalar scalar) ->
              if scalar >= 0xd800 && scalar <= 0xdfff then
                Session.fail e expr.first
                  "a character literal cannot be a surrogate";
              Session.P_literal (Term.Character scalar, expr.first))
      | _ -> raise (Term.Internal "unrecognized literal pattern"))
  | Parse.Record_expr fields -> record_pattern e ctx expr fields
  | Parse.Equal _ -> Session.unsupported e expr.first "cubical face constraints"
  | _ -> Session.fail e expr.first "this is not a pattern"

(* [record { f = p }] is a record's constructor applied to the written field
   patterns. The written names select the candidate records, and the type the
   pattern is checked against chooses among them, as for an overloaded
   constructor. The patterns are explicit and named by their fields: [align]
   places them by name, and every field that is not written is a wildcard. *)
and record_pattern (e : Session.state) ctx (expr : Parse.expr) fields =
  let constructors =
    List.fold_left
      (fun constructors (id, _) ->
        match
          Option.bind (Session.record_origin e id) (Session.datatype_of e)
        with
        | Some info ->
            let constructor = info.Term.constructors.(0) in
            if List.exists (Int.equal constructor) constructors then
              constructors
            else constructor :: constructors
        | None -> raise (Term.Internal "record origin"))
      []
      (Heads.records_with_fields e fields)
  in
  (* A private record can escape through the type of a public function.
     An empty candidate list leaves the choice to the scrutinee's type. *)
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
                Term.short_name (Term.global e.core projection).Term.name
              in
              List.iter
                (fun (token, _) ->
                  if Lex.matches e.tokens token name then
                    Session.note_global e token projection)
                fields)
            info.Term.projections
      | None -> ())
  | _ -> ());
  List.iteri
    (fun index (name, _) ->
      List.iteri
        (fun other (later, _) ->
          if other > index && Lex.matches e.tokens later (Session.text e name)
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
            Session.visibility = Term.Explicit;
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
      raise (Term.Resource_exhausted Term.Steps)

(* In [(x · y) a b] only x and y occupy the operator's holes. Trailing
   constructor arguments retain their written visibility and names. *)
and operator_pattern e ctx name origin arguments trailing =
  let operands arguments =
    let supplied =
      List.map
        (fun argument ->
          {
            Session.visibility = Term.Explicit;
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
  let constructor uses arguments =
    let ids = constructor_pattern e origin.Parse.first uses in
    Session.note_parts e origin.first name;
    Session.P_con (ids, operands arguments, origin.first)
  in
  match pattern_operator e origin name with
  | Some { entity = Session.Constructors uses; _ } -> constructor uses arguments
  | Some
      {
        entity =
          Session.Notation
            ({ target = Session.Constructors uses; _ } as notation);
        _;
      } ->
      constructor uses (notation_patterns e origin.first notation arguments)
  | Some { entity = Session.Synonym synonym; _ } ->
      Synonyms.pattern e origin.first synonym (operands arguments)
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
      Session.visibility = Term.Explicit;
      Session.argument = None;
      Session.pattern = pattern_of_tree e ctx tree;
      Session.origin = Operators.tree_token e tree;
    }
  in
  match tree with
  | Mixfix.Leaf atom -> (
      let #(modifier, form) = argument_form atom in
      match form with
      | Parse.Braces inner -> hidden modifier Term.Implicit inner
      | Parse.Double_braces inner -> hidden modifier Term.Instance inner
      | _ -> explicit ())
  | _ -> explicit ()
