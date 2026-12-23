let pattern_of, pattern_of_tree, argument_pattern =
  Patterns_arguments.(pattern_of, pattern_of_tree, argument_pattern)

let operator_fields, pending_notation, lhs_tree =
  Patterns_heads.(operator_fields, pending_notation, lhs_tree)

let matches_argument, pattern_operator, notation_patterns =
  Patterns_arguments.(matches_argument, pattern_operator, notation_patterns)

let[@inline] argument_form atom = Patterns_arguments.argument_form atom

(* In a let, a qualified constructor can head a record pattern but
   cannot name a new function. The binder checks the constructor and
   its fields against the inferred type of the right-hand side. *)
let record_binding e (clause : Parse.clause) =
  e.Session.shadowing
  &&
  match clause.lhs.form with
  | Record_expr _ | As _ -> true
  | Raw_app (({ form = Ident; _ } as head) :: _ :: _)
    when head.first <> head.last -> (
      match Session.find_entity e head with
      | Some (Session.Constructors _) -> true
      | _ -> false)
  | _ -> false

(* Only record constructors can bind let arguments. For a signed
   function, pass the record candidates to the ordinary clause checker
   to resolve against each domain. An inferred lambda has no such
   domain yet, so every candidate must already be a record. *)
let let_argument ~signed e (arg : Session.arg_pattern) =
  let record_constructor id =
    Term.tick e.Session.core;
    match (Term.global e.core id).Term.definition with
    | Term.Constructor { Term.datatype; _ } -> (
        match Session.datatype_of e datatype with
        | Some info -> info.Term.record
        | None -> false)
    | _ -> false
  in
  let constructors token ids =
    (* A record literal has no named constructor candidates. *)
    if List.for_all record_constructor ids then ids
    else
      match if signed then List.filter record_constructor ids else [] with
      | [] ->
          Session.fail e token
            "a let-bound function can match only on a record constructor"
      | records -> records
  in
  let rec binder = function
    | (Session.P_var _ | Session.P_wild) as pattern -> pattern
    | Session.P_as (name, token, inner) ->
        Session.P_as (name, token, binder inner)
    | Session.P_con (ids, args, token) ->
        let ids = constructors token ids in
        Session.P_con (ids, List.map field args, token)
    | Session.P_forced (ids, args, token) ->
        let ids = constructors token ids in
        Session.P_forced (ids, List.map field args, token)
    | Session.P_literal (_, token) | Session.P_absurd token ->
        Session.fail e token "not a valid let binding"
    | Session.P_dot (expr : Parse.expr) ->
        Session.fail e expr.first "not a valid let binding"
  and field (argument : Session.arg_pattern) =
    { argument with pattern = binder argument.pattern }
  in
  match arg.pattern with
  | Session.P_as (_, token, _) ->
      Session.fail e token
        "an as-pattern cannot name an argument of a let-bound function"
  | _ -> field arg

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
  | Parse.Braces inner -> (Term.Implicit, irrelevant, inner)
  | Parse.Double_braces inner -> (Term.Instance, irrelevant, inner)
  | _ -> (Term.Explicit, irrelevant, expr)

(* The patterns of a clause, and the with patterns it takes over from its
   [parent] when an ellipsis stands for both. *)
let clause_patterns e ctx name token lhs parent =
  match (lhs, parent) with
  | Lhs_ellipsis, Some (parent : Session.node) ->
      (parent.patterns, parent.with_patterns)
  | Lhs_ellipsis, None ->
      Session.fail e token "an ellipsis needs a preceding with clause"
  | Lhs_name (found, head, arguments), _ ->
      if not (String.equal found name) then
        Session.fail e head ("this clause does not define " ^ name);
      (List.map (argument_pattern e ctx) arguments, [])
  | Lhs_field (_, _, field, _), _ ->
      Session.fail e field.first ("this projection does not define " ^ name)

let node_of token (clause : Parse.clause) patterns with_patterns =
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

(* Only visible ordinary with-expressions require written patterns. Hidden
   ones alone can still introduce an ellipsis clause. *)
let is_visible_with (item : Parse.with_expr) =
  Option.is_none item.inversion
  &&
  let visibility, _, _ = with_argument item.expression in
  visibility = Term.Explicit

(* The clauses below a with that has [visible] visible expressions, after the
   [inherited] with patterns, and the clauses that follow them. *)
let split_children ~inherited ~visible rest =
  let belongs ((_, clause, lhs) : int * Parse.clause * lhs) =
    lhs = Lhs_ellipsis
    || (visible > 0 && List.length clause.with_patterns >= inherited + visible)
  in
  let rec split children = function
    | clause :: rest when belongs clause -> split (clause :: children) rest
    | rest -> (List.rev children, rest)
  in
  split [] rest

let rec build_nodes ~allow_named e ctx name
    (clauses : (int * Parse.clause * lhs) list) parent =
  match clauses with
  | [] -> []
  | (token, clause, lhs) :: rest ->
      let patterns, inherited = clause_patterns e ctx name token lhs parent in
      if Option.is_none parent && clause.with_patterns <> [] then
        Session.fail e token "[UnexpectedWithPatterns] Unexpected with patterns";
      let with_patterns =
        inherited @ List.map (pattern_of e ctx) clause.with_patterns
      in
      (match clause.where_ with
      | Some (Parse.Named_where module_)
        when (not allow_named) || with_patterns <> [] || clause.withs <> []
             || clause.rewrites <> [] || clause.using_ <> [] ->
          Session.unsupported e module_.module_token
            "a named where module in a with, rewrite, using, or auxiliary \
             clause"
      | _ -> ());
      let node = node_of token clause patterns with_patterns in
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
        let children, rest =
          split_children
            ~inherited:(List.length with_patterns)
            ~visible:(List.length (List.filter is_visible_with clause.withs))
            rest
        in
        (* Agda's scope checker requires clauses below an ordinary with,
           even when the abstracted type is empty. *)
        if children = [] then
          Session.fail e token
            ("[Syntax.MissingWithClauses] Missing with-clauses for function "
           ^ name);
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
      | Term.Pi (_, _, body) -> skip (count - 1) body
      | _ -> raise (Term.Internal "constructor parameter telescope")
  in
  let rec collect count term =
    if count = 0 then []
    else
      match term with
      | Term.Pi (binder, _, body) -> binder :: collect (count - 1) body
      | _ -> raise (Term.Internal "constructor field telescope")
  in
  collect info.Term.fields
    (skip info.parameters (Term.global e.Session.core constructor).Term.type_)

(* A record pattern names each of its explicit patterns by its field. *)
let by_field (pattern : Session.arg_pattern) =
  pattern.visibility = Term.Explicit && Option.is_some pattern.argument

let align_fields e (binders : Term.binder list)
    (patterns : Session.arg_pattern list) =
  let placed =
    List.map
      (fun (binder : Term.binder) ->
        match
          List.find_opt
            (fun (pattern : Session.arg_pattern) ->
              Option.equal String.equal pattern.argument (Some binder.name))
            patterns
        with
        | Some pattern -> pattern.pattern
        | None -> Session.P_wild)
      binders
  in
  List.iter
    (fun (pattern : Session.arg_pattern) ->
      if
        not
          (List.exists
             (fun (binder : Term.binder) ->
               Option.equal String.equal pattern.argument (Some binder.name))
             binders)
      then
        Session.fail e pattern.origin
          ("not a field of this record: " ^ Option.get pattern.argument))
    patterns;
  placed

let align e token (binders : Term.binder list)
    (patterns : Session.arg_pattern list) =
  if
    List.exists by_field patterns
    || (patterns = [] && Lex.matches e.Session.tokens token "record")
  then
    (* [record {}] leaves every field a wildcard. *)
    align_fields e binders patterns
  else
    let rec go (binders : Term.binder list)
        (patterns : Session.arg_pattern list) =
      match (binders, patterns) with
      | [], [] -> []
      | [], extra :: _ ->
          Session.fail e extra.Session.origin
            "too many arguments in a constructor pattern"
      | binder :: binders, pattern :: rest
        when binder.Term.visibility = pattern.Session.visibility
             &&
             match pattern.argument with
             | None -> true
             | Some name -> String.equal name binder.name ->
          pattern.pattern :: go binders rest
      | binder :: binders, _ when binder.Term.visibility <> Term.Explicit ->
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

let canonical (e : Session.state) ctx slot =
  match Eval.force e.core (Context.slot_value e.core ctx slot) with
  | Term.VCon (constructor, fields) -> Some (constructor, List.rev fields)
  | Term.VDef _ as value -> (
      match Eval.path_constructor e.core value with
      | Some (constructor, fields, _) -> Some (constructor, List.rev fields)
      | None -> None)
  | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) -> (
      match (Session.builtin e "ZERO", Session.builtin e "SUC") with
      | Some zero, Some suc ->
          if Term.natural_zero number then Some (zero, [])
          else
            Some
              ( suc,
                [ { Term.operand_raw = Term.VLit (Term.natural_pred number) } ]
              )
      | _ -> None)
  | _ -> None
