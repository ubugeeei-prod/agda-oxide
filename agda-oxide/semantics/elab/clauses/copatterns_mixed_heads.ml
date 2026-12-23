module Arguments = Copatterns_sibling_arguments

let projected (_, _, lhs) =
  match lhs with Patterns.Lhs_field _ -> true | _ -> false

(* The clause of a copattern lambda for one projection of a branch, which has
   the arguments [args] outside the lambda. *)
let lambda_clause e ctx args (clause : Parse.clause) ids (atom : Parse.expr)
    after =
  let token = atom.first in
  let refuse_form () =
    Session.unsupported e token "a mixed projection clause in this form"
  in
  (* The lambda resolves its projections inside the branch. Do not
     reinterpret a field as a dot pattern under a shadowing binder. *)
  let spelling = Session.text e token in
  if
    clause.withs <> [] || clause.rewrites <> [] || clause.using_ <> []
    || clause.with_patterns <> []
    || List.exists (Arguments.mentions e spelling) args
    || ids = []
    || Session.fields_of e ctx atom <> ids
  then refuse_form ();
  let argument = function
    | Mixfix.Leaf expr -> expr
    | _ ->
        Session.unsupported e token
          "an operator pattern after a mixed projection"
  in
  let patterns =
    { atom with form = Parse.Dot atom } :: List.map argument after
  in
  let local_where =
    match clause.where_ with
    | None -> None
    | Some (Parse.Local_where locals) when Option.is_some clause.rhs ->
        Some locals
    | Some _ -> refuse_form ()
  in
  { Parse.patterns; body = clause.rhs; local_where }

(* Unroll nested projections to the same sequence of dotted fields
   that a copattern lambda would contain. Resolve each field before
   lowering, and never move it past an intervening binder. *)
let flatten e ctx (token, clause, lhs) =
  (* The [suffix] holds the projections outside the one being read. *)
  let rec collect suffix = function
    | Patterns.Lhs_field
        ((Patterns.Lhs_name (_, _, args) as root), ids, atom, trailing) ->
        let scope = trailing @ args in
        let after =
          List.concat_map
            (fun (ids, atom, after) ->
              Term.tick e.Session.core;
              let part = lambda_clause e ctx scope clause ids atom after in
              List.map (fun pattern -> Mixfix.Leaf pattern) part.patterns)
            suffix
        in
        Patterns.Lhs_field (root, ids, atom, trailing @ after)
    | Patterns.Lhs_field
        ((Patterns.Lhs_field (_, _, _, []) as inner), ids, atom, after) ->
        Term.tick e.core;
        collect ((ids, atom, after) :: suffix) inner
    | _ -> lhs
  in
  match lhs with
  | Patterns.Lhs_field
      ( (Patterns.Lhs_field (Patterns.Lhs_name _, _, _, _ :: _) as inner),
        ids,
        atom,
        after ) ->
      (* The intervening arguments stay before the next projection.
         Include them in the check for a shadowed field name. *)
      (token, clause, collect [ (ids, atom, after) ] inner)
  | Patterns.Lhs_field (Patterns.Lhs_field _, _, _, _) ->
      (token, clause, collect [] lhs)
  | _ -> (token, clause, lhs)

(* Whether a pattern is a record constructor over irrefutable patterns. *)
let is_record_witness e ctx expr =
  match Patterns.pattern_of e ctx expr with
  | Session.P_con ([ id ], fields, _) ->
      Term.eta_record e.Session.core (Session.constructor_of e id).Term.datatype
      && List.for_all Arguments.is_irrefutable fields
  | _ -> false

(* Whether an explicit pattern splits nothing. *)
let is_trailing e ctx expr =
  match Patterns.argument_form expr with
  | #(_, (Braces _ | Double_braces _)) -> false
  | _ -> (
      match Patterns.pattern_of e ctx expr with
      | Session.P_var _ | Session.P_wild | Session.P_dot _ -> true
      | _ -> false)

(* The arguments that select the outer branch, and those left to each field.
   In [fst (f true x y)] and [snd (f true x .x) refl] only the
   constructor selects the outer branch. Keep the trailing patterns
   in the field clauses so splitting on [refl] can force [.x]. *)
let split e ctx clauses args following =
  let leaves_branch prefix (_, _, lhs) =
    Term.tick e.Session.core;
    match lhs with
    | Patterns.Lhs_name (_, _, other) -> Arguments.separate e ctx prefix other
    | Patterns.Lhs_field _ -> true
    | Patterns.Lhs_ellipsis -> false
  in
  let rec take ~has_record suffix = function
    (* The record witness after a constructor can use different field
       names or wildcards in each projection. Leave each irrefutable
       pattern inside its own clause, with coverage checked there. *)
    | Mixfix.Leaf ({ Parse.form = Paren _; _ } as expr) :: rest
      when is_record_witness e ctx expr ->
        Term.tick e.core;
        take ~has_record:true (expr :: suffix) rest
    | Mixfix.Leaf
        ({ Parse.form = Ident | Underscore | Dot _ | Paren _; _ } as expr)
      :: rest
      when is_trailing e ctx expr ->
        Term.tick e.core;
        take ~has_record (expr :: suffix) rest
    | head :: _ as reversed
      when suffix <> [] && Option.is_some (Arguments.constructor e ctx head) ->
        let prefix = List.rev reversed in
        (* A whole-value clause may still need the trailing arguments.
           Move a record pattern only if every whole-value clause,
           even an earlier one, selects a disjoint branch. *)
        let others =
          if has_record && not (List.for_all projected clauses) then clauses
          else following
        in
        if List.for_all (leaves_branch prefix) others then (prefix, suffix)
        else (args, [])
    | _ -> (args, [])
  in
  take ~has_record:false [] (List.rev args)

(* An inner binder cannot shadow an outer variable or capture a
   reference in an earlier dot pattern. Check nested patterns too. *)
let rec refuse_shadowing e prefix pattern =
  let check name token =
    if List.exists (Arguments.mentions e name) prefix then
      Session.unsupported e token
        "a shadowed variable in a mixed projection clause"
  in
  Term.tick e.Session.core;
  match pattern with
  | Session.P_var (name, token) -> check name token
  | Session.P_as (name, token, nested) ->
      check name token;
      refuse_shadowing e prefix nested
  | Session.P_con (_, children, _) | Session.P_forced (_, children, _) ->
      List.iter
        (fun (child : Session.arg_pattern) ->
          refuse_shadowing e prefix child.pattern)
        children
  | Session.P_dot _ | Session.P_literal _ | Session.P_wild | Session.P_absurd _
    ->
      ()

(* One field of a branch whose arguments [args] are split into the [prefix]
   outside the lambda and the [suffix] inside it. *)
let branch_clause e ctx args (prefix, suffix) clause ids atom after =
  let part = lambda_clause e ctx args clause ids atom after in
  List.iter
    (fun arg -> refuse_shadowing e prefix (Patterns.pattern_of e ctx arg))
    suffix;
  List.iter
    (fun arg ->
      let argument = Patterns.argument_pattern e ctx arg in
      refuse_shadowing e prefix argument.Session.pattern)
    after;
  { part with patterns = suffix @ part.patterns }

(* A split can determine that just one branch returns a record. Group
   projections with identical argument patterns into a copattern
   lambda checked at the refined branch type. Keep all field patterns
   and bodies for the ordinary projection planner. *)
let mixed_branches e ctx clauses =
  let split = split e ctx clauses in
  (* Move the later fields of a branch to it, across the disjoint branches in
     [skipped]. Answers its arguments, its fields and the clauses left. *)
  let rec collect name arguments previous fields skipped = function
    | (( _,
         clause,
         Patterns.Lhs_field
           (Patterns.Lhs_name (other, _, args), ids, atom, after) ) as entry)
      :: rest as all
      when String.equal name other -> (
        let ((prefix, _) as parts) = split args rest in
        match Arguments.merge e ctx arguments previous prefix clause with
        | Some arguments ->
            let field = branch_clause e ctx args parts clause ids atom after in
            collect name arguments (clause :: previous) (field :: fields)
              skipped rest
        | None when Arguments.disjoint e ctx arguments prefix ->
            collect name arguments previous fields (entry :: skipped) rest
        | None -> (arguments, List.rev fields, List.rev_append skipped all))
    | rest -> (arguments, List.rev fields, List.rev_append skipped rest)
  in
  let rec group grouped = function
    | [] -> List.rev grouped
    | ( token,
        clause,
        Patterns.Lhs_field
          (Patterns.Lhs_name (name, head, args), ids, atom, after) )
      :: rest ->
        let ((prefix, _) as parts) = split args rest in
        let field = branch_clause e ctx args parts clause ids atom after in
        let args, fields, rest =
          collect name prefix [ clause ] [ field ] [] rest
        in
        let form = Parse.Ext_lambda (None, fields) in
        let rhs = { Parse.first = atom.first; last = atom.last; form } in
        let clause = { clause with rhs = Some rhs; where_ = None } in
        group
          ((token, clause, Patterns.Lhs_name (name, head, args)) :: grouped)
          rest
    | (token, _, Patterns.Lhs_field _) :: _ ->
        Session.unsupported e token "a nested mixed projection"
    | entry :: rest -> group (entry :: grouped) rest
  in
  group [] (List.map (flatten e ctx) clauses)
