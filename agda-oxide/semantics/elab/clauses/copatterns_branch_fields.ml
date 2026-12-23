module Arguments = Copatterns_sibling_arguments

(* A later branch can project again after the second field takes
   arguments, as in [fst (snd (f (suc n)) x i)]. *)
let nested_branches clauses =
  List.exists
    (function
      | _, _, Patterns.Lhs_field (Patterns.Lhs_field (_, _, _, _ :: _), _, _, _)
        ->
          true
      | _ -> false)
    clauses

(* Whether the clause is just a left and a right side. *)
let is_plain (clause : Parse.clause) =
  clause.where_ = None && clause.withs = [] && clause.rewrites = []
  && clause.using_ = [] && clause.with_patterns = []
  && Option.is_some clause.rhs

(* Whether the argument splits on a constructor not yet in [seen], and on
   nothing below it. *)
let starts_branch e ctx seen arg =
  match Patterns.pattern_of e ctx arg with
  | Session.P_con ([ id ], children, _)
    when (not (Session.Ids.mem seen id))
         && (not
               (Term.eta_record e.Session.core
                  (Session.constructor_of e id).Term.datatype))
         && List.for_all Arguments.is_irrefutable children ->
      Session.Ids.replace seen id ();
      true
  | _ -> false

(* Whether an argument repeats the one that started its branch. *)
let continues_branch e start arg =
  match start with
  | Some first -> Arguments.same_atom e first arg
  | None -> false

(* A constructor may need the first field to determine its hidden
   parameters. Keep the shared field helpers for direct values. *)
let needs_parameters e ctx ~first = function
  | ( _,
      { Parse.rhs = Some { form = Raw_app (head :: _ :: _); _ }; _ },
      Patterns.Lhs_field (_, [ field ], _, []) )
    when field <> first -> (
      Term.tick e.Session.core;
      match
        Option.map Session.alias_target (Session.named_entity e ctx head)
      with
      | Some (Session.Constructors uses) ->
          List.exists
            (fun use ->
              Term.tick e.core;
              (Session.constructor_of e use.Session.constructor).Term.parameters
              > 0)
            uses
      | _ -> false)
  | _ -> false

(* Whether the clauses are complete runs of all the fields in declaration
   order, with one run for each constructor. *)
let has_runs e ctx fields clauses =
  let count = Array.length fields in
  let seen = Session.Ids.create 4 in
  let rec collect index start = function
    | [] -> index = 0
    | ( _,
        clause,
        Patterns.Lhs_field
          ( Patterns.Lhs_name
              (_, _, [ Mixfix.Leaf ({ form = Parse.Paren _; _ } as arg) ]),
            [ field ],
            atom,
            [] ) )
      :: rest
      when field = fields.(index) && is_plain clause ->
        Term.tick e.Session.core;
        (match Session.field_of e ctx atom with
        | Some (id, _) -> field = id
        | None -> false)
        &&
        if index = 0 then
          starts_branch e ctx seen arg && collect 1 (Some arg) rest
        else
          continues_branch e start arg
          && collect ((index + 1) mod count) start rest
    | _ -> false
  in
  count >= 2
  && List.length clauses > count
  && List.exists (needs_parameters e ctx ~first:fields.(0)) clauses
  && collect 0 None clauses

(* The argument that selects a branch: the only one after the named implicits.
   The later merge still checks all named binders for agreement and capture. *)
let rec branch_argument e ctx = function
  | [ Mixfix.Leaf ({ Parse.form = Parse.Ident | Parse.Paren _; _ } as arg) ] ->
      Some arg
  | args -> (
      match Arguments.named_implicit e ctx args with
      | Some (_, rest) ->
          Term.tick e.Session.core;
          branch_argument e ctx rest
      | None -> None)

let same_expression e a b =
  match (a, b) with
  | Mixfix.Leaf a, Mixfix.Leaf b -> Arguments.same_atom e a b
  | _ -> false

(* The first component can itself be given by a complete pair of projections.
   Read that pair as one clause of the first field, for the branch test only.
   The lambda still checks both original clauses at the refined type. *)
let join_nested_pair e fields = function
  | ( token,
      clause,
      Patterns.Lhs_field
        ( (Patterns.Lhs_field (Patterns.Lhs_name (_, _, args), [ outer ], _, [])
           as inner),
          [ first ],
          _,
          [] ) )
    :: ( _,
         next,
         Patterns.Lhs_field
           ( Patterns.Lhs_field
               (Patterns.Lhs_name (_, _, next_args), [ next_outer ], _, []),
             [ second ],
             _,
             [] ) )
    :: rest
    when outer = fields.(0)
         && outer = next_outer && first = outer
         && second = fields.(1)
         && is_plain next
         && List.equal (same_expression e) args next_args ->
      Some ((token, clause, inner) :: rest)
  | _ -> None

let without_leading_variable e ctx = function
  | Mixfix.Leaf ({ Parse.form = Parse.Ident; _ } as atom) :: (_ :: _ as rest)
    when match Patterns.pattern_of e ctx atom with
         | Session.P_var _ -> true
         | _ -> false ->
      rest
  | args -> args

(* Whether the clauses give a complete pair in each of several disjoint
   constructor branches. Checking all first fields together would hide even
   the first branch from its own dependent second field. *)
let has_pairs e ctx fields clauses =
  let joined = join_nested_pair e fields clauses in
  let is_joined = Option.is_some joined in
  let clauses = Option.value joined ~default:clauses in
  let argument args =
    branch_argument e ctx
      (if is_joined then without_leading_variable e ctx args else args)
  in
  let seen = Session.Ids.create 4 in
  (* [start] began the current branch, which is [complete] once it has a
     second field. *)
  let rec collect start ~complete = function
    | [] -> complete
    | (_, clause, lhs) :: rest -> (
        Term.tick e.Session.core;
        let inner, is_nested =
          match lhs with
          | Patterns.Lhs_field ((Patterns.Lhs_field _ as inner), _, _, _) ->
              (inner, true)
          | _ -> (lhs, false)
        in
        is_plain clause
        &&
        match inner with
        | Patterns.Lhs_field
            (Patterns.Lhs_name (_, _, args), [ field ], _, after) -> (
            match argument args with
            | None -> false
            | Some arg when field = fields.(0) ->
                (complete || Option.is_none start)
                && (not is_nested) && after = []
                && starts_branch e ctx seen arg
                && collect (Some arg) ~complete:false rest
            | Some arg ->
                field = fields.(1)
                && continues_branch e start arg
                && collect start ~complete:true rest)
        | _ -> false)
  in
  (is_joined || nested_branches clauses)
  && collect None ~complete:false clauses
  && Session.Ids.length seen > 1

(* In [fst (f (left x)), snd (f (left x)), …] grouping by field
   would hide the first projection until its other branches are known.
   Split first only for complete runs in declaration order. Each run
   must bind the same names and start with a fresh constructor. *)
let branch_fields (e : Session.state) ctx data clauses =
  match Session.datatype_of e data with
  | Some info
    when info.Term.record && info.eta && info.defined
         && not (Session.Ids.mem e.session.coinductive data) ->
      let fields = info.projections in
      has_runs e ctx fields clauses
      || (Array.length fields = 2 && has_pairs e ctx fields clauses)
  | _ -> false
