module Values = Reflection_values
module Queries = Reflection_queries
module Declarations = Reflection_declarations

(* Ask only whether a tactic blocks on this applied relation or on a
   fresh endpoint of a path it unifies with it. Keep the argument spine
   opaque. A tactic that inspects the spine must take the normal route.
   No solution or newly created hole can leave this trial. *)
let blocks_on_relation (r : Values.run) ctx tactic hole ty target =
  let e = r.e in
  let core = e.core in
  let first = Term.meta_count core in
  let exception Stop of bool in
  let stop () = raise (Stop false) in
  let within, restore = Values.checkpoint r in
  let probe () =
    let h = Declarations.reflect_hole r ctx hole ty in
    let goal =
      Session.eval e ctx
        (Quotation.construct r.kit.meta
           [ Term.Lit (Term.Metavariable target); Term.Def Term.erased ])
    in
    let unit = Term.VCon (r.unit, []) in
    let endpoint value =
      match Eval.force core value with
      | Term.VFlex (m, _) when m >= first && Session.Generated.mem m !(r.holes)
        ->
          m
      | _ -> stop ()
    in
    let rec run fuel normalising endpoints stack computation =
      if fuel = 0 then stop ();
      Term.tick core;
      let step = run (fuel - 1) normalising in
      let next endpoints value =
        match stack with
        | [] -> stop ()
        | fn :: rest -> step endpoints rest (Eval.apply core fn value)
      in
      let id, args =
        match Eval.force core computation with
        | Term.VDef (id, spine) ->
            (List.assoc_opt id r.operations, Values.arguments r spine)
        | _ -> stop ()
      in
      match (id, args) with
      | Some "AGDATCMWITHNORMALISATION", [ _; _; flag; body ] when stack = [] ->
          run (fuel - 1) (Queries.boolean r flag) endpoints [] body
      | Some "AGDATCMWITHREDUCEDEFS", [ _; _; options; body ]
        when stack = [] && not normalising -> (
          match Declarations.exclusions r options with
          | Values.Functions ids when Reflected_clauses.arithmetic e ids ->
              step endpoints [] body
          | _ -> stop ())
      | Some "AGDATCMBIND", [ _; _; _; _; action; fn ] ->
          step endpoints (fn :: stack) action
      | Some "AGDATCMRETURN", [ _; _; value ] -> next endpoints value
      | Some "AGDATCMINFERTYPE", [ arg ] when arg == h -> next endpoints goal
      | Some "AGDATCMREDUCE", [ arg ] when arg == goal -> next endpoints goal
      | Some "AGDATCMCHECKTYPE", [ value; domain ]
        when (not normalising)
             &&
             match Values.view r value with
             | Term.VCon (id, []) -> id = r.kit.unknown
             | _ -> false ->
          next endpoints (Declarations.checked_hole r ctx domain)
      | Some "AGDATCMDEBUGPRINT", [ key; level; parts ] ->
          Declarations.debug_print r ctx key level parts;
          next endpoints unit
      | Some "AGDATCMUNIFY", [ arg; path ] when arg == goal && endpoints = []
        -> (
          let checked, _ = Reflected_terms.type_of r ctx path in
          let value = Session.eval e ctx checked in
          match Session.path_type e value with
          | Some (_, _, x, y) ->
              let ends = [ endpoint x; endpoint y ] in
              Unify.equate core ctx.Context.level ty value;
              next ends unit
          | _ -> stop ())
      | Some "AGDATCMBLOCK", [ _; _; arg ] -> (
          match Values.view r arg with
          | Term.VCon (id, [ m ])
            when Some id = Session.builtin e "AGDABLOCKERMETA" -> (
              match Eval.force_operand core m with
              | Term.VLit (Term.Metavariable id) ->
                  raise
                    (Stop
                       ((id = target || List.mem id endpoints)
                       && not (Term.meta_solved core id)))
              | _ -> stop ())
          | _ -> stop ())
      | _ -> stop ()
    in
    run 64 false [] [] (Eval.apply_tactic core ctx.Context.env tactic h)
  in
  Fun.protect ~finally:restore (fun () ->
      match Unify.undo_on_error core (fun () -> within probe) with
      | _ -> false
      | exception Stop result -> result
      | exception (Term.Mismatch | Values.Failed _) -> false)

(* An untyped lambda traversed under extendContext can introduce an
   unused domain and universe. Track only the exact fresh pair created
   by an unknown domain. The trial checkpoint covers reused indices. *)
let context_entry (r : Values.run) ctx text argument =
  let core = r.e.core in
  let first = Term.meta_count core in
  let binder, domain = Queries.context_entry r ctx text argument in
  (match domain with
  | Term.VFlex (id, _)
    when !(r.catching) > 0 && id = first + 1 && Term.meta_count core = first + 2
    -> (
      match Values.view r argument with
      | Term.VCon (_, [ _; ty ]) -> (
          match Values.view r (Eval.force_operand core ty) with
          | Term.VCon (tag, []) when tag = r.kit.unknown ->
              r.local_domains :=
                Session.Generated.add id first !(r.local_domains)
          | _ -> ())
      | _ -> ())
  | _ -> ());
  (binder, domain)

(* [inferType unknown] asks for the type of a fresh, unused expression.
   Its type is itself a hole with the original context as its spine.
   Keep the same pair of typed obligations as for an unknown domain. *)
let inferred_unknown (r : Values.run) (ctx : Session.ctx) term =
  let e = r.e in
  let first = Term.meta_count e.core in
  let domain, sort = Reflected_terms.type_of r ctx term in
  let rec direct i = function
    | [] -> i = -1
    | Term.Var j :: rest when i = j ->
        Term.tick e.core;
        direct (i - 1) rest
    | _ -> false
  in
  match Term.spine_view [] domain with
  | Term.Meta id, args
    when id = first + 1
         && Term.meta_count e.core = first + 2
         && direct (ctx.level - 1) args
         && List.for_all
              (fun (b : Term.binder) ->
                b.visibility = Term.Explicit && not b.erased)
              ctx.binders
         && (ctx.level = 0
            || Values.variable r ctx (ctx.level - 1) = Some (ctx.level - 1)) ->
      r.local_domains := Session.Generated.add id first !(r.local_domains);
      r.holes :=
        Session.Generated.add id (domain, Term.VSort sort, ctx, None) !(r.holes);
      Session.eval e ctx (Reflection_holes.trial_hole r ctx domain)
  | _ ->
      Session.unsupported e r.token "the local context of an inferred type hole"

(* A trial may start by asking for [checkType unknown unknown] and then
   check the term as an argument. The exact fresh domain must have been
   solved to a datatype before its unused term can be discarded. *)
let trial_argument (r : Values.run) first =
  let core = r.e.core in
  match Session.Generated.find_opt (first + 1) !(r.holes) with
  | Some (_, (Term.VFlex (id, _) as ty), scope, None)
    when id = first && scope.env == r.origin.env && Term.meta_solved core id
         && not (Term.meta_solved core (id + 1)) -> (
      match Eval.force core ty with
      | Term.VDef (data, _) as value
        when data >= 0
             && Option.is_some (Session.datatype_of r.e data)
             && not
                  (Instances.exists_meta
                     (fun _ -> true)
                     (Eval.quote core scope.level value)) ->
          Some ty
      | _ -> None)
  | _ -> None

(* Only a rollback can discard a queried instance, an unused domain
   pair or a checked argument. Leave all other work to the ordinary checks. *)
let discarded_holes (r : Values.run) first operation result earlier =
  let e = r.e in
  let query = fst !(r.queried) in
  let fresh i = i >= first && not (Term.meta_solved e.core i) in
  let none _ = false in
  let argument =
    if operation = "runSpeculative" then trial_argument r first else None
  in
  let local i (head : Session.obligation) =
    i <> first + 1
    || Option.fold ~none:true
         ~some:(fun domain ->
           head.obligation_type == domain
           && head.obligation_token = r.token
           && head.obligation_ctx.env == r.origin.env)
         argument
  in
  if
    operation <> "runSpeculative"
    || query < first
       && Session.Generated.is_empty !(r.local_domains)
       && Option.is_none argument
  then none
  else
    match Values.view r (Declarations.returned_value result) with
    | Term.VCon (pair, [ _; flag ])
      when pair = Declarations.sigma_pair r
           && not (Queries.boolean r (Eval.force_operand e.core flag)) ->
        let discard i =
          let id =
            if Session.Generated.mem i !(r.local_domains) then i else i + 1
          in
          fresh i
          && (i = query
             || (i = first + 1 && Option.is_some argument)
             ||
             match Session.Generated.find_opt id !(r.local_domains) with
             | Some level -> fresh id && fresh level
             | None -> false)
        in
        let rec remove acc = function
          | tail when tail == earlier -> List.rev_append acc tail
          | head :: rest -> (
              Term.tick e.core;
              match head.Session.obligation_meta with
              | Term.VFlex (i, _) when discard i && local i head ->
                  remove acc rest
              | _ -> remove (head :: acc) rest)
          | [] ->
              Session.unsupported e r.token
                "runSpeculative across a changed obligation queue"
        in
        e.obligations <- remove [] e.obligations;
        discard
    | _ -> none

(* A discarded action may return ordinary data, but no captured
   environment, new metavariable or private reflection key can escape.
   Inspect raw operands conservatively, without forcing a meta through a
   solution about to be rolled back. *)
let rec require_data (r : Values.run) value =
  let core = r.e.core in
  let depth = Term.depth core in
  Term.tick core;
  Term.enter core;
  (match value with
  | Term.VCon (_, fields) ->
      List.iter (fun field -> require_data r field.Term.operand_raw) fields
  | Term.VLit (Term.Metavariable _) ->
      Session.unsupported r.e r.token "a metavariable escaping runSpeculative"
  | Term.VLit _ -> ()
  | _ ->
      Session.unsupported r.e r.token
        "a non-data result escaping runSpeculative");
  Term.restore_depth core depth

(* A discarded instance lookup can return the selected closed record.
   Reload the original global instead of retaining any trial closures. *)
let discarded_value (r : Values.run) first (ctx : Session.ctx) item =
  let core = r.e.core in
  let data () =
    require_data r item;
    item
  in
  match !(r.queried) with
  | id, Some global when id >= first -> (
      match Eval.force core item with
      | Term.VCon (head, _) as value -> (
          let original = Eval.eval core [] (Term.Def global) in
          match Eval.force core original with
          | Term.VCon (other, _) when head = other ->
              let expected = Eval.quote core 0 original in
              if Term.equal_terms (Eval.quote core ctx.level value) expected
              then original
              else data ()
          | _ -> data ())
      | _ -> data ())
  | _ -> data ()
