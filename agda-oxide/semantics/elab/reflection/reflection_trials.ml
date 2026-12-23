module Values = Reflection_values
module Queries = Reflection_queries
module Declarations = Reflection_declarations

(* Ask only whether a tactic blocks on this applied relation or on a
   fresh endpoint of a path it unifies with it. Keep the argument spine
   opaque. A tactic that inspects the spine must take the normal route.
   No solution or newly created hole can leave this trial. *)
let blocks_on_relation (r : Tc_run.t) ctx tactic hole ty target =
  let e = r.e in
  let core = e.core in
  let first = Term.meta_count core in
  let exception Stop of bool in
  let stop () = raise (Stop false) in
  let within, restore = Tc_run.checkpoint r in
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
          | Tc_run.Functions ids when Reflected_clauses.arithmetic e ids ->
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
      | exception (Term.Mismatch | Tc_run.Failed _) -> false)

(* An untyped lambda traversed under extendContext can introduce an
   unused domain and universe. Track only the exact fresh pair created
   by an unknown domain. The trial checkpoint covers reused indices. *)
let context_entry (r : Tc_run.t) ctx text argument =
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
                Session.Generated.add id (Tc_run.Domain first)
                  !(r.local_domains)
          | _ -> ())
      | _ -> ())
  | _ -> ());
  (binder, domain)

(* A fresh hole is applied to the local variables, oldest first. *)
let rec direct core i = function
  | [] -> i = -1
  | Term.Var j :: rest when i = j ->
      Term.tick core;
      direct core (i - 1) rest
  | _ -> false

(* [inferType unknown] asks for the type of a fresh, unused expression.
   Its type is itself a hole with the original context as its spine.
   Keep the same pair of typed obligations as for an unknown domain. *)
let inferred_unknown (r : Tc_run.t) (ctx : Session.ctx) term =
  let e = r.e in
  let first = Term.meta_count e.core in
  let domain, sort = Reflected_terms.type_of r ctx term in
  match Term.spine_view [] domain with
  | Term.Meta id, args
    when id = first + 1
         && Term.meta_count e.core = first + 2
         && direct e.core (ctx.level - 1) args
         && List.for_all
              (fun (b : Term.binder) ->
                b.visibility = Term.Explicit && not b.erased)
              ctx.binders
         && (ctx.level = 0
            || Numbered_variables.variable r ctx (ctx.level - 1)
               = Some (ctx.level - 1)) ->
      r.local_domains :=
        Session.Generated.add id (Tc_run.Domain first) !(r.local_domains);
      r.holes :=
        Session.Generated.add id (domain, Term.VSort sort, ctx, None) !(r.holes);
      Session.eval e ctx (Reflection_holes.trial_hole r ctx domain)
  | _ ->
      Session.unsupported e r.token "the local context of an inferred type hole"

(* A trial may start by asking for [checkType unknown unknown] and then
   check the term as an argument. The exact fresh domain must have been
   solved to a datatype before its unused term can be discarded. *)
let trial_argument (r : Tc_run.t) first =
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

(* A compatibility test can unify two applications of the same datatype
   by identifying fresh arguments. Only record the holes if both sides
   reduce to the same constructor pattern over those very holes. *)
let index_alias (r : Tc_run.t) (ctx : Session.ctx) first left right =
  let e = r.e and core = r.e.core in
  let limit = Term.meta_count core in
  let data id arity =
    id >= 0
    && Term.rewrite_rules_for core id = []
    &&
    match Session.datatype_of e id with
    | Some { Term.parameters; indices; defined = true; record = false; _ } ->
        parameters + indices = arity
    | _ -> false
  in
  let rec argument hole term =
    Term.tick core;
    match Term.spine_view [] term with
    | Term.Meta i, args -> direct core (ctx.level - 1) args && hole i
    | Term.Con c, args when c >= 0 && Term.rewrite_rules_for core c = [] -> (
        let info = Session.constructor_of e c in
        data info.datatype 0
        &&
        match args with
        | [] -> info.fields = 0
        | [ x ] -> info.fields = 1 && argument hole x
        | _ -> false)
    | _ -> false
  in
  let rec mark table i = function
    | _ when i = first -> r.local_domains := table
    | (o : Session.obligation) :: rest
      when o.obligation_ctx.env == ctx.env
           && o.obligation_token = r.token
           && (not o.obligation_irrelevant)
           && not o.obligation_binder -> (
        Term.tick core;
        match (o.obligation_meta, Eval.force core o.obligation_type) with
        | Term.VFlex (id, _), Term.VDef (ty, []) when i = id && data ty 0 ->
            mark
              (Session.Generated.add id (Tc_run.Index (first, limit, o)) table)
              (i - 1) rest
        | _ -> ())
    | _ -> ()
  in
  if
    r.handled && (not r.strict)
    && r.excluded = Tc_run.No_exclusions
    && limit >= first + 3
    && Term.meta_solved core first
    && core.postponed = []
  then
    match (Term.spine_view [] left, Term.spine_view [] right) with
    | (Term.Def f, xs), (Term.Def g, ys)
      when f = g && data f (List.length xs) && List.length xs = List.length ys
      -> (
        let arguments hole args =
          match Quotation.member_arguments e ctx r.kit f args with
          | Some args -> List.for_all (argument hole) args
          | None -> false
        in
        let next = ref (first + 1) in
        let ordered id =
          let index = !next in
          incr next;
          index = id
        in
        let normal t = Eval.quote core ctx.level (Session.eval e ctx t) in
        if
          arguments ordered xs
          && !next > first + 1
          && !next < limit && arguments ordered ys && !next = limit
        then
          let residual id =
            id > first && id < limit && not (Term.meta_solved core id)
          in
          let l = normal left in
          match Term.spine_view [] l with
          | Term.Def h, args
            when h = f && arguments residual args
                 && Term.equal_terms l (normal right) ->
              mark !(r.local_domains) (limit - 1) e.obligations
          | _ -> ())
    | _ -> ()

(* A constructor with inferred parameters may be queried for its
   remaining telescope in a speculative normalisation. Save no trial
   terms in the answer. The argument types and the result's argument
   list stay unavailable to the tactic. *)
exception Telescope of Term.term

let closed (r : Tc_run.t) ctx checked type_ sort ~normalising =
  let result =
    Reflection_domains.closed r ctx checked type_ sort ~normalising
  in
  let e = r.e and st = r.e.core in
  (match (checked, type_, result) with
  | ( Term.Con id,
      Term.VFlex (first, _),
      Term.VDef
        (h, [ Term.EApp { operand_raw = Term.VLit (Term.Metavariable key) } ]) )
    when h = Term.erased && r.speculating && normalising && !(r.catching) = 1
         && (not r.handled) && (not r.strict)
         && r.excluded = Tc_run.No_exclusions
         && r.kit.order = None && r.inserted = [] && r.clause = None
         && ctx.env == r.origin.env && id >= 0
         && id < st.scope.completed_globals
         && not (Eval.rewriting_active st) -> (
      let c = Term.constructor_info st id in
      let data = Term.datatype_info st c.datatype in
      let limit = Term.meta_count st in
      let kit = r.kit and unavailable = Term.Def Term.erased in
      let rec shape n term =
        Term.tick st;
        match term with
        | Term.Pi (binder, _, body) when n > 0 ->
            Option.map
              (fun rest ->
                Quotation.construct kit.pi
                  [
                    Quotation.arg kit binder unavailable;
                    Quotation.abstraction kit binder rest;
                  ])
              (shape (n - 1) body)
        | _ when n = 0 -> (
            match Term.spine_view [] term with
            | Term.Def d, args
              when d = c.datatype && List.length args = c.parameters ->
                Some
                  (Quotation.construct kit.def
                     [ Term.Lit (Term.Name (Term.Defined_name d)); unavailable ])
            | _ -> None)
        | _ -> None
      in
      if
        c.parameters > 0 && c.parameters <= 16 && c.fields > 0 && c.fields <= 32
        && data.indices = 0 && data.defined
        && data.parameters = c.parameters
        && c.datatype < st.scope.completed_globals
        && (not
              ((Term.global st id).sealed || (Term.global st c.datatype).sealed))
        && Term.rewrite_rules_for st id = []
        && Term.rewrite_rules_for st c.datatype = []
        && limit = first + 1 + c.parameters
        && Term.meta_solved st first
      then
        match Hashtbl.find_opt r.stand_ins key with
        | Some (term, _, level, Tc_run.Original_context) when level = ctx.level
          ->
            Option.iter
              (fun view ->
                r.local_domains :=
                  Session.Generated.add first
                    (Tc_run.Telescope (result, view, limit, e.obligations))
                    !(r.local_domains))
              (shape c.fields term)
        | _ -> ())
  | _ -> ());
  result

let pending (r : Tc_run.t) =
  Session.unsupported r.e r.token "runSpeculative with pending obligations"

let local_meta (r : Tc_run.t) (o : Session.obligation) =
  match o.obligation_meta with
  | Term.VFlex (i, _)
    when o.obligation_token = r.token
         && (not o.obligation_binder)
         && (not o.obligation_irrelevant)
         && i >= 0
         && i < Term.meta_count r.e.core
         && not (Term.meta_solved r.e.core i) ->
      i
  | _ -> pending r

(* The fresh metas are the solved type and its consecutive, unused
   constructor parameters. The withheld answer must be returned unchanged. *)
let discard_parameters (r : Tc_run.t) first earlier limit obligations =
  let rec check i = function
    | tail when i = first && tail == earlier -> ()
    | o :: rest
      when i > first
           && local_meta r o = i
           && o.obligation_ctx.env == r.origin.env ->
        Term.tick r.e.core;
        check (i - 1) rest
    | _ -> pending r
  in
  check (limit - 1) obligations;
  r.e.obligations <- earlier;
  fun i -> i > first && i < limit

(* The caller may have inspected the first goal's type under its
   telescope. Only remove the two original, still open branch goals.
   All other work must settle before the trial can roll back. *)
let discard_branches (r : Tc_run.t) first earlier other split =
  let x = local_meta r other and y = local_meta r split in
  if y <= first || x <> y + 1 then pending r;
  let rec remove acc = function
    | tail when tail == earlier -> pending r
    | a :: b :: rest when a == other && b == split -> List.rev_append acc rest
    | head :: rest ->
        Term.tick r.e.core;
        remove (head :: acc) rest
    | [] -> pending r
  in
  r.e.obligations <- remove [] r.e.obligations;
  fun i -> i = x || i = y

(* Only a rollback can discard the exact obligations of a local inquiry. *)
let discarded_holes (r : Tc_run.t) first operation result earlier =
  let e = r.e in
  let query = fst !(r.queried) in
  let marker = Session.Generated.find_opt first !(r.local_domains) in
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
    | Term.VCon (pair, [ item; flag ])
      when pair = Declarations.sigma_pair r
           && not (Queries.boolean r (Eval.force_operand e.core flag)) -> (
        match marker with
        | Some (Tc_run.Pattern (other, split)) ->
            discard_branches r first earlier other split
        | Some (Tc_run.Telescope (original, _, limit, obligations)) ->
            if
              item.operand_raw != original
              || limit <> Term.meta_count e.core
              || e.obligations != obligations
              || e.core.postponed <> []
            then pending r;
            discard_parameters r first earlier limit obligations
        | _ ->
            let shared i =
              match Session.Generated.find_opt i !(r.local_domains) with
              | Some (Tc_run.Index (start, limit, _)) -> (
                  start = first
                  && Term.meta_count e.core = limit
                  &&
                  match item.Term.operand_raw with
                  | Term.VCon (yes, []) -> Session.builtin e "TRUE" = Some yes
                  | _ -> false)
              | _ -> false
            in
            let discard i =
              let id =
                if Session.Generated.mem i !(r.local_domains) then i else i + 1
              in
              shared i
              || fresh i
                 && (i = query
                    || (i = first + 1 && Option.is_some argument)
                    ||
                    match Session.Generated.find_opt id !(r.local_domains) with
                    | Some (Tc_run.Domain level) -> fresh id && fresh level
                    | Some
                        (Tc_run.Index _ | Tc_run.Telescope _ | Tc_run.Pattern _)
                    | None ->
                        false)
            in
            let rec remove acc = function
              | tail when tail == earlier -> List.rev_append acc tail
              | head :: rest -> (
                  Term.tick e.core;
                  match head.Session.obligation_meta with
                  | Term.VFlex (i, _)
                    when discard i && local i head
                         &&
                         match
                           Session.Generated.find_opt i !(r.local_domains)
                         with
                         | Some (Tc_run.Index (_, _, original)) ->
                             original == head
                         | _ -> true ->
                      remove acc rest
                  | _ -> remove (head :: acc) rest)
              | [] ->
                  Session.unsupported e r.token
                    "runSpeculative across a changed obligation queue"
            in
            e.obligations <- remove [] e.obligations;
            discard)
    | _ -> (
        match marker with
        | Some (Tc_run.Telescope _ | Tc_run.Pattern _) -> pending r
        | _ -> none)

(* A discarded action may return ordinary data, but no captured
   environment, new metavariable or private reflection key can escape.
   Inspect raw operands conservatively, without forcing a meta through a
   solution about to be rolled back. *)
let rec require_data (r : Tc_run.t) value =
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
let discarded_value (r : Tc_run.t) first (ctx : Session.ctx) item =
  let core = r.e.core in
  let data () =
    require_data r item;
    item
  in
  (match Session.Generated.find_opt first !(r.local_domains) with
  | Some (Tc_run.Telescope (original, term, limit, _))
    when item == original && limit = Term.meta_count core ->
      raise (Telescope term)
  | _ -> ());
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
