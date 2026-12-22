(* A constructor can carry a parameter inferred later by the body. A hole
   applied only to variables preceding the pair cannot later capture its
   first projection. Check the whole constructor tree, without descending
   into binders or attempting to solve the holes here. *)
let independent (e : Session.state) level slot term =
  let earlier = function
    | Term.Var i -> i >= level - slot && i < level
    | _ -> false
  in
  let rec check depth root prefix term =
    if depth = 0 then false
    else (
      Term.tick e.core;
      match term with
      | Term.Con _ -> true
      | Term.Meta _ -> (not root) && prefix
      | Term.Var _ -> (not root) && prefix
      | Term.App (fn, x) ->
          check (depth - 1) false true x
          && check (depth - 1) root (prefix && earlier x) fn
      | _ -> false)
  in
  check 128 true true term

let blocked e level slot field term =
  Session.term_has_meta e term
  && (field <> 0 || not (independent e level slot term))

(* The older slot supplies the same head of a nested pair. Reject
   different paths even when both endpoints have the same type. *)
let paired_tails e ~flexible x left y right =
  let rec same xs ys =
    match (xs, ys) with
    | [], [] -> true
    | Term.EProj (1, p) :: xs, Term.EProj (1, q) :: ys when p = q ->
        Term.tick e.Session.core;
        same xs ys
    | _ -> false
  in
  x <> y
  && min x y >= 0
  && max x y >= flexible
  &&
  match (left, right) with
  | Term.EProj (0, p) :: (_ :: _ :: _ as xs), Term.EProj (0, q) :: ys ->
      p = q && same xs ys
  | _ -> false

let relevant_field (e : Session.state) p =
  not
    (Session.Ids.mem e.session.erased p
    || Session.Ids.mem e.session.irrelevant p)

let live_pair e ctx slot first second =
  let b = Context.slot_binder ctx slot in
  (not (b.Term.erased || b.irrelevant))
  && relevant_field e first && relevant_field e second

(* If a constructor equality relates two parameterised records,
   ordinary equality splitting has not exposed either pair. Only
   replace the flexible first projection with an earlier second one.
   The caller still checks both field types and the dependency order. *)
let earlier_second e ctx slot first other second =
  let core = e.Session.core in
  let ordinary (b : Term.binder) =
    b.visibility = Term.Explicit && not (b.irrelevant || b.erased)
  in
  let rec visible skip ty =
    Term.tick core;
    match ty with
    | Term.Pi (_, _, body) when skip > 0 -> visible (skip - 1) body
    | Term.Pi (a, _, Term.Pi (b, _, _)) -> ordinary a && ordinary b
    | _ -> false
  in
  let pair x index p =
    match Eval.force core (Context.slot_type ctx x) with
    | Term.VDef (id, _ :: _) when id >= 0 && Term.eta_record core id -> (
        match Session.datatype_of e id with
        | Some
            {
              Term.defined = true;
              record = true;
              eta = true;
              indices = 0;
              projections = [| a; b |] as fields;
              constructors = [| ctor |];
              _;
            }
          when fields.(index) = p
               && live_pair e ctx x a b
               && not
                    ((Term.global core id).sealed
                   || (Term.global core ctor).sealed) ->
            let c = Session.constructor_of e ctor in
            if
              c.parameters <= 64 && c.fields = 2
              && visible c.parameters (Term.global core ctor).type_
            then Some id
            else None
        | _ -> None)
    | _ -> None
  in
  other >= 0 && other < slot && core.faces.path < 0
  && core.operand_capture = None
  && (not (Eval.rewriting_active core))
  &&
  match (pair slot 0 first, pair other 1 second) with
  | Some a, Some b -> a <> b
  | _ -> false

let tail_shape spine value =
  (* Two-step constructor matches use solve_nested below. *)
  match (value, spine) with
  | Term.VRigid _, [ Term.EProj (0, _); Term.EProj (1, _) ]
  | _, Term.EProj (0, _) :: Term.EProj (1, _) :: Term.EProj (1, _) :: _ ->
      true
  | _ -> false

(* Accept a neutral call only under exactly the same projection path.
   Strip no application and do not look through a blocked metavariable. *)
let projected_call e target = function
  | Term.VBlocked (id, spine, blocker)
    when id >= 0 && relevant_field e id
         && (blocker = Term.rigid
            || blocker = Term.undefined id
               && (Term.global e.core id).Term.sealed) ->
      let rec path suffix steps rest =
        Term.tick e.Session.core;
        match (steps, rest) with
        | Term.EProj (i, p) :: steps, (Term.EProj (j, q) as step) :: rest
          when i = j && p = q ->
            path (step :: suffix) steps rest
        | [], (Term.EApp _ :: _ as args)
          when List.for_all
                 (fun arg ->
                   Term.tick e.core;
                   match arg with Term.EApp _ -> true | _ -> false)
                 args ->
            Some (Term.VBlocked (id, args, blocker), suffix)
        | _ -> None
      in
      path [] target spine
  | _ -> None

let projected_type e ctx field target replacement =
  let rec follow t head = function
    | [] -> Some t
    | (Term.EProj (i, p) as step) :: rest -> (
        Term.tick e.Session.core;
        if
          (not (relevant_field e p))
          || Option.is_none (field (Eval.force e.core t) i p)
        then None
        else
          match Session.spine_type e t head [ step ] with
          | None -> None
          | Some t -> follow t (Eval.project e.core head i p) rest)
    | _ -> None
  in
  match replacement with
  | Term.VRigid (slot, spine) ->
      let b = Context.slot_binder ctx slot in
      if b.erased || b.irrelevant then None
      else
        follow
          (Context.slot_type ctx slot)
          (Context.slot_value e.core ctx slot)
          (List.rev spine)
  | _ ->
      Option.bind (projected_call e target replacement) (fun (head, suffix) ->
          Option.bind (Session.type_of e ctx head) (fun t ->
              follow t head suffix))

let retain (e : Session.state) id =
  let core = e.core in
  core.call_inference = Term.Lossy
  && core.faces.path < 0 && core.retain_calls
  && core.operand_capture = None
  && (not (core.scope.reading_line || core.scope.reading_endpoint))
  && (not (Options.erasure e.options || Eval.rewriting_active core))
  && id >= 0
  && id < core.scope.completed_globals
  && not (Term.global core id).sealed

(* A family parameter can be applied to a large derived structure.
   A checked alias applied only to variables gives an upper bound on
   its dependencies. Retain every argument, including unused ones. *)
let rigid_alias (e : Session.state) limit = function
  | Term.VCall (id, (_ :: _ as args), Term.VRigid (_, _ :: _)) ->
      let core = e.core in
      core.call_inference = Term.Lossy
      && core.retain_calls && core.faces.path < 0
      && core.operand_capture = None
      && id >= 0
      && id < Term.global_count core
      && (not
            ((Term.global core id).sealed || core.scope.reading_line
           || core.scope.reading_endpoint
            || Options.sized_types e.options
            || Options.erasure e.options || Eval.rewriting_active core))
      && List.compare_length_with args 32 <= 0
      && List.for_all
           (function
             | Term.EApp { operand_raw = Term.VRigid (i, []) } ->
                 Term.tick core;
                 i >= 0 && i < limit
             | _ -> false)
           args
  | _ -> false

let dependency_type e level slot value =
  if rigid_alias e slot value then Eval.quote_signature e.core level value
  else Eval.quote e.core level value

let refresh_domain (e : Session.state) (ctx : Session.ctx) value =
  if rigid_alias e ctx.level value then
    Eval.eval e.core ctx.env (Eval.quote_signature e.core ctx.level value)
  else Session.refresh e ctx value

(* When a map exposes a constructor, its first field can still name
   the bundle that supplied the operation. Refresh the checked arguments
   of the call before decomposing the constructor into field equations. *)
let refresh (e : Session.state) (ctx : Session.ctx) value =
  let core = e.core in
  match value with
  | Term.VCall
      ( id,
        Term.EApp
          { operand_raw = Term.VCon (_, [ _; _ ]) | Term.VRigid (_, []) }
        :: Term.EApp { operand_raw = Term.VCall _ | Term.VCon (_, [ _; _ ]) }
        :: _,
        Term.VCon (_, [ _; _ ]) )
    when retain e id ->
      Eval.eval core ctx.env (Eval.quote_signature core ctx.level value)
  | _ -> Session.refresh e ctx value

(* Ordinary index checks use the reduct. A call can mention additional
   variables. Require the whole application to be independent of the slot. *)
let solution (e : Session.state) (ctx : Session.ctx) slot value call depends =
  match (call, value) with
  | ( Term.VCall
        ( id,
          Term.EApp { operand_raw = Term.VRigid (_, []) }
          :: Term.EApp
               {
                 operand_raw =
                   ( Term.VCall (_, _, Term.VCon (_, [ _; _ ]))
                   | Term.VCon (_, [ _; _ ]) );
               }
          :: _,
          Term.VCon _ ),
      Term.VCon (_, [ _; _ ]) )
    when retain e id ->
      let term = Eval.quote_signature e.core ctx.level call in
      let earlier = ref true in
      Context.iter_free_levels ctx.level
        (fun level ->
          Term.tick e.core;
          if level < 0 || level >= slot then earlier := false
          else
            let b = Context.slot_binder ctx level in
            if b.Term.erased || b.irrelevant then earlier := false)
        term;
      if
        !earlier && not (Session.term_has_meta e term || depends e ctx slot term)
      then call
      else value
  | _ -> value

let fits (e : Session.state) ctx domain slot =
  match domain with
  | Some expected when Options.sized_types e.options ->
      Unify.convertible e.core ctx.Context.level
        (Context.slot_type ctx slot)
        expected
  | _ -> true

(* A local definition can transport a large proof behind a tiny
   application. Keep the written call when its captured variables are
   still unchanged and its last argument is a closed injection. *)
let local_injection (e : Session.state) (ctx : Session.ctx) limit = function
  | Term.VCall
      ( id,
        Term.EApp
          {
            operand_raw = Term.VCon (_, [ { operand_raw = Term.VCon (_, []) } ]);
          }
        :: prefix,
        Term.VBlocked _ ) ->
      let core = e.core in
      core.call_inference = Term.Lossy
      && core.retain_calls && core.faces.path < 0
      && core.operand_capture = None
      && (not
            (core.scope.reading_endpoint || core.scope.reading_line
           || Eval.rewriting_active core))
      && (not (Options.erasure e.options || Options.sized_types e.options))
      && id >= core.scope.completed_globals
      && id < Term.global_count core
      && (not (Term.global core id).sealed)
      && ctx.level <= 64
      && List.compare_length_with prefix limit <= 0
      && List.for_all
           (function
             | Term.EApp { operand_raw = Term.VRigid (i, []) }
               when i >= 0 && i < limit -> (
                 Term.tick core;
                 let binder = Context.slot_binder ctx i in
                 (not (binder.irrelevant || binder.erased))
                 &&
                 match Context.slot_value core ctx i with
                 | Term.VRigid (j, []) -> i = j
                 | _ -> false)
             | _ -> false)
           prefix
  | _ -> false

let show e (ctx : Session.ctx) call value =
  if local_injection e ctx ctx.level call then
    Session.show_term e ctx (Eval.quote_signature e.core ctx.level call)
  else Session.show e ctx value

let stuck e ctx l left r right =
  Session.Stuck
    (Printf.sprintf "%s ≟ %s" (show e ctx l left) (show e ctx r right))

(* The first equation may determine the only freshly introduced
   constructor field. No older slot can refer to that field. Check
   the arguments and their types before retaining the application. *)
let initial_field e (ctx : Session.ctx) fresh flexible slot call depends =
  fresh = Some slot
  && slot = ctx.level - 1
  && slot >= flexible
  && ctx.first_partial = max_int
  && Context.slot_bound ctx slot
  && local_injection e ctx slot call
  && not (depends e ctx slot (Eval.quote_signature e.core ctx.level call))
