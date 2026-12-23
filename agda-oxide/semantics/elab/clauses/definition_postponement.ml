let signature_open_count, mutual_block_open =
  Definition_ranges.(signature_open_count, mutual_block_open)

let pending_path_domain e ctx domain body =
  Options.cubical e.Session.options = `Full
  && Option.is_some
       (Session.path_type e
          (Eval.instantiate e.core body (Term.VRigid (ctx.Context.level, []))))
  && Session.term_has_meta e (Eval.quote_signature e.core ctx.level domain)

(* A local [(x , (y , z))] can expose the outer record before its
   field family is known. As for a pattern lambda, let the enclosing
   use determine that family before attempting the nested split. *)
let pending_record_split e ctx domain (nodes : Session.node list) =
  match nodes with
  | {
      Session.patterns =
        {
          Session.visibility = Term.Explicit;
          Session.pattern = Session.P_con (_, fields, _);
          _;
        }
        :: _;
      _;
    }
    :: _
    when List.exists
           (fun (field : Session.arg_pattern) ->
             Term.tick e.Session.core;
             match field.Session.pattern with
             | Session.P_con _ -> true
             | _ -> false)
           fields -> (
      match Eval.force e.core domain with
      | Term.VDef (data, _ :: _) as record -> (
          match Session.datatype_of e data with
          | Some { Term.record = true; Term.defined = true; _ } ->
              let pending id = not (Session.Ids.mem e.session.kept_types id) in
              Metas.Dependencies.open_record_level e.core ctx.Context.level
                pending record
              || (not
                    (Metas.Dependencies.closed_record_domain e.core
                       ~block:e.unfolding.block pending record))
                 && Metas.solution_has_meta e ctx.level record
          | _ -> false)
      | _ -> false)
  | _ -> false

(* Whether a later signature or use can still settle the type of [id], so its
   clauses may wait. [is_retry] tells whether they already did. *)
let may_postpone (e : Session.state) id ~is_retry ~publishes_module =
  match e.postponed_definitions with
  | None -> false
  | Some waiting ->
      e.nesting = 0
      && signature_open_count e id > 0
      && mutual_block_open e
           (id :: List.map (fun waiting -> waiting.Session.definition) waiting)
      (* As upstream's [CheckFunDef] constraint, a where helper whose
         split is stuck on a metavariable of its signature waits for
         the enclosing clause's use, as [go m] fixes [_ ∈ y ∷ []]. *)
      || e.defer_local_types && (not e.shadowing) && e.compile_time = 0
         && (not publishes_module)
         (* An earlier helper can still be pending. On a nonfinal
            retry an index may also have moved to a later helper's
            meta even though this signature's range has closed. *)
         && (waiting <> [] || is_retry || signature_open_count e id > 0)

let is_unknown (e : Session.state) type_ =
  match Eval.force e.core type_ with Term.VFlex _ -> true | _ -> false

(* Whether the type is unknown after all its known arguments. *)
let rec has_unknown_result (e : Session.state) level type_ =
  match Eval.force e.core type_ with
  | Term.VFlex _ -> true
  | Term.VPi (_, _, body) ->
      Term.tick e.core;
      has_unknown_result e (level + 1)
        (Eval.instantiate e.core body (Term.VRigid (level, [])))
  | _ -> false

(* Untyped lambda endpoints leave the carrier open. A later use can decide
   whether the pattern after an interval binds an ordinary argument or another
   interval. *)
let has_unknown_carrier (e : Session.state) ctx path = function
  | {
      Session.patterns =
        { Session.visibility = Term.Explicit; _ }
        :: { Session.visibility = Term.Explicit; _ }
        :: _;
      _;
    }
    :: _ -> (
      match Session.path_type e path with
      | Some (_, family, _, _) ->
          Term.tick e.core;
          is_unknown e
            (Eval.apply e.core family (Term.VRigid (ctx.Context.level, [])))
      | None -> false)
  | _ -> false

(* Whether a clause can eliminate a path projected from its first argument:
   with a further pattern, or in a local helper even if no interval was bound
   on this left-hand side. *)
let may_eliminate_path (nodes : Session.node list) =
  match nodes with
  | { patterns = _ :: _ :: _; _ } :: _ -> true
  | {
      patterns =
        [ { visibility = Term.Explicit; pattern = Session.P_con _; _ } ];
      where_ = Some (Parse.Local_where _);
      _;
    }
    :: _ ->
      true
  | _ -> false

let splits_first_argument (nodes : Session.node list) =
  match nodes with
  | { patterns = { pattern = Session.P_con _; _ } :: _; _ } :: _ -> true
  | _ -> false

(* Whether the type [target] leaves open what the first clause binds or
   splits. *)
let has_pending_telescope (e : Session.state) ctx target nodes =
  let is_cubical = Options.cubical e.options = `Full in
  match Eval.force e.core target with
  | Term.VPi ({ Term.visibility = Term.Explicit; _ }, domain, _)
    when pending_record_split e ctx domain nodes ->
      true
  (* An erased helper with signature [_] also learns its arity from
     the enclosing use. Retry restores the owner's erased position. *)
  | Term.VFlex _ -> e.compile_time = 0 || Options.cubical e.options <> `None
  | _ when e.compile_time > 0 -> false
  | Term.VDef _ as path when is_cubical -> has_unknown_carrier e ctx path nodes
  | Term.VPi ({ Term.visibility = Term.Explicit; _ }, domain, body)
    when may_eliminate_path nodes && pending_path_domain e ctx domain body ->
      (* A path clause may use a field of this argument to determine
         whether an application in its body eliminates a path or a Pi.
         Let the enclosing use constrain the domain before splitting. *)
      true
  | Term.VPi ({ Term.visibility = Term.Explicit; _ }, domain, _)
    when is_cubical && splits_first_argument nodes ->
      (* A fibrant split also needs the sort of its motive.
         The enclosing expression can supply the missing result
         before the ordinary split and coverage checks run. *)
      is_unknown e domain
      || Options.two_level e.options
         && has_unknown_result e ctx.Context.level target
  | _ -> false

(* Whether a local function waits for a use to supply its telescope, as with
   the signature [_]. A constructor split on the unknown domain of [_ → _]
   likewise needs that use before trying the first clause. With no leading
   arguments a local with-clause still splits a scrutinee and needs the sort
   of the inferred motive. *)
let waits_for_telescope (e : Session.state) ctx id target nodes
    ~publishes_module =
  (not publishes_module) && e.defer_local_types && (not e.shadowing)
  && (not e.irrelevant_body)
  && (e.compile_time = 0 || Session.Ids.mem e.session.erased id)
  && Option.is_some e.postponed_definitions
  && (match nodes with
     | node :: _ ->
         node.Session.patterns <> []
         || node.withs <> []
            && Options.cubical e.options = `Full
            && Options.two_level e.options
     | [] -> false)
  && has_pending_telescope e ctx target nodes

(* What checking clauses adds to the state beside metavariables. The result
   puts it back when the clauses have to wait after all. *)
let save_obligations (e : Session.state) =
  let obligations = e.obligations
  and instances = e.instance_obligations
  and constructors = e.constructor_obligations
  and captures = e.termination_captures
  and where_prefix = e.where_prefix
  and sizes = !(e.size_constraints) in
  fun () ->
    e.obligations <- obligations;
    e.instance_obligations <- instances;
    e.constructor_obligations <- constructors;
    e.termination_captures <- captures;
    e.where_prefix <- where_prefix;
    e.size_constraints := sizes
