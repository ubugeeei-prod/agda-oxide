module Values = Reflection_values
module Terms = Reflected_terms

let new_generation ~tactic : Values.generation =
  {
    reserved = Hashtbl.create 4;
    definable = Hashtbl.create 4;
    told = [];
    dirty = false;
    scoped = [];
    next_key = 0;
    tactic;
    data = None;
  }

(* A reversible TC action cannot undo a new global. *)
let generating (r : Values.run) what =
  if !(r.catching) > 0 then
    Session.unsupported r.e r.token (what ^ " inside catchTC or runSpeculative");
  Lazy.force r.generation

(* A name for a definition that is not declared yet. Agda's [freshName] and
   the names of [unquoteDecl] are names without a definition; agx reserves
   a global for each, which only a declaration of the metaprogram gives a
   type, and [name] refuses until then. *)
let reserve e spelling =
  Term.add_global e.Session.core
    ~name:(Session.qualified e spelling)
    ~type_:(Term.Def Term.erased)
    ~type_value:(Term.VDef (Term.erased, []))
    Term.Axiom

let spelling_of (r : Values.run) id =
  Values.short_name (Term.global r.e.core id).Term.name

(* Agda's tcGetType looks up the name in the signature. A name
   reserved for an unquoteDecl or by freshName is absent until the
   declaration runs. The missing lookup is recoverable by catchTC. *)
let type_query_name (r : Values.run) value =
  let id = Values.declared_or_reserved r value in
  if
    Lazy.is_val r.generation
    && Hashtbl.mem (Lazy.force r.generation).reserved id
  then raise (Values.Failed ("Unbound name: " ^ spelling_of r id));
  Values.name r value

(* Instance search in a generated clause must see the other signatures
   of the same unquoteDecl, even before their clauses have been checked.
   Publish registered candidates at declaration and the rest at completion.
   A freshName has no source token and never enters the lexical scope. *)
let bind_name ~at_signature e ctx id token =
  if Session.Ids.mem e.Session.session.instance_registrations id = at_signature
  then
    Session.declare e (Session.text e token)
      (match (Term.global e.core id).Term.definition with
      | Term.Constructor _ -> Session.plain_constructors [ id ]
      | _ -> Session.global_entity id ctx.Context.level 0)

(* Agda's [declareDef] and [declarePostulate]: the reflected type is checked
   in the context the declaration runs in, as a written signature is. A
   declared function must then be defined by [defineFun]. *)
let declare_definition (r : Values.run) ~postulate argument type_ =
  let e = r.e in
  let generation =
    generating r (if postulate then "declarePostulate" else "declareDef")
  in
  match Values.view r argument with
  | Term.VCon (arg, [ info; name_value ]) when arg = r.kit.arg ->
      let info = Eval.force_operand r.e.Session.core info in
      let name_value = Eval.force_operand r.e.Session.core name_value in
      let visibility = Values.argument_info r info in
      let id = Values.declared_or_reserved r name_value in
      let spelling = spelling_of r id in
      let name_token =
        match Hashtbl.find_opt generation.reserved id with
        | Some token -> token
        | None ->
            raise (Values.Failed ("Multiple definitions of " ^ spelling ^ "."))
      in
      let token = Option.value name_token ~default:r.token in
      if visibility = Term.Implicit then
        raise (Values.Failed ("Cannot declare hidden function " ^ spelling));
      if postulate && Options.safe e.Session.options then
        Session.fail e r.token
          ("Cannot postulate " ^ spelling ^ " with safe flag");
      let ctx = r.origin in
      let mark = Term.meta_count e.core in
      let term, _ = Terms.type_of r ctx type_ in
      Metas.finish_declaration ~defer:(not postulate) e mark;
      let limit = Term.meta_count e.core in
      let global = Term.global e.core id in
      let closed = Context.close ctx term in
      global.Term.type_ <- closed;
      global.type_value <- Eval.eval e.core [] closed;
      if ctx.Context.level > 0 then
        Session.Ids.replace e.session.module_parameters id ctx.level;
      if visibility = Term.Instance then (
        Instances.register ~prefix:ctx.level e token id;
        Option.iter (bind_name ~at_signature:true e ctx id) name_token);
      if e.root then e.session.definitions <- e.session.definitions + 1;
      generation.dirty <- true;
      Hashtbl.remove generation.reserved id;
      generation.told <- id :: generation.told;
      if not postulate then (
        global.definition <-
          Term.Function
            { Term.tree = None; Term.constant = None; Term.builtin = None };
        Session.seal e id;
        Hashtbl.replace generation.definable id ();
        e.pending <- (id, token) :: e.pending;
        if limit > mark then e.deferred <- (id, mark, limit) :: e.deferred)
  | value -> Values.non_canonical r ~value "argument"

type continuation =
  | Done
  | Then of Term.value * continuation
  | Final_local of (Session.ctx -> unit)

(* Agda's [defineFun]: the clauses are checked as the written clauses of
   the function are, coverage and termination included. Only a function
   that the declaration may define, and that has no clauses yet, can be. *)
let define_function (r : Values.run) name_value clauses continuation =
  let e = r.e in
  let generation = generating r "defineFun" in
  generation.dirty <- true;
  let id = Values.declared_or_reserved r name_value in
  let spelling = spelling_of r id in
  if Hashtbl.mem generation.reserved id then
    raise (Values.Failed ("Missing declaration for " ^ spelling));
  if not (Hashtbl.mem generation.definable id && Session.is_pending e id) then
    Session.unsupported e r.token
      "defining a function that the declaration does not";
  if clauses = [] then
    Session.fail e r.token ("Missing definition for " ^ spelling);
  (* Reflected constructors have no record literal syntax. Termination
     needs this distinction after both elaborate to the same core term. *)
  let registrations = e.session.instance_registrations in
  if Session.Ids.find_opt registrations id = Some Session.Named_instance then
    Session.Ids.replace registrations id Session.Reflected_instance;
  let nodes =
    List.map (fun clause -> Terms.clause_node r generation clause) clauses
  in
  let projected ((_, fields), _) = fields <> [] in
  (* Just as for written copatterns, the enclosing expression may fix
     implicit arguments in the signature. Only the last operation of
     the last declaration may do this. A nested computation has its
     own continuation and never sees the enclosing expression. *)
  (match (continuation, generation.scoped, e.Session.pending) with
  | Final_local use, [ (local_id, token) ], [ (pending, _) ]
    when local_id = id && pending = id && !(r.withheld)
         && List.for_all projected nodes ->
      bind_name ~at_signature:false e r.origin id token;
      generation.scoped <- [];
      let generated = e.generated in
      e.generated <- Session.Generated.of_list [];
      Fun.protect
        ~finally:(fun () -> e.generated <- generated)
        (fun () ->
          use (Context.hide e.defined r.origin);
          (* The use can fix both ends of a quoted function. Check the
             patterns that are ready before replaying the field bodies. *)
          ignore (Metas.settle_constructors e))
  | _ -> ());
  let outer = e.irrelevant_body in
  if Session.Ids.mem e.session.irrelevant id then e.irrelevant_body <- true;
  Fun.protect
    ~finally:(fun () -> e.irrelevant_body <- outer)
    (fun () ->
      Session.erased_position e (Session.Ids.mem e.session.erased id) (fun () ->
          Definitions.checking_body e id (fun () ->
              if List.exists projected nodes then
                Values.define_projected r r.origin id spelling
                  (List.map
                     (fun (path, (node : Session.node)) ->
                       (path, node.Session.body))
                     nodes)
              else
                (* A later bind in the tactic can still constrain the
                   signature. The enclosing declaration owns these metas. *)
                Definitions.define_function ~defer_metas:generation.tactic e
                  r.origin id r.token (List.map snd nodes))));
  (* A tactic can immediately use the function in [unify], before its
     enclosing group is complete. Reject direct loops before evaluation.
     The ordinary group check still covers mutual calls. *)
  if generation.tactic && Options.termination_check e.options then
    Termination.check e [ (id, r.token) ]

let message_part (r : Values.run) ctx part =
  match Values.view r part with
  | Term.VCon (_, [ value ]) -> (
      let value = Eval.force_operand r.e.Session.core value in
      match Values.view r value with
      | Term.VLit (Term.Text (bytes, start)) -> Term.text_contents bytes start
      | Term.VLit (Term.Name (Term.Defined_name id | Term.Refixed_name (id, _)))
        ->
          Values.short_name (Term.global r.e.core id).Term.name
      | Term.VLit (Term.Name (Term.Copied_name { spelling; _ })) ->
          Values.short_name spelling
      | _ when !(r.withheld) ->
          Session.unsupported r.e r.token
            "an error that shows a term once a reflection is withheld"
      | value -> Session.show r.e ctx value)
  | _ -> Values.non_canonical r "error part"

(* Agda's error message for [typeError]: the parts side by side. *)
let message (r : Values.run) ctx parts =
  String.concat "" (List.map (message_part r ctx) (Values.items r parts))

(* The result of formatErrorParts is program input. For an unapplied
   head, return its short spelling only if it resolves to the same name. *)
let format_parts (r : Values.run) ctx parts =
  let e = r.e in
  let refuse () =
    Session.unsupported e r.token "formatErrorParts outside a visible head"
  in
  let view op = Values.view r (Eval.force_operand e.core op) in
  let empty op =
    match view op with Term.VCon (id, []) -> id = r.kit.nil | _ -> false
  in
  let part =
    match Values.view r parts with
    | Term.VCon (id, [ part; rest ]) when id = r.kit.cons && empty rest ->
        view part
    | _ -> refuse ()
  in
  let head =
    match part with
    | Term.VCon (id, [ term ])
      when Some id = Session.builtin e "AGDAERRORPARTTERM" ->
        view term
    | _ -> refuse ()
  in
  match head with
  | Term.VCon (tag, [ name; args ])
    when (tag = r.kit.con || tag = r.kit.def) && empty args ->
      let id = Values.name r (Eval.force_operand e.core name) in
      let spelling = spelling_of r id in
      let visible =
        match Scope.find e.scope spelling with
        | Some { entity = Session.Global g; _ } -> tag = r.kit.def && g.id = id
        | Some { entity = Session.Constructors [ c ]; _ } ->
            tag = r.kit.con && c.constructor = id
        | _ -> false
      in
      if (not visible) || Context.lookup ctx spelling >= 0 then
        Session.unsupported e r.token ("formatErrorParts name " ^ spelling);
      Term.VLit (Term.text spelling)
  | _ -> refuse ()

(* Debug output is observational. Keep it separate from warnings and
   retain only the root's messages, so imported cache hits and misses
   behave alike. Disabled traces need not evaluate any message parts. *)
let debug_print (r : Values.run) ctx key level parts =
  let e = r.e in
  let log, used = e.session.debug_trace in
  let budget = 65536 in
  if e.root && used < budget then
    let level = Values.natural r level in
    let enabled =
      if Options.has_verbosity e.options then
        Options.verbose e.options (Values.text_of r key) level
      else Options.verbose e.options "" level
    in
    if enabled then
      let buffer = Buffer.create 80 in
      let rec append remaining parts =
        Term.tick e.core;
        match Values.view r parts with
        | Term.VCon (nil, []) when nil = r.kit.nil -> Buffer.contents buffer
        | Term.VCon (cons, [ part; rest ]) when cons = r.kit.cons ->
            let part = Eval.force_operand r.e.Session.core part in
            let rest = Eval.force_operand r.e.Session.core rest in
            let text = message_part r ctx part in
            let n = String.length text in
            if remaining = 0 || n > 4096 - Buffer.length buffer then
              "[debug message truncated]"
            else (
              Buffer.add_string buffer text;
              append (remaining - 1) rest)
        | value -> Values.non_canonical r ~value "list"
      in
      let text = append 1024 parts in
      let cost = String.length text + 256 in
      e.session.debug_trace <-
        (if cost > budget - used then ("[debug output truncated]" :: log, budget)
         else (text :: log, used + cost))

(* A type error of the elaborator, which [catchTC] recovers from, and not a
   refusal of something agx does not support. *)
let recoverable (diagnostic : Session.diagnostic) =
  not (String.starts_with ~prefix:"unsupported:" diagnostic.Session.message)

type returned =
  | Evaluated of Term.value
  | With_operand of Term.value * Term.closure

let returned_value = function
  | Evaluated value | With_operand (value, _) -> value

let reflect_hole (r : Values.run) ctx hole type_ =
  let meta =
    match Term.spine_view [] hole with
    | Term.Meta meta, _ -> meta
    | _ -> raise (Term.Internal "a tactic's hole is a metavariable")
  in
  r.holes :=
    Session.Generated.add meta (hole, type_, ctx.Context.env) !(r.holes);
  let reflected =
    Term.App
      ( Term.App (Term.Con r.kit.meta, Term.Lit (Term.Metavariable meta)),
        Term.Con r.kit.nil )
  in
  Session.eval r.e ctx reflected

let checked_hole (r : Values.run) ctx type_ =
  let e = r.e in
  let domain =
    match Values.view r type_ with
    | Term.VCon (ty, []) when ty = r.kit.unknown ->
        (* The descriptor can live in Setω. Infer it from use. *)
        Session.eval e ctx (Session.fresh_meta e ctx)
    | _ -> Session.eval e ctx (fst (Terms.type_of r ctx type_))
  in
  reflect_hole r ctx (Metas.typed_meta e ctx r.token domain) domain

(* Inspect closed class goals with at most one matching global. More
   general sets need Agda's specialization order and overlap rules. *)
let get_instances (r : Values.run) (ctx : Session.ctx) meta =
  let e = r.e in
  let refuse () =
    Session.unsupported e r.token "getInstances outside a closed global search"
  in
  let goal =
    match Values.view r meta with
    | Term.VLit (Term.Metavariable id) -> (
        match Session.Generated.find_opt id !(r.holes) with
        | Some (_, goal, env)
          when env == ctx.env && not (Term.meta_solved e.core id) ->
            r.queried := (id, None);
            goal
        | _ -> refuse ())
    | _ -> refuse ()
  in
  let quoted = Eval.quote e.core ctx.level goal in
  if
    Term.free_in_prefix ctx.level quoted
    || Instances.exists_meta (fun _ -> true) quoted
  then refuse ();
  let head =
    match Eval.force e.core goal with
    | Term.VDef (id, _) when Option.is_some (Session.datatype_of e id) ->
        Instances.Head_def id
    | _ -> refuse ()
  in
  let candidates =
    match Instances.collect e ctx ~relevant:true head with
    | Some candidates -> candidates
    | None -> refuse ()
  in
  let matches =
    List.filter_map
      (fun (c : Instances.instance_candidate) ->
        Term.tick e.core;
        match
          ( c.candidate_term,
            c.candidate_global,
            Eval.force e.core c.candidate_type )
        with
        | Term.Def id, Some global, Term.VDef _
          when id = global && not (Session.erased_reference e c.candidate_term)
          -> (
            match Unify.probe_equate e.core ctx.level c.candidate_type goal with
            | Unify.Fits -> Some id
            | Unify.Different -> None
            | Unify.Waits -> refuse ())
        | _ -> refuse ())
      candidates
  in
  let terms =
    match matches with
    | [] -> []
    | [ id ] ->
        r.queried := (fst !(r.queried), Some id);
        [
          Quotation.construct r.kit.def
            [ Term.Lit (Term.Name (Term.Defined_name id)); Term.Con r.kit.nil ];
        ]
    | _ -> refuse ()
  in
  Session.eval e ctx (Quotation.list r.kit terms)

(* A constructor candidate can require a constant family to depend on a
   fresh binder. Fail that candidate before recursing on its arguments.
   Only a spine of bare variables gives an exact scope. *)
let wake_branch e =
  Unify.wake e.Session.core;
  let escapes level flex value =
    match Eval.force e.core flex with
    | Term.VFlex (_, spine) ->
        let rec collect slots = function
          | [] ->
              (* A sealed function is a neutral head here. Its own
                 clauses cannot become available to this trial. Preserve
                 genuine missing clauses and indirect blockers. *)
              let head =
                match Eval.force e.core value with
                | Term.VBlocked (id, spine, blocker)
                  when blocker = Term.undefined id
                       && (Term.global e.core id).Term.sealed ->
                    Term.VDef (id, spine)
                | value -> value
              in
              Unify.rigid_outside e.core level slots head
          | Term.EApp { Term.operand_raw = Term.VRigid (slot, []) } :: rest ->
              Term.tick e.core;
              collect (slot :: slots) rest
          | _ -> false
        in
        collect [] (Eval.observed_spine e.core spine)
    | _ -> false
  in
  List.iter
    (fun (eq : Term.postponed) ->
      if
        (not (Unify.waits_on_guard e.core eq))
        && (escapes eq.Term.level eq.left eq.right
           || escapes eq.level eq.right eq.left)
      then raise Term.Mismatch)
    e.core.postponed

(* Weak head reduction reveals a rigid type head. Its arguments have
   no preserved syntax, so keep them opaque until normalisation. *)
let reduced_type (r : Values.run) ctx id values =
  let e = r.e in
  let rec arguments acc type_ = function
    | [] -> List.rev acc
    | argument :: rest -> (
        Term.tick e.core;
        match Eval.force e.core type_ with
        | Term.VPi (binder, domain, closure) when not binder.Term.irrelevant ->
            let stand = Values.withhold r ctx argument (lazy domain) in
            let reflected =
              Quotation.arg r.kit binder
                (Eval.quote e.core ctx.Context.level stand)
            in
            arguments (reflected :: acc)
              (Eval.instantiate e.core closure argument)
              rest
        | _ -> Session.unsupported e r.token "the telescope of a reduced type")
  in
  let args = arguments [] (Term.global e.core id).Term.type_value values in
  let term =
    Quotation.construct r.kit.def
      [ Term.Lit (Term.Name (Term.Defined_name id)); Quotation.list r.kit args ]
  in
  Some (Session.eval e ctx term)

let reduced_path (r : Values.run) ctx value =
  match Session.path_type r.e value with
  | None -> None
  | Some (level, family, left, right) ->
      reduced_type r ctx
        (Values.need r.e r.token "PATHP")
        [ level; family; left; right ]

let reduced_head (r : Values.run) ctx checked value type_ =
  let e = r.e in
  match reduced_path r ctx value with
  | Some _ as result -> result
  | None when r.excluded <> Values.No_exclusions -> None
  | None -> (
      match Eval.force e.core value with
      | Term.VRigid (slot, [ Term.EProj (_, field) ])
        when slot >= 0 && slot < ctx.Context.level
             && Quotation.variable_slot e.core ctx.level ctx.env
                  (ctx.level - 1 - slot)
             && Session.Ids.mem e.session.fields field
             && Term.rewrite_rules_for e.core field = [] ->
          (* The receiver is a variable. There are no redexes under the
             projection whose reduction could change the reflected term. *)
          Option.map (Session.eval e ctx)
            (Quotation.reflect_tc_term ~operand:true e ctx r.kit
               (Eval.quote e.core ctx.level value)
               type_)
      | Term.VDef (id, spine) -> (
          match Session.datatype_of e id with
          | Some { Term.defined = true; parameters; indices; _ }
            when Quotation.free_parameters e r.kit id = 0
                 && List.compare_length_with spine (parameters + indices) = 0
                 && List.for_all
                      (function Term.EApp _ -> true | _ -> false)
                      spine
                 && Term.rewrite_rules_for e.core id = [] -> (
              (* A fully applied datatype is already in weak head form.
                 Preserve its checked arguments when the input is explicit. *)
              let original =
                Option.bind checked (fun term ->
                    match Term.spine_view [] term with
                    | Term.Def head, args
                      when head = id && List.length args = parameters + indices
                      ->
                        Quotation.reflect_tc_term ~operand:true e ctx r.kit term
                          type_
                    | _ -> None)
              in
              match original with
              | Some term -> Some (Session.eval e ctx term)
              | None ->
                  reduced_type r ctx id (Session.arguments_of_spine e spine))
          | _ -> None)
      | _ -> None)

let sigma_pair (r : Values.run) =
  let e = r.e in
  (Term.datatype_info e.Session.core (Values.need e r.token "SIGMA"))
    .Term.constructors.(0)

(* A discarded search can leave its own question unanswered. Only
   exclude the fresh queried hole, and only after the rollback flag
   has reduced. The caller still checks the result for escaping data. *)
let discarded_query (r : Values.run) first operation result earlier boolean =
  let id = fst !(r.queried) and e = r.e in
  if id < first || operation <> "runSpeculative" || Term.meta_solved e.core id
  then -1
  else
    match Values.view r (returned_value result) with
    | Term.VCon (pair, [ _; flag ])
      when pair = sigma_pair r
           && not (boolean r (Eval.force_operand e.core flag)) ->
        let rec remove = function
          | tail when tail == earlier -> tail
          | { Session.obligation_meta = Term.VFlex (m, _); _ } :: rest
            when m = id ->
              rest
          | head :: rest ->
              Term.tick e.core;
              head :: remove rest
          | [] -> []
        in
        e.obligations <- remove e.obligations;
        id
    | _ -> -1

(* Proper field access is a projection elimination. Suppressing a
   definition's unfolding does not suppress record beta. Only accept
   original, relevant fields without rewrite rules. *)
let exclusions (r : Values.run) options =
  let e = r.e in
  let unsupported () =
    Session.unsupported e r.token "restricted definition reduction"
  in
  let rec loop seen names =
    Term.tick e.core;
    match Values.view r names with
    | Term.VCon (nil, []) when nil = r.kit.nil -> seen
    | Term.VCon (cons, [ item; rest ]) when cons = r.kit.cons ->
        let item = Eval.force_operand e.core item in
        let id = Values.name r item in
        let seen =
          match
            ( Values.view r item,
              Session.Ids.find_opt e.session.fields id,
              (Term.global e.core id).Term.projection_status )
          with
          | ( Term.VLit (Term.Name (Term.Defined_name _)),
              Some (record, field),
              Term.Projection_at _ )
            when (Term.datatype_info e.core record).Term.projections.(field)
                 = id
                 && Term.rewrite_rules_for e.core id = [] -> (
              match seen with
              | Values.No_exclusions -> Values.One_exclusion id
              | Values.One_exclusion prior when prior = id -> seen
              | Values.Functions _ -> unsupported ()
              | _ -> Values.Several_exclusions)
          | Term.VLit (Term.Name (Term.Defined_name _)), None, _
            when Term.rewrite_rules_for e.core id = []
                 &&
                 match (Term.global e.core id).definition with
                 | Term.Function { tree = Some _; builtin = None; _ } -> true
                 | _ -> false -> (
              match seen with
              | Values.No_exclusions -> Values.Functions [ id ]
              | Values.Functions ids when List.compare_length_with ids 16 < 0 ->
                  Values.Functions (id :: ids)
              | _ -> unsupported ())
          | _ ->
              Session.unsupported e r.token
                ("restricted definition reduction for "
               ^ (Term.global e.core id).name)
        in
        loop seen (Eval.force_operand e.core rest)
    | _ -> unsupported ()
  in
  match Values.view r options with
  | Term.VCon (pair, [ flag; names ]) when pair = sigma_pair r -> (
      match Values.view r (Eval.force_operand e.core flag) with
      | Term.VCon (id, []) when id = Values.need e r.token "FALSE" ->
          loop Values.No_exclusions (Eval.force_operand e.core names)
      | _ -> unsupported ())
  | value -> Values.non_canonical r ~value "definition reduction options"

let restricted (r : Values.run) =
  Session.unsupported r.e r.token "restricted definition reduction"

let excluded_names (r : Values.run) ctx =
  match r.excluded with
  | Values.No_exclusions -> Term.VCon (r.kit.nil, [])
  | Values.Functions _ -> restricted r
  | Values.One_exclusion id ->
      Session.eval r.e ctx
        (Quotation.list r.kit [ Term.Lit (Term.Name (Term.Defined_name id)) ])
  | Values.Several_exclusions ->
      Session.unsupported r.e r.token
        "the order of multiple excluded projections"

let check_operation (r : Values.run) operation =
  match r.excluded with
  | Values.Functions _ -> (
      match operation with
      | Some "AGDATCMINFERTYPE" when !(r.normalising) -> restricted r
      | Some
          ( "AGDATCMRETURN" | "AGDATCMBIND" | "AGDATCMUNIFY"
          | "AGDATCMINFERTYPE" | "AGDATCMREDUCE" | "AGDATCMTYPEERROR"
          | "AGDATCMCATCHERROR" | "AGDATCMWITHREDUCEDEFS" ) ->
          ()
      | _ ->
          Session.unsupported r.e r.token
            ("restricted definition reduction in "
            ^ Option.value ~default:"unknown" operation))
  | _ -> ()

let check_hole (r : Values.run) term =
  match r.excluded with
  | Values.Functions _ -> (
      match Term.spine_view [] term with
      | Term.Meta m, _
        when (not (Term.meta_solved r.e.core m))
             && Session.Generated.mem m !(r.holes) ->
          ()
      | _ ->
          Session.unsupported r.e r.token
            "restricted definition reduction outside a fresh goal")
  | _ -> ()

(* A product and an excluded definition are already in weak head form.
   Re-quote the checked syntax, including inserted operands. Never use
   a normal form obtained by unquoting a withheld value. *)
let restricted_head (r : Values.run) ctx source checked type_ =
  match r.excluded with
  | Values.Functions ids -> (
      if not (Reflection_queries.can_reflect r source) then restricted r;
      let checked =
        Unify.instantiate_solved r.e.core ctx.Context.level checked
      in
      (match Term.spine_view [] checked with
      | Term.Pi _, [] -> ()
      | Term.Def id, _ when List.mem id ids -> ()
      | _ -> restricted r);
      match
        Quotation.reflect_tc_term ~operand:true r.e ctx r.kit checked
          (lazy type_)
      with
      | Some reflected -> Some (Session.eval r.e ctx reflected)
      | None -> restricted r)
  | _ -> None
