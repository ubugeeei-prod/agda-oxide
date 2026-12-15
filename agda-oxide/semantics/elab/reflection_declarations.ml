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
  }

(* A failed catchTC branch cannot undo a new global. *)
let generating (r : Values.run) what =
  if !(r.catching) > 0 then
    Session.unsupported r.e r.token (what ^ " inside catchTC");
  Lazy.force r.generation

(* A name for a definition that is not declared yet. Agda's [freshName] and
   the names of [unquoteDecl] are names without a definition; agx reserves
   a global for each, which only a declaration of the metaprogram gives a
   type, and [name] refuses until then. *)
let reserve e spelling =
  Core.add_global e.Session.core
    ~name:(Session.qualified e spelling)
    ~type_:(Core.Def Core.erased)
    ~type_value:(Core.VDef (Core.erased, []))
    Core.Axiom

let spelling_of (r : Values.run) id =
  Values.short_name (Core.global r.e.core id).Core.name

(* Agda's [declareDef] and [declarePostulate]: the reflected type is checked
   in the context the declaration runs in, as a written signature is. A
   declared function must then be defined by [defineFun]. *)
let declare_definition (r : Values.run) ~postulate argument type_ =
  let e = r.e in
  let generation =
    generating r (if postulate then "declarePostulate" else "declareDef")
  in
  match Values.view r argument with
  | Core.VCon (arg, [ info; name_value ]) when arg = r.kit.arg ->
      let info = Core.force_operand r.e.Session.core info in
      let name_value = Core.force_operand r.e.Session.core name_value in
      let visibility = Values.argument_info r info in
      let id = Values.declared_or_reserved r name_value in
      let spelling = spelling_of r id in
      let token =
        match Hashtbl.find_opt generation.reserved id with
        | Some token -> Option.value token ~default:r.token
        | None ->
            raise (Values.Failed ("Multiple definitions of " ^ spelling ^ "."))
      in
      if visibility = Core.Implicit then
        raise (Values.Failed ("Cannot declare hidden function " ^ spelling));
      if visibility = Core.Instance then
        Session.unsupported e r.token "declaring an instance";
      if postulate && Options.safe e.Session.options then
        Session.fail e r.token
          ("Cannot postulate " ^ spelling ^ " with safe flag");
      let ctx = r.origin in
      let mark = Core.meta_count e.core in
      let term, _ = Terms.type_of r ctx type_ in
      Metas.finish_declaration ~defer:(not postulate) e mark;
      let limit = Core.meta_count e.core in
      let global = Core.global e.core id in
      let closed = Context.close ctx term in
      global.Core.type_ <- closed;
      global.type_value <- Core.eval e.core [] closed;
      if ctx.Context.level > 0 then
        Session.Ids.replace e.session.module_parameters id ctx.level;
      if e.root then e.session.definitions <- e.session.definitions + 1;
      generation.dirty <- true;
      Hashtbl.remove generation.reserved id;
      generation.told <- id :: generation.told;
      if not postulate then (
        global.definition <-
          Core.Function
            { Core.tree = None; Core.constant = None; Core.builtin = None };
        Session.seal e id;
        Hashtbl.replace generation.definable id ();
        e.pending <- (id, token) :: e.pending;
        if limit > mark then e.deferred <- (id, mark, limit) :: e.deferred)
  | value -> Values.non_canonical r ~value "argument"

type continuation =
  | Done
  | Then of Core.value * continuation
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
      Session.declare e (Session.text e token)
        (Session.global_entity id r.origin.level 0);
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
  if generation.tactic then Termination.check e [ (id, r.token) ]

let message_part (r : Values.run) ctx part =
  match Values.view r part with
  | Core.VCon (_, [ value ]) -> (
      let value = Core.force_operand r.e.Session.core value in
      match Values.view r value with
      | Core.VLit (Core.Text (bytes, start)) -> Core.text_contents bytes start
      | Core.VLit (Core.Name (Core.Defined_name id | Core.Refixed_name (id, _)))
        ->
          Values.short_name (Core.global r.e.core id).Core.name
      | Core.VLit (Core.Name (Core.Copied_name { spelling; _ })) ->
          Values.short_name spelling
      | _ when !(r.withheld) ->
          Session.unsupported r.e r.token
            "an error that shows a term once a reflection is withheld"
      | value -> Session.show r.e ctx value)
  | _ -> Values.non_canonical r "error part"

(* Agda's error message for [typeError]: the parts side by side. *)
let message (r : Values.run) ctx parts =
  String.concat "" (List.map (message_part r ctx) (Values.items r parts))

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
        Core.tick e.core;
        match Values.view r parts with
        | Core.VCon (nil, []) when nil = r.kit.nil -> Buffer.contents buffer
        | Core.VCon (cons, [ part; rest ]) when cons = r.kit.cons ->
            let part = Core.force_operand r.e.Session.core part in
            let rest = Core.force_operand r.e.Session.core rest in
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
  | Evaluated of Core.value
  | With_operand of Core.value * Core.closure

let returned_value = function
  | Evaluated value | With_operand (value, _) -> value

let reflect_hole (r : Values.run) ctx hole type_ =
  let meta =
    match Core.spine_view [] hole with
    | Core.Meta meta, _ -> meta
    | _ -> raise (Core.Internal "a tactic's hole is a metavariable")
  in
  r.holes :=
    Session.Generated.add meta (hole, type_, ctx.Context.env) !(r.holes);
  let reflected =
    Core.App
      ( Core.App (Core.Con r.kit.meta, Core.Lit (Core.Metavariable meta)),
        Core.Con r.kit.nil )
  in
  Session.eval r.e ctx reflected

(* A constructor candidate can require a constant family to depend on a
   fresh binder. Fail that candidate before recursing on its arguments.
   Only a spine of bare variables gives an exact scope. *)
let wake_branch e =
  Core.wake e.Session.core;
  let escapes level flex value =
    match Core.force e.core flex with
    | Core.VFlex (_, spine) ->
        let rec collect slots = function
          | [] ->
              (* A sealed function is a neutral head here. Its own
                 clauses cannot become available to this trial. Preserve
                 genuine missing clauses and indirect blockers. *)
              let head =
                match Core.force e.core value with
                | Core.VBlocked (id, spine, blocker)
                  when blocker = Core.undefined id
                       && (Core.global e.core id).Core.sealed ->
                    Core.VDef (id, spine)
                | value -> value
              in
              Core.rigid_outside e.core level slots head
          | Core.EApp { Core.operand_raw = Core.VRigid (slot, []) } :: rest ->
              Core.tick e.core;
              collect (slot :: slots) rest
          | _ -> false
        in
        collect [] (Core.observed_spine e.core spine)
    | _ -> false
  in
  List.iter
    (fun (eq : Core.postponed) ->
      if
        (not (Core.waits_on_guard e.core eq))
        && (escapes eq.Core.level eq.left eq.right
           || escapes eq.level eq.right eq.left)
      then raise Core.Mismatch)
    e.core.postponed

(* Weak head reduction exposes the PathP head, not the normal forms
   of its arguments. Preserve each argument as a typed stand-in. *)
let reduced_path (r : Values.run) ctx value =
  let e = r.e in
  match Session.path_type e value with
  | None -> None
  | Some (level, family, left, right) ->
      let id = Values.need e r.token "PATHP" in
      let rec arguments type_ = function
        | [] -> []
        | argument :: rest -> (
            match Core.force e.core type_ with
            | Core.VPi (binder, domain, closure) ->
                let stand = Values.withhold r ctx argument (lazy domain) in
                let reflected =
                  Quotation.arg r.kit binder
                    (Core.quote e.core ctx.Context.level stand)
                in
                reflected
                :: arguments (Core.instantiate e.core closure argument) rest
            | _ -> Session.unsupported e r.token "the telescope of PathP")
      in
      let args =
        arguments (Core.global e.core id).Core.type_value
          [ level; family; left; right ]
      in
      let term =
        Quotation.construct r.kit.def
          [
            Core.Lit (Core.Name (Core.Defined_name id));
            Quotation.list r.kit args;
          ]
      in
      Some (Session.eval e ctx term)

let sigma_pair (r : Values.run) =
  let e = r.e in
  (Core.datatype_info e.Session.core (Values.need e r.token "SIGMA"))
    .Core.constructors.(0)

(* Proper field access is a projection elimination. Suppressing a
   definition's unfolding does not suppress record beta. Only accept
   original, relevant fields without rewrite rules. *)
let excluded_projections (r : Values.run) options =
  let e = r.e in
  let unsupported () =
    Session.unsupported e r.token "restricted definition reduction"
  in
  let rec loop seen names =
    Core.tick e.core;
    match Values.view r names with
    | Core.VCon (nil, []) when nil = r.kit.nil -> seen
    | Core.VCon (cons, [ item; rest ]) when cons = r.kit.cons ->
        let item = Core.force_operand e.core item in
        let id = Values.name r item in
        (match
           ( Values.view r item,
             Session.Ids.find_opt e.session.fields id,
             (Core.global e.core id).Core.projection_status )
         with
        | ( Core.VLit (Core.Name (Core.Defined_name _)),
            Some (record, field),
            Core.Projection_at _ )
          when (Core.datatype_info e.core record).Core.projections.(field) = id
               && Core.rewrite_rules_for e.core id = [] ->
            ()
        | _ -> unsupported ());
        let seen =
          match seen with
          | Values.No_exclusions -> Values.One_exclusion id
          | Values.One_exclusion prior when prior = id -> seen
          | _ -> Values.Several_exclusions
        in
        loop seen (Core.force_operand e.core rest)
    | _ -> unsupported ()
  in
  match Values.view r options with
  | Core.VCon (pair, [ flag; names ]) when pair = sigma_pair r -> (
      match Values.view r (Core.force_operand e.core flag) with
      | Core.VCon (id, []) when id = Values.need e r.token "FALSE" ->
          loop Values.No_exclusions (Core.force_operand e.core names)
      | _ -> unsupported ())
  | value -> Values.non_canonical r ~value "definition reduction options"
