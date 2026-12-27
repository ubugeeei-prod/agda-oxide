(* The arguments of a module application that its members can share as syntax,
   and how the signatures of the members are read back. *)

(* A solved metavariable, applied to variables of the context. *)
let rec solved_parameter core level = function
  | Term.Meta id -> Term.meta_solved core id
  | Term.App (fn, Term.Var index) when index >= 0 && index < level ->
      Term.tick core;
      solved_parameter core level fn
  | _ -> false

(* Keep names in local signatures of a fully applied module. An
   implicit argument can be the solved application of a metavariable to
   the surrounding clause variables. Reclosing the signature shifts
   those variables just as for a projected record parameter. *)
let named_application (e : Session.state) (ctx : Session.ctx) prefix count given
    =
  let core = e.core in
  let rec check named count = function
    | [] -> named && count = 0
    | argument :: rest -> (
        let next = count - 1 in
        Term.tick core;
        match argument with
        | Term.Def id when id >= 0 && id < core.scope.completed_globals ->
            check true next rest
        | Term.Lit _ -> check named next rest
        | _ -> solved_parameter core ctx.level argument && check named next rest
        )
  in
  (* Exported signatures must reify solved levels in the enclosing scope. *)
  e.defer_local_types && prefix = 0
  && core.call_inference = Term.Unique
  && core.faces.path < 0
  && core.operand_capture = None
  && (not (Eval.rewriting_active core))
  && List.for_all Fun.id ctx.bound
  && check false count given

(* Whether the arguments of a module can keep their syntax outside the
   application: nothing local is being solved, captured or rewritten. *)
let can_retain (e : Session.state) (ctx : Session.ctx) prefix count given =
  let core = e.core in
  prefix >= 0 && prefix <= ctx.level && ctx.level > 0 && count > 0
  && count <= 32
  && ctx.first_partial = max_int
  && Option.is_none e.generalizing
  && core.call_inference = Term.Unique
  && core.faces.path < 0
  && core.operand_capture = None
  && (not (Eval.rewriting_active core))
  && List.compare_length_with given count = 0
  && List.for_all Fun.id ctx.bound

(* An argument has another form than those that a signature can keep. *)
exception Other

(* A variable, or a level over variables that was solved. *)
let parameter (e : Session.state) (ctx : Session.ctx) term =
  let core = e.core in
  let in_scope index = index >= 0 && index < ctx.level in
  let is_level_atom = function
    | Term.VRigid (slot, []), _ -> in_scope slot
    | _ -> false
  in
  Term.tick core;
  match term with
  | Term.Var index when in_scope index -> term
  | _ when solved_parameter core ctx.level term -> (
      match Eval.force core (Session.eval e ctx term) with
      | Term.VRigid (slot, []) when in_scope slot ->
          Term.Var (ctx.level - slot - 1)
      | Term.VLevel (_, atoms) as level
        when List.compare_length_with atoms 32 <= 0
             && List.for_all is_level_atom atoms ->
          Session.quote e ctx level
      | _ -> raise_notrace Other)
  | _ -> raise_notrace Other

(* A completed definition applied to parameters. *)
let rec builder (e : Session.state) ctx fuel term =
  match term with
  | Term.Def id when fuel < 32 && id >= 0 && id < e.core.scope.completed_globals
    ->
      term
  | Term.App (fn, argument) when fuel > 0 ->
      Term.tick e.core;
      let fn = builder e ctx (fuel - 1) fn in
      Term.App (fn, parameter e ctx argument)
  | _ -> raise_notrace Other

(* The receiver of a record module can be a completed builder applied
   to the section variables. Keep the builder in each signature, but
   reify solved levels before copying them into an exported signature. *)
let retained_arguments (e : Session.state) (ctx : Session.ctx) prefix count
    given =
  if named_application e ctx prefix count given then Some (Array.of_list given)
  else if not (can_retain e ctx prefix count given) then None
  else
    let arguments = Array.of_list given in
    try
      if prefix = 0 then (
        arguments.(count - 1) <- builder e ctx 32 arguments.(count - 1);
        for index = 0 to count - 2 do
          arguments.(index) <- parameter e ctx arguments.(index)
        done;
        Some arguments)
      else
        (* Match the enclosing variables added by reference_with_type,
           followed by the actual slots inferred for this opening. *)
        Some
          (Array.init (prefix + count) (fun index ->
               if index < prefix then (
                 Term.tick e.core;
                 Term.Var (ctx.level - 1 - index))
               else parameter e ctx arguments.(index - prefix)))
    with Other -> None

(* The steps for writing a member type with its calls named, and for
   writing it unfolded once the first form has turned out expensive. *)
let named_steps = 65536
let unfolded_steps = 8388608

(* The steps for unfolding the type of an instance before naming its
   arguments instead. *)
let instance_steps = 65_536

(* Write a type with its calls named. A call can carry arguments that its
   value drops, so this form can be the larger one. Unfold a type that is
   expensive to name, and return to the names when that is expensive too. *)
let named_type core level type_ =
  match
    Session.within_steps core named_steps (Eval.quote_let core level) type_
  with
  | This named -> named
  | Null -> (
      match
        Session.within_steps core unfolded_steps
          (Eval.quote_signature core level)
          type_
      with
      | This unfolded -> unfolded
      | Null -> Eval.quote_let core level type_)

(* A complete application inside a section can put the same proof in
   many members. Keep calls to completed definitions in those signatures.
   A local opening can still be waiting for its arguments. Preserve
   those obligations and keep only calls to earlier definitions outside
   speculative solutions. Escaping arguments still force readback. *)
let member_quotation e (ctx : Session.ctx) ~complete =
  let core = e.Session.core in
  if
    complete && ctx.level > 0 && (not e.shadowing) && core.faces.path < 0
    && core.call_inference = Term.Unique
    && (not core.scope.reading_line)
    && ((not e.defer_local_types)
       || core.solution_trail = None
          && core.operand_capture = None
          && not (core.scope.reading_endpoint || Eval.rewriting_active core))
    && List.for_all Fun.id ctx.bound
  then named_type core ctx.level
  else Eval.quote_signature core ctx.level

(* A projection applied to variables or their fields needs only substitution.
   Quoting its result can unfold large, shared record indices. Use the
   actual slots after hidden argument inference, never the unsolved syntax.
   A nonzero prefix would require substituting the enclosing section too.
   Inside a where block, type checking can be deferred. Use only the
   original clause telescope and still require every argument to force
   to a variable. A record body can also pass fields of that record.
   Deferred metas continue through normal readback. *)
let projection_arguments e ctx prefix values =
  let field_path = function
    | Term.EProj _ ->
        Term.tick e.Session.core;
        true
    | Term.EApp _ -> false
  in
  let rec collect acc = function
    | [] -> Some (Array.of_list (List.rev acc))
    | value :: rest -> (
        Term.tick e.Session.core;
        match Eval.force e.core value with
        | Term.VRigid (level, []) when level >= 0 && level < ctx.Context.level
          ->
            collect (Term.Var (ctx.level - 1 - level) :: acc) rest
        | Term.VRigid (level, spine) as forced
          when level = ctx.level - 1
               && Option.is_some e.field_record
               && List.for_all field_path spine ->
            collect (Session.quote e ctx forced :: acc) rest
        | _ -> None)
  in
  if
    prefix = 0 && ctx.level > 0
    && ((not e.defer_local_types)
       || (e.where_prefix = ctx.level && not e.shadowing))
    && e.core.operand_capture = None
    && (not (Eval.rewriting_active e.core))
    && List.for_all Fun.id ctx.bound
  then collect [] values
  else None

(* The steps for reading back one type of a copied module. A type at its
   arguments is evaluated again at every use, so it only replaces one that is
   out of reach. *)
let readback_steps = unfolded_steps

(* The enclosing variables and the arguments as they were elaborated. A type
   that takes too long to read back can keep them. *)
let elaborated_arguments e (ctx : Session.ctx) prefix given =
  if not (List.for_all Fun.id ctx.bound) then None
  else
    let enclosing = min prefix ctx.level in
    let given =
      List.map (Unify.instantiate_solved e.Session.core ctx.level) given
    in
    if List.exists (Session.term_has_meta e) given then None
    else
      Some
        (Array.append
           (Array.init enclosing (fun slot -> Term.Var (ctx.level - 1 - slot)))
           (Array.of_list given))

(* Read back the type of a member with [read]. When that takes too long, keep
   its [declared] type at [arguments], of which it takes [count]. *)
let read_type core arguments ~count ~declared read =
  match Term.attempt core ~steps:readback_steps read with
  | Some type_ -> type_
  | None -> (
      let specialized =
        Option.bind (Lazy.force arguments) (fun arguments ->
            Member_signatures.specialized core ~shift:true arguments count
              declared)
      in
      match specialized with Some type_ -> type_ | None -> read ())
