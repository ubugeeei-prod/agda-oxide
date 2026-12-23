(* Use the checked argument syntax instead of quoting the normal form of
   a whole record for every member. Closed arguments can be shared, but
   free variables in local arguments must cross the remaining binders. *)
let specialized_member_type core ~shift arguments count type_ =
  let rec subst depth term =
    Term.tick core;
    Term.enter core;
    let result =
      match term with
      | Term.Var index when index >= depth ->
          (* Module parameters are supplied in telescope order. *)
          let argument = arguments.(count - 1 - (index - depth)) in
          if shift && depth > 0 then
            Quotation.map_variables ~lambda_annotations:true core
              (fun n i -> Term.Var (n + i + depth))
              argument
          else argument
      | Term.Var _ | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _
      | Term.Sort
          ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
          | Term.Interval_universe | Term.Level_universe | Term.Size_universe )
        ->
          term
      | Term.Lam (binder, body) ->
          (* A lambda may inherit the original Pi's tactic and transport
             levels. Neither belongs to the reclosed lambda's scope. *)
          Term.Lam (Context.context_binder binder, subst (depth + 1) body)
      | Term.Pi (binder, domain, body) ->
          Term.Pi
            ( Term.map_binder_terms (subst depth) binder,
              subst depth domain,
              subst (depth + 1) body )
      | Term.App (fn, argument) ->
          Term.App (subst depth fn, subst depth argument)
      | Term.Proj (record, field, projection) ->
          Term.Proj (subst depth record, field, projection)
      | Term.Sort (Term.Universe level) ->
          Term.Sort (Term.Universe (subst depth level))
      | Term.Sort (Term.Proposition level) ->
          Term.Sort (Term.Proposition (subst depth level))
      | Term.Sort (Term.Strict level) ->
          Term.Sort (Term.Strict (subst depth level))
    in
    Term.restore_depth core (Term.depth core - 1);
    result
  in
  let rec drop n term =
    if n = 0 then Some (subst 0 term)
    else
      match term with
      | Term.Pi (_, _, body) ->
          Term.tick core;
          drop (n - 1) body
      (* The remaining telescope is visible only after reduction. *)
      | _ -> None
  in
  drop count type_

let rec solved_parameter core level = function
  | Term.Meta id -> Term.meta_solved core id
  | Term.App (fn, Term.Var i) when i >= 0 && i < level ->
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
  let rec check named n = function
    | [] -> named && n = 0
    | arg :: rest -> (
        Term.tick core;
        match arg with
        | Term.Def id when id >= 0 && id < core.scope.completed_globals ->
            check true (n - 1) rest
        | Term.Lit _ -> check named (n - 1) rest
        | _ -> solved_parameter core ctx.level arg && check named (n - 1) rest)
  in
  (* Exported signatures must reify solved levels in the enclosing scope. *)
  e.defer_local_types && prefix = 0
  && core.call_inference = Term.Unique
  && core.faces.path < 0
  && core.operand_capture = None
  && (not (Eval.rewriting_active core))
  && List.for_all Fun.id ctx.bound
  && check false count given

(* The receiver of a record module can be a completed builder applied
   to the section variables. Keep the builder in each signature, but
   reify solved levels before copying them into an exported signature. *)
let retained_arguments (e : Session.state) (ctx : Session.ctx) prefix count
    given =
  if named_application e ctx prefix count given then Some (Array.of_list given)
  else
    let core = e.core in
    if
      prefix < 0 || prefix > ctx.level || ctx.level = 0 || count = 0
      || count > 32
      || ctx.first_partial <> max_int
      || Option.is_some e.generalizing
      || core.call_inference <> Term.Unique
      || core.faces.path >= 0
      || core.operand_capture <> None
      || Eval.rewriting_active core
      || List.compare_length_with given count <> 0
      || not (List.for_all Fun.id ctx.bound)
    then None
    else
      let exception Other in
      let slot i = i >= 0 && i < ctx.level in
      let parameter term =
        Term.tick core;
        match term with
        | Term.Var i when slot i -> term
        | _ when solved_parameter core ctx.level term -> (
            match Eval.force core (Session.eval e ctx term) with
            | Term.VRigid (i, []) when slot i -> Term.Var (ctx.level - i - 1)
            | Term.VLevel (_, atoms) as level
              when List.compare_length_with atoms 32 <= 0
                   && List.for_all
                        (function
                          | Term.VRigid (i, []), _ -> slot i | _ -> false)
                        atoms ->
                Session.quote e ctx level
            | _ -> raise_notrace Other)
        | _ -> raise_notrace Other
      in
      let rec builder fuel term =
        match term with
        | Term.Def id
          when fuel < 32 && id >= 0 && id < core.scope.completed_globals ->
            term
        | Term.App (fn, arg) when fuel > 0 ->
            Term.tick core;
            let fn = builder (fuel - 1) fn in
            Term.App (fn, parameter arg)
        | _ -> raise_notrace Other
      in
      try
        let args = Array.of_list given in
        if prefix = 0 then (
          args.(count - 1) <- builder 32 args.(count - 1);
          for i = 0 to count - 2 do
            args.(i) <- parameter args.(i)
          done;
          Some args)
        else
          (* Match the enclosing variables added by reference_with_type,
             followed by the actual slots inferred for this opening. *)
          Some
            (Array.init (prefix + count) (fun i ->
                 if i < prefix then (
                   Term.tick core;
                   Term.Var (ctx.level - 1 - i))
                 else parameter args.(i - prefix)))
      with Other -> None

(* A complete application inside a section can put the same proof in
   many members. Keep calls to completed definitions in those signatures.
   The readback still unfolds a call whose arguments would escape. *)
let member_quotation e (ctx : Session.ctx) ~complete =
  let core = e.Session.core in
  if
    complete && ctx.level > 0 && (not e.defer_local_types) && (not e.shadowing)
    && core.faces.path < 0
    && core.call_inference = Term.Unique
    && (not core.scope.reading_line)
    && List.for_all Fun.id ctx.bound
  then Eval.quote_let core ctx.level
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

(* A closed operator, such as [ n ], occupies one argument even when
   other arguments follow. An inert head keeps the module name out of
   operator resolution. Reject a reading that takes it as an operand. *)
let module_arguments e ctx (atoms : Parse.expr list) =
  match atoms with
  | [] -> []
  | [ atom ] -> [ Mixfix.Leaf atom ]
  | first :: _ -> (
      List.iter (fun _ -> Term.tick e.Session.core) atoms;
      let head =
        { Parse.first = first.first; last = first.first; form = Underscore }
      in
      let tails = Operators.qualified_tails e atoms in
      let atoms = head :: atoms in
      (* A standalone name may also be an infix part. Only complete
         readings that keep the head are alternatives here. *)
      let select chosen = function
        | Mixfix.Apply (Mixfix.Leaf found, arguments) when found == head -> (
            match chosen with
            | None -> Some arguments
            | Some _ -> Session.fail e first.first "ambiguous module arguments")
        | _ -> chosen
      in
      try
        let tokens =
          List.map (Operators.classify ~tails ~sections:true e ctx) atoms
          |> Array.of_list
        in
        let chosen =
          match Mixfix.resolve tokens with
          | Ok tree -> select None tree
          | Error _ -> None
        in
        match
          List.fold_left select chosen
            (Operators.readings ~tails ~sections:true e ctx atoms)
        with
        | Some arguments -> arguments
        | None -> Session.fail e first.first "could not parse module arguments"
      with Mixfix.Resource_exhausted ->
        raise (Term.Resource_exhausted Term.Steps))

(* Any direct member can supply the record module's telescope, including
   a method sorted before the first field. Its final module parameter is
   the receiver. Look only through the remaining module binders. *)
let record_method e parameters type_ =
  let rec record = function
    | Term.App (fn, _) ->
        Term.tick e.Session.core;
        record fn
    | Term.Def id when id >= 0 -> (
        match Session.datatype_of e id with
        | Some data -> data.Term.record
        | None -> false)
    | _ -> false
  in
  let rec receiver n = function
    | Term.Pi (_, _, body) when n > 1 ->
        Term.tick e.core;
        receiver (n - 1) body
    | Term.Pi ({ visibility = Term.Explicit; _ }, domain, _) -> record domain
    | _ -> false
  in
  receiver parameters type_

(* Projection calls hide the module parameters. When a partially applied
   module copies a record module, the remaining parent parameters keep
   their original visibility for [open]. The record's own parameters
   remain hidden. Read only the binders, keeping the instantiated types
   and the receiver of the copied projection. *)
let inherit_visibility e token ~skip ~remaining telescope member =
  let rec copy skip remaining parent member =
    if remaining = 0 then member
    else (
      Term.tick e.Session.core;
      match (parent, member) with
      | Term.Pi (_, _, rest), _ when skip > 0 ->
          copy (skip - 1) remaining rest member
      | Term.Pi (binder, _, rest), Term.Pi (field, domain, body) ->
          let depth = Term.depth e.core in
          Term.enter e.core;
          let inner = copy 0 (remaining - 1) rest body in
          Term.restore_depth e.core depth;
          if field.visibility = binder.visibility && body == inner then member
          else
            Term.Pi
              ({ field with visibility = binder.visibility }, domain, inner)
      | _ ->
          Session.unsupported e token
            "a projection with a reduced parent telescope")
  in
  copy skip remaining telescope.Scope.closed_type member

(* While checking a record, the receiver of an open can be a field in
   the telescope or a projection of the record under construction. Its
   checked type gives the hidden parameters directly. The ordinary
   application checker still checks the explicit receiver. *)
let record_parameters e ctx contents head count arguments =
  match (contents.Scope.telescope, head, arguments) with
  | ( None,
      Term.Def projection,
      [ Mixfix.Leaf ({ Parse.form = Parse.Ident; first; last; _ } as atom) ] )
    when first = last && count > 1
         && e.Session.core.operand_capture = None
         && (not (Eval.rewriting_active e.core))
         && List.for_all Fun.id ctx.Context.bound -> (
      let index = Context.lookup ctx (Session.text e first) in
      let field_type () =
        if index >= 0 then
          let type_ = List.nth ctx.telescope index in
          if Lazy.is_val type_ then Some (Lazy.force type_) else None
        else
          match Session.named_entity e ctx atom with
          | Some (Session.Global { id; prefix; _ })
            when prefix = ctx.level
                 &&
                 match
                   (e.field_record, Session.Ids.find_opt e.session.fields id)
                 with
                 | Some (owner, level), Some (record, _) ->
                     owner = record && level + 1 = prefix
                 | _ -> false ->
              let rec drop n term =
                if n = 0 then Some term
                else
                  match term with
                  | Term.Pi (_, _, body) ->
                      Term.tick e.core;
                      drop (n - 1) body
                  | _ -> None
              in
              drop prefix (Term.global e.core id).Term.type_
          | _ -> None
      in
      match Session.Ids.find_opt e.session.fields projection with
      | Some (record, _) ->
          Option.bind (field_type ()) (fun term ->
              match Term.spine_view [] term with
              | Term.Def id, params
                when id = record
                     && List.length params + 1 = count
                     && List.exists
                          (fun p ->
                            match Term.spine_view [] p with
                            | Term.Def _, _ -> true
                            | _ -> false)
                          params ->
                  Some
                    (List.map
                       (Quotation.map_variables ~lambda_annotations:true e.core
                          (fun n i -> Term.Var (n + i + index + 1)))
                       params)
              | _ -> None)
      | _ -> None)
  | _ -> None
