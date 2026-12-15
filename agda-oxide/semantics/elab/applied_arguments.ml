(* Use the checked argument syntax instead of quoting the normal form of
   a whole record for every member. Closed arguments can be shared, but
   free variables in local arguments must cross the remaining binders. *)
let specialized_member_type core ~shift arguments count type_ =
  let rec subst depth term =
    Core.tick core;
    Core.enter core;
    let result =
      match term with
      | Core.Var index when index >= depth ->
          (* Module parameters are supplied in telescope order. *)
          let argument = arguments.(count - 1 - (index - depth)) in
          if shift && depth > 0 then
            Quotation.map_variables ~lambda_annotations:true core
              (fun n i -> Core.Var (n + i + depth))
              argument
          else argument
      | Core.Var _ | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _
      | Core.Sort
          ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
          | Core.Interval_universe | Core.Level_universe | Core.Size_universe )
        ->
          term
      | Core.Lam (binder, body) ->
          (* A lambda may inherit the original Pi's tactic and transport
             levels. Neither belongs to the reclosed lambda's scope. *)
          Core.Lam (Context.context_binder binder, subst (depth + 1) body)
      | Core.Pi (binder, domain, body) ->
          Core.Pi
            ( Core.map_binder_terms (subst depth) binder,
              subst depth domain,
              subst (depth + 1) body )
      | Core.App (fn, argument) ->
          Core.App (subst depth fn, subst depth argument)
      | Core.Proj (record, field, projection) ->
          Core.Proj (subst depth record, field, projection)
      | Core.Sort (Core.Universe level) ->
          Core.Sort (Core.Universe (subst depth level))
      | Core.Sort (Core.Proposition level) ->
          Core.Sort (Core.Proposition (subst depth level))
      | Core.Sort (Core.Strict level) ->
          Core.Sort (Core.Strict (subst depth level))
    in
    Core.restore_depth core (Core.depth core - 1);
    result
  in
  let rec drop n term =
    if n = 0 then Some (subst 0 term)
    else
      match term with
      | Core.Pi (_, _, body) ->
          Core.tick core;
          drop (n - 1) body
      (* The remaining telescope is visible only after reduction. *)
      | _ -> None
  in
  drop count type_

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
    | Core.EProj _ ->
        Core.tick e.Session.core;
        true
    | Core.EApp _ -> false
  in
  let rec collect acc = function
    | [] -> Some (Array.of_list (List.rev acc))
    | value :: rest -> (
        Core.tick e.Session.core;
        match Core.force e.core value with
        | Core.VRigid (level, []) when level >= 0 && level < ctx.Context.level
          ->
            collect (Core.Var (ctx.level - 1 - level) :: acc) rest
        | Core.VRigid (level, spine) as forced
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
    && (not (Core.rewriting_active e.core))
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
      List.iter (fun _ -> Core.tick e.Session.core) atoms;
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
        raise (Core.Resource_exhausted Core.Steps))

(* Projection calls hide the module parameters. When a partially applied
   module copies a record module, the remaining parent parameters keep
   their original visibility for [open]. The record's own parameters
   remain hidden. Read only the binders, keeping the instantiated types
   and the receiver of the copied projection. *)
let inherit_visibility e token ~skip ~remaining telescope member =
  let rec copy skip remaining parent member =
    if remaining = 0 then member
    else (
      Core.tick e.Session.core;
      match (parent, member) with
      | Core.Pi (_, _, rest), _ when skip > 0 ->
          copy (skip - 1) remaining rest member
      | Core.Pi (binder, _, rest), Core.Pi (field, domain, body) ->
          let depth = Core.depth e.core in
          Core.enter e.core;
          let inner = copy 0 (remaining - 1) rest body in
          Core.restore_depth e.core depth;
          if field.visibility = binder.visibility && body == inner then member
          else
            Core.Pi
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
      Core.Def projection,
      [ Mixfix.Leaf ({ Parse.form = Parse.Ident; first; last; _ } as atom) ] )
    when first = last && count > 1
         && e.Session.core.operand_capture = None
         && (not (Core.rewriting_active e.core))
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
                  | Core.Pi (_, _, body) ->
                      Core.tick e.core;
                      drop (n - 1) body
                  | _ -> None
              in
              drop prefix (Core.global e.core id).Core.type_
          | _ -> None
      in
      match Session.Ids.find_opt e.session.fields projection with
      | Some (record, _) ->
          Option.bind (field_type ()) (fun term ->
              match Core.spine_view [] term with
              | Core.Def id, params
                when id = record
                     && List.length params + 1 = count
                     && List.exists
                          (fun p ->
                            match Core.spine_view [] p with
                            | Core.Def _, _ -> true
                            | _ -> false)
                          params ->
                  Some
                    (List.map
                       (Quotation.map_variables ~lambda_annotations:true e.core
                          (fun n i -> Core.Var (n + i + index + 1)))
                       params)
              | _ -> None)
      | _ -> None)
  | _ -> None
