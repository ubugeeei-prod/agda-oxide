let constructor_equations (e : Session.state) ctx id left right rest =
  let index_fields =
    Option.value ~default:[||] (Session.constructor_of e id).Term.index_fields
  in
  let fields = Array.length index_fields in
  let certified =
    fields > 0 && List.length left = fields && List.length right = fields
  in
  let rec equations index pending left right =
    match (left, right) with
    | [], [] -> pending
    | ( { Term.operand_raw = Term.VDef (l, _) } :: ls,
        { Term.operand_raw = Term.VDef (r, _) } :: rs )
      when l = Term.erased && r = Term.erased ->
        (* Irrelevant evidence contributes no index equation. Retain
           relevant fields even when they are definitionally equal. *)
        equations (index + 1) pending ls rs
    | l :: ls, r :: rs ->
        let l = Eval.force_operand e.core l in
        let r = Eval.force_operand e.core r in
        let pending =
          if
            certified && index_fields.(index)
            && Unify.convertible e.core ctx.Context.level
                 (Session.refresh e ctx l) (Session.refresh e ctx r)
          then pending
          else (l, r) :: pending
        in
        equations (index + 1) pending ls rs
    | _ -> raise (Term.Internal "constructor equation arity")
  in
  equations 0 rest
    (Eval.observed_fields e.core left)
    (Eval.observed_fields e.core right)

(* [λ x → F x] is the same index as [F]. A projected field can also
   be the head. Only remove the fresh arguments in their original order.
   Keep the projections for the record and dependency checks below. *)
let eta_index_variable (e : Session.state) ctx value =
  match value with
  | Term.VLam _ ->
      let rec binders head level = function
        | Term.EApp { Term.operand_raw = Term.VRigid (slot, []) } :: rest
          when level > ctx.Context.level && slot = level - 1 ->
            Term.tick e.core;
            binders head (level - 1) rest
        | ([] | [ Term.EProj _ ] | [ Term.EProj _; Term.EProj _ ]) as prefix
          when level = ctx.level ->
            Term.VRigid (head, prefix)
        | _ -> value
      in
      let rec open_lambdas level = function
        (* Contracting an erased binder could hide an unrestricted use of
           the argument before checking the proposed solution. *)
        | Term.VLam ({ Term.erased = false; _ }, closure) ->
            Term.tick e.core;
            let body =
              Eval.instantiate e.core closure (Term.VRigid (level, []))
            in
            open_lambdas (level + 1) (Eval.force e.core body)
        | Term.VRigid (slot, spine) when slot < ctx.level ->
            binders slot level (Eval.observed_spine e.core spine)
        | _ -> value
      in
      open_lambdas ctx.level value
  | _ -> value

(* A partially refined eta record can still contain its own unchanged
   projections. Compare the fields only if every such occurrence is the
   original projection at that position. A call or mismatched projection
   stays with the ordinary occurs check. *)
let partial_eta (e : Session.state) (ctx : Session.ctx) slot value =
  let core = e.core in
  match value with
  | Term.VCon (id, fields) when not (Options.without_k e.options) ->
      let data = (Session.constructor_of e id).datatype in
      let live s =
        s >= 0 && s < ctx.level
        &&
        let b = Context.slot_binder ctx s in
        not (b.Term.irrelevant || b.erased)
      in
      (* Module members can share the same parameters. Both receivers
         must use the same earlier rigid slot at every position. *)
      let rec same before xs ys =
        match (xs, ys) with
        | [], [] -> true
        | Term.EApp x :: xs, Term.EApp y :: ys -> (
            Term.tick core;
            match (Eval.force_operand core x, Eval.force_operand core y) with
            | Term.VRigid (i, []), Term.VRigid (j, [])
              when i = j && i < before && live i ->
                same before xs ys
            | _ -> false)
        | _ -> false
      in
      let record s =
        live s
        &&
        match Eval.force core (Context.slot_type ctx s) with
        | Term.VDef (owner, []) -> owner = data
        | Term.VDef (owner, args)
          when owner = data && Term.rewrite_rules_for core owner = [] -> (
            match Eval.force core (Context.slot_type ctx slot) with
            | Term.VDef (other, original)
              when other = owner
                   && List.compare_length_with args
                        (Term.datatype_info core data).parameters
                      = 0 ->
                same (min slot s) original args
            | _ -> false)
        | _ -> false
      in
      if
        (not (record slot && Term.eta_record core data))
        || Term.rewrite_rules_for core id <> []
      then None
      else
        let info = Term.datatype_info core data in
        let rec project i copied changed acc = function
          | [] ->
              if i < 0 && copied && changed then
                Some (Term.VCon (id, List.rev acc))
              else None
          | input :: rest when i >= 0 -> (
              Term.tick core;
              let p = info.projections.(i) in
              let next same =
                let field = Term.VRigid (slot, [ Term.EProj (i, p) ]) in
                project (i - 1) (copied || same) (changed || not same)
                  ({ Term.operand_raw = field } :: acc)
                  rest
              in
              if
                Term.irrelevant_field info i
                || Session.Ids.mem e.session.erased p
                || Term.rewrite_rules_for core p <> []
              then None
              else
                match Eval.force core (Eval.force_operand core input) with
                | Term.VRigid (s, [ Term.EProj (j, q) ])
                  when j = i && q = p && record s ->
                    next (slot = s)
                | Term.VRigid (s, []) when s <> slot && live s -> next false
                | _ -> None)
          | _ -> None
        in
        project (Array.length info.projections - 1) false false [] fields
  | _ -> None

(* Whether [slot] occurs strongly rigidly in a constructor-headed [value]:
   reached from the root through fully applied constructors of inductive
   datatypes alone. Only such an occurrence makes [x = c …] a cycle, since a
   solution would then be a proper part of itself. An occurrence under a
   stuck application, a projection, a lambda, or a metavariable can vanish
   once that part computes: [n = suc (pred n)] holds for [n = 1]. Record
   constructors are not followed, so an equation through one stays
   undecided. Irrelevant fields are the erased value and mention no slot.
   [force] puts each value in weak-head normal form first, like Agda's
   [forceNotFree] before its cycle rule. This is [rigid?] of [Occurs] in
   indices.agda, whose [true] answers [decided-cycle] proves sound. *)
let occurs_strongly_rigid (e : Session.state) slot value =
  let under_constructor value =
    match Eval.force e.core value with
    | Term.VCon (id, fields) -> (
        let info = Session.constructor_of e id in
        match Session.datatype_of e info.Term.datatype with
        | Some { Term.record = false; _ } when List.length fields = info.fields
          ->
            Some fields
        | _ -> None)
    | _ -> None
  in
  let rec rigid value =
    Term.tick e.core;
    match Eval.force e.core value with
    | Term.VRigid (x, []) -> x = slot
    | value -> (
        match under_constructor value with
        | Some fields -> Eval.exists_value e.core rigid fields
        | None -> false)
  in
  match under_constructor value with
  | Some fields -> Eval.exists_value e.core rigid fields
  | None -> false

(* A different projection can supply a field of a simple product. Check the
   whole constructor telescope so replacing that field cannot change a later
   field's type. Restrict this case to relevant, unerased global field types
   and parameterless records with eta. *)
let product_field e ctx slot field projection =
  let binder = Context.slot_binder ctx slot in
  if binder.Term.irrelevant || binder.erased then None
  else
    match Eval.force e.Session.core (Context.slot_type ctx slot) with
    | Term.VDef (data, []) -> (
        match Session.datatype_of e data with
        | Some
            {
              Term.record = true;
              Term.eta = true;
              Term.projections;
              Term.constructors = [| constructor |];
              _;
            }
          when field < Array.length projections
               && projections.(field) = projection ->
            let rec domain i selected = function
              | Term.Pi
                  ( { Term.irrelevant = false; Term.erased = false; _ },
                    Term.Def id,
                    rest ) ->
                  Term.tick e.core;
                  domain (i + 1) (if i = field then Some id else selected) rest
              | Term.Def result
                when result = data && i = Array.length projections ->
                  selected
              | _ -> None
            in
            domain 0 None (Term.global e.core constructor).Term.type_
        | _ -> None)
    | _ -> None

(* Substitution must leave a telescope that can be put in dependency
   order. For example, solving [A := F x] is circular when [x : A].
   Follow the current types, since earlier refinements may already
   have changed dependencies. Queue each level at most once. *)
let depends_through_types ?(before_field = 0) ?(before_tail = 0) e
    (ctx : Session.ctx) slot term =
  match term with
  | Term.Con _ | Term.Def _ | Term.Lit _ | Term.Meta _ -> false
  | _ ->
      let seen = Array.make ctx.level false in
      let pending = Stack.create () in
      let enqueue level =
        if not seen.(level) then (
          seen.(level) <- true;
          Stack.push level pending)
      in
      let visit term =
        Context.iter_free_levels ~record_slot:slot ~before_field ~before_tail
          ctx.level enqueue term
      in
      visit term;
      let types = Array.of_list ctx.types in
      while (not seen.(slot)) && not (Stack.is_empty pending) do
        Term.tick e.Session.core;
        let level = Stack.pop pending in
        visit (Eval.quote e.core ctx.level types.(ctx.level - 1 - level))
      done;
      seen.(slot)

(* Two instances of an eta record can have the same first field type
   and different families for the remaining fields. Project each type
   at its own parameters. No earlier field is needed for this domain. *)
let same_first_field (e : Session.state) ctx ~domain slot other projection left
    right =
  let relevant slot =
    let binder = Context.slot_binder ctx slot in
    not (binder.Term.irrelevant || binder.erased)
  in
  match (left, Eval.force e.core right) with
  | Term.VDef (data, _), Term.VDef (other_data, _)
    when data = other_data && relevant slot && relevant other
         && not (Session.Ids.mem e.session.erased projection) -> (
      let field_type slot type_ =
        Session.spine_type e type_
          (Context.slot_value e.core ctx slot)
          [ Term.EProj (0, projection) ]
      in
      match (field_type slot left, field_type other right) with
      | Some a, Some b ->
          Unify.convertible e.core ctx.Context.level a b
          && Option.fold ~none:true
               ~some:(Unify.convertible e.core ctx.level a)
               domain
          && not
               (depends_through_types e ctx slot
                  (Term.Var (ctx.level - 1 - other)))
      | _ -> false)
  | _ -> false

let eta_record_field e type_ field projection =
  match type_ with
  | Term.VDef (data, _) -> (
      match Session.datatype_of e data with
      | Some { Term.record = true; eta = true; projections; irrelevant; _ } as
        record
        when field < Array.length projections
             && projections.(field) = projection
             && not irrelevant.(field) ->
          record
      | _ -> None)
  | _ -> None

let replace_eta_field (e : Session.state) (record : Term.datatype) value field
    replacement =
  let projections = record.projections in
  let constructor = record.constructors.(0) in
  let replacement = { Term.operand_raw = replacement } in
  let rec fields index reversed =
    if index = Array.length projections then reversed
    else (
      Term.tick e.core;
      let operand =
        if index = field then replacement
        else
          let value =
            if record.irrelevant.(index) then Term.VDef (Term.erased, [])
            else Eval.project e.core value index projections.(index)
          in
          { Term.operand_raw = value }
      in
      fields (index + 1) (operand :: reversed))
  in
  let rec replace remaining reversed = function
    | head :: rest when remaining > 0 ->
        Term.tick e.core;
        replace (remaining - 1) (head :: reversed) rest
    | _ :: rest -> List.rev_append reversed (replacement :: rest)
    | [] -> raise (Term.Internal "refined record field")
  in
  let values =
    match value with
    | Term.VCon (id, current) when id = constructor ->
        replace (Array.length projections - 1 - field) [] current
    | _ -> fields 0 []
  in
  Term.VCon (constructor, values)

(* Reconstruct the constructor result at the field's parameters. The
   datatype alone cannot certify a solution when it has indices. *)
let constructor_fits_field (e : Session.state) ctx expected id fields =
  match Eval.force e.core expected with
  | Term.VDef (data, spine) ->
      let info = Session.constructor_of e id in
      info.Term.datatype = data
      && info.fields = List.length fields
      && (not (Session.Ids.mem e.session.erased id))
      && (not (Session.Ids.mem e.session.higher_inductive data))
      &&
      let arguments =
        Context.take info.parameters (Session.arguments_of_spine e spine)
      in
      List.length arguments = info.parameters
      && Unify.convertible e.core ctx.Context.level expected
           (List.fold_left (Session.instantiate_pi e)
              (Term.global e.core id).Term.type_value
              (arguments @ Eval.rev_values e.core fields []))
  | _ -> false

(* Test a constant index under one fresh argument. A closed constructor
   of a parameter-free datatype has a known type even though the lambda
   itself has no inferred head type. *)
let constant_field e ctx expected binder body =
  let st = e.Session.core in
  let relevant (b : Term.binder) =
    b.visibility = Term.Explicit && not (b.erased || b.irrelevant)
  in
  match (body.Term.body, Eval.force st expected) with
  | Term.Con id, Term.VPi (parameter, _, result)
    when relevant binder && relevant parameter && binder.tactic = None -> (
      let fresh = Term.VRigid (ctx.Context.level, []) in
      match Eval.force st (Eval.instantiate st result fresh) with
      | Term.VDef (data, []) as target when data >= 0 -> (
          match Session.datatype_of e data with
          | Some info ->
              info.defined && (not info.record) && info.indices = 0
              && info.parameters = 0
              && constructor_fits_field e ctx target id []
          | None -> false)
      | _ -> false)
  | _ -> false

(* Prefer solving a bare variable unless the pair's type already
   depends on it. In that case solving the variable would create a
   cycle through the dependent tail. *)
let prefer_tail e (ctx : Session.ctx) ~flexible slot = function
  | Term.VCon _ -> true
  | Term.VRigid (x, []) ->
      x <> slot
      && (x < flexible
         || depends_through_types e ctx x (Term.Var (ctx.level - 1 - slot)))
  | _ -> false

(* Match an index at the head of a dependent pair inside a
   chain of tails. Recompute the domain from the refined prefix at each
   step and rebuild the pairs from the inside out. *)
let tail_field (e : Session.state) ctx ~domain slot spine replacement =
  let ( let* ) = Option.bind in
  let binder = Context.slot_binder ctx slot in
  let live p =
    not
      (Session.Ids.mem e.session.erased p
      || Session.Ids.mem e.session.irrelevant p)
  in
  let rec path acc = function
    | [] -> Some acc
    | Term.EProj (1, p) :: rest when live p ->
        Term.tick e.core;
        path (p :: acc) rest
    | _ -> None
  in
  let pair type_ field projection =
    let* record =
      eta_record_field e (Eval.force e.core type_) field projection
    in
    if Array.length record.projections = 2 then Some record else None
  in
  let rec descend first type_ value parents = function
    | p :: rest ->
        Term.tick e.core;
        let* record = pair type_ 1 p in
        let* tail = Session.spine_type e type_ value [ Term.EProj (1, p) ] in
        descend first tail
          (Eval.project e.core value 1 p)
          ((record, value) :: parents)
          rest
    | [] ->
        let* record = pair type_ 0 first in
        let* expected =
          Session.spine_type e type_ value [ Term.EProj (0, first) ]
        in
        let fits =
          match replacement with
          | Term.VCon (id, fields) ->
              constructor_fits_field e ctx expected id fields
          | Term.VRigid (x, []) ->
              Unify.convertible e.core ctx.Context.level expected
                (Context.slot_type ctx x)
          | _ -> false
        in
        if
          Option.fold ~none:true
            ~some:(Unify.convertible e.core ctx.Context.level expected)
            domain
          && fits
          && ((match replacement with Term.VCon (_, []) -> true | _ -> false)
             ||
             let term = Eval.quote e.core ctx.level replacement in
             not
               (Session.term_has_meta e term
               || depends_through_types ~before_tail:(List.length parents) e ctx
                    slot term))
          && Metas.usable_index_solution ~expected e ctx slot replacement
        then
          Some
            (List.fold_left
               (fun tail (record, parent) ->
                 replace_eta_field e record parent 1 tail)
               (replace_eta_field e record value 0 replacement)
               parents)
        else None
  in
  match spine with
  | Term.EProj (0, first) :: tails
    when (not (binder.erased || binder.irrelevant)) && live first ->
      let* projections = path [] tails in
      descend first
        (Context.slot_type ctx slot)
        (Context.slot_value e.core ctx slot)
        [] projections
  | _ -> None

(* Reindex a binary relation along one map. Both the relation and
   the map are checked rigid heads. Each application must match its
   domain at the fresh argument, including the dependent second input. *)
let reindexed_relation (e : Session.state) ctx slot later expected value =
  let core = e.core in
  let explicit (b : Term.binder) =
    b.visibility = Term.Explicit && not (b.erased || b.irrelevant)
  in
  let level = ctx.Context.level in
  let term = Eval.quote core level value in
  match term with
  | Term.Lam
      ( x,
        Term.Lam
          ( y,
            Term.App
              ( Term.App
                  ( Term.Proj (Term.Proj (Term.Var other, i, first), j, second),
                    Term.App (Term.Var f, Term.Var 1) ),
                Term.App (Term.Var g, Term.Var 0) ) ) )
    when explicit x && explicit y && other >= 2 && f >= 2 && f = g
         && other < level + 2
         && f < level + 2
         && not (depends_through_types ~before_field:later e ctx slot term) ->
      let map_slot = level + 1 - f in
      let map = Context.slot_value core ctx map_slot in
      let map_type = Eval.force core (Context.slot_type ctx map_slot) in
      let rec check point target source =
        Term.tick core;
        if point = level + 2 then Unify.convertible core point target source
        else
          match (Eval.force core target, Eval.force core source, map_type) with
          | ( Term.VPi (a, input, result),
              Term.VPi (b, image, body),
              Term.VPi (c, from, into) )
            when explicit a && explicit b && explicit c ->
              let fresh = Term.VRigid (point, []) in
              Unify.convertible core point input from
              && Unify.convertible core (point + 1) image
                   (Eval.instantiate core into fresh)
              && check (point + 1)
                   (Eval.instantiate core result fresh)
                   (Eval.instantiate core body (Eval.apply core map fresh))
          | _ -> false
      in
      let relation_slot = level + 1 - other in
      let relation =
        Term.VRigid
          (relation_slot, [ Term.EProj (j, second); Term.EProj (i, first) ])
      in
      let live slot =
        let binder = Context.slot_binder ctx slot in
        not (binder.Term.irrelevant || binder.erased)
      in
      let projection id =
        not
          (Session.Ids.mem e.session.erased id
          || Session.Ids.mem e.session.irrelevant id)
      in
      live map_slot && live relation_slot && projection first
      && projection second
      && Option.fold ~none:false ~some:(check level expected)
           (Session.type_of e ctx relation)
  | _ -> false

(* Renew both telescopes when solving a nested field. *)
let nested_eta_refinement (e : Session.state) ctx ~domain slot (later, outer_id)
    (field, inner_id) replacement =
  let ( let* ) = Option.bind in
  let live id =
    let s = e.session in
    not (Session.Ids.mem s.erased id || Session.Ids.mem s.irrelevant id)
  in
  let binder = Context.slot_binder ctx slot in
  if
    binder.Term.erased || binder.irrelevant
    || not (live outer_id && live inner_id)
  then None
  else
    let parent = Eval.force e.core (Context.slot_type ctx slot) in
    let* outer = eta_record_field e parent later outer_id in
    let value = Context.slot_value e.core ctx slot in
    let field_type t v i p = Session.spine_type e t v [ Term.EProj (i, p) ] in
    let* base = field_type parent value later outer_id in
    let base = Eval.force e.core base in
    let* inner = eta_record_field e base field inner_id in
    let nested = Eval.project e.core value later outer_id in
    let* expected = field_type base nested field inner_id in
    let agrees = Unify.convertible e.core ctx.Context.level expected in
    let quote () = Eval.quote e.core ctx.level replacement in
    let typed () =
      Option.fold ~none:false ~some:agrees (Session.type_of e ctx replacement)
    in
    if
      Option.fold ~none:true ~some:agrees domain
      && (match replacement with
         | Term.VRigid (other, [ (Term.EProj (earlier, projection) as sibling) ])
           ->
             field = 0 && slot = other && earlier < later && live projection
             && Option.is_some (eta_record_field e parent earlier projection)
             && Option.fold ~none:false ~some:agrees
                  (Session.spine_type e parent value [ sibling ])
         (* The middle field can lie on either side of a nested pair. *)
         | Term.VRigid (other, [ Term.EProj (i, a); Term.EProj (j, b) ])
           when other < slot && i = field && j = later && a = inner_id
                && b = outer_id
                && ((i = 0 && j = 1) || (i = 1 && j = 0)) ->
             let binder = Context.slot_binder ctx other in
             (not (binder.Term.erased || binder.irrelevant))
             && Unify.convertible e.core ctx.level parent
                  (Context.slot_type ctx other)
             && typed ()
             && not (depends_through_types e ctx slot (quote ()))
         | Term.VDef (id, _) when field = 0 && later = 0 && id >= 0 ->
             Option.is_some (Session.datatype_of e id)
             && (match Eval.force e.core expected with
                | Term.VSort (Term.VUniverse _) -> true
                | _ -> false)
             && typed ()
             &&
             let term = quote () in
             Term.term_reads (ref 256) 0 term = 0
             && not (Session.term_has_meta e term)
         | Term.VLit (Term.Nat _ | Term.Wide_nat _) -> typed ()
         | Term.VLam _ when field = 0 && later = 1 ->
             reindexed_relation e ctx slot later expected replacement
         | Term.VCon (id, []) -> constructor_fits_field e ctx expected id []
         | Term.VCon (id, fields) ->
             (* Reject dependencies through the types of fresh fields. *)
             constructor_fits_field e ctx expected id fields
             &&
             let term = quote () in
             not
               (Session.term_has_meta e term
               || depends_through_types e ctx slot term)
         | _ -> false)
      && Metas.usable_index_solution ~expected e ctx slot replacement
    then
      let nested = replace_eta_field e inner nested field replacement in
      Some (replace_eta_field e outer value later nested)
    else None

(* A fresh constructor field may be bound by the pattern of a run-time
   index instead of its erased declaration. For both data and record
   constructors, only a full application exposes its run-time fields.
   Record eta does not affect a field supplied by a constructor. *)
let bind_forced_fields (e : Session.state) (ctx : Session.ctx) fresh slot
    solution =
  let rec erased_field count (binders : Term.binder list) =
    match binders with
    | binder :: rest when count > 0 ->
        binder.Term.erased || erased_field (count - 1) rest
    | _ -> false
  in
  if
    slot >= fresh
    || (not (Options.erasure e.options))
    || e.compile_time > 0 || (Context.slot_binder ctx slot).Term.erased
    || not (erased_field (ctx.level - fresh) ctx.binders)
  then ctx
  else
    let forced = Array.make (ctx.level - fresh) false in
    let changed = ref false in
    let rec visit value =
      Term.tick e.core;
      match Eval.force e.core value with
      | Term.VRigid (level, [])
        when level >= fresh && (Context.slot_binder ctx level).Term.erased ->
          forced.(level - fresh) <- true;
          changed := true
      | Term.VCon (id, values) ->
          let info = Session.constructor_of e id in
          if
            List.length values = info.Term.fields
            && (not (Session.Ids.mem e.session.higher_inductive info.datatype))
            && not (Session.Ids.mem e.session.erased id)
          then
            fields info.parameters (Term.global e.core id).Term.type_
              (List.rev values)
      | _ -> ()
    and fields skip type_ values =
      match (type_, values) with
      | Term.Pi (_, _, body), _ when skip > 0 -> fields (skip - 1) body values
      | Term.Pi (binder, _, body), value :: rest ->
          if not (binder.Term.erased || binder.irrelevant) then
            visit (Eval.force_operand e.core value);
          fields 0 body rest
      | _ -> ()
    in
    visit solution;
    if not !changed then ctx
    else
      let binders =
        List.mapi
          (fun i (binder : Term.binder) ->
            let level = ctx.level - i - 1 in
            if level >= fresh && forced.(level - fresh) then
              { binder with Term.erased = false }
            else binder)
          ctx.binders
      in
      { ctx with Context.binders }
