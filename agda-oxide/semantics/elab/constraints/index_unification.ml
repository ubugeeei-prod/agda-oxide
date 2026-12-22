include Index_fields

(* First-order unification of datatype indices over the flexible slots. *)
let rec unify_indices ?domain ?fresh ~strict (e : Session.state) ctx ~flexible
    equations =
  match equations with
  | [] -> Session.Unified ctx
  | (left, right) :: rest -> (
      let read value =
        let call = Index_parameters.refresh e ctx value in
        #(call, eta_index_variable e ctx (Eval.force e.core call))
      in
      let #(l, left) = read left in
      let #(r, right) = read right in
      (* Project the result at the record telescope. Keep the head neutral. *)
      let expand id fields neutral =
        let info = Session.constructor_of e id in
        match Option.map (Eval.force e.core) domain with
        | Some (Term.VDef (data, _))
          when data = info.Term.datatype
               && Term.eta_record e.core data
               && info.fields > 0
               && List.length fields = info.fields
               && Eval.for_all_values e.core
                    (function
                      | Term.VRigid (slot, []) -> slot >= flexible | _ -> false)
                    fields ->
            let record = Term.datatype_info e.core data in
            let rec project index values =
              if index = info.fields then Term.VCon (id, values)
              else (
                Term.tick e.core;
                let projection = record.Term.projections.(index) in
                if
                  Term.irrelevant_field record index
                  || Session.Ids.mem e.session.erased projection
                then neutral
                else
                  let field = Eval.project e.core neutral index projection in
                  project (index + 1) ({ Term.operand_raw = field } :: values))
            in
            if Array.length record.projections = info.fields then project 0 []
            else neutral
        | _ -> neutral
      in
      let neutral = Index_parameters.neutral ctx in
      let #(left, right) =
        match (left, right) with
        | Term.VCon (id, fields), _ when neutral right ->
            #(left, expand id fields right)
        | _, Term.VCon (id, fields) when neutral left ->
            #(expand id fields left, right)
        | _ -> #(left, right)
      in
      (* Later equations can still reveal a constructor clash. *)
      let blocked outcome =
        match unify_indices ~strict e ctx ~flexible rest with
        | Session.Impossible -> Session.Impossible
        | _ -> outcome
      in
      let undecided () =
        blocked (Index_parameters.stuck e ctx l left r right)
      in
      let fits slot = Index_parameters.fits e ctx domain slot in
      let solve slot value original =
        let ctx =
          match fresh with
          | None -> ctx
          | Some first -> bind_forced_fields e ctx first slot value
        in
        let depends = depends_through_types e ctx slot in
        if Index_parameters.independent_call e ctx slot original depends then
          unify_indices ~strict e
            (Session.refine e ctx ~flexible slot original)
            ~flexible rest
        else
          let term = Eval.quote e.core ctx.Context.level value in
          if Term.free_in (ctx.level - 1 - slot) term then
            match partial_eta e ctx slot value with
            | Some expanded ->
                unify_indices ~strict e ctx ~flexible ((expanded, value) :: rest)
            | None ->
                if Index_cycles.occurs_strongly_rigid e slot value then
                  Session.Impossible
                else
                  blocked
                  @@ Session.Stuck
                       (Printf.sprintf "%s occurs in %s"
                          (Session.show e ctx (Term.VRigid (slot, [])))
                          (Session.show e ctx value))
          else if depends term then
            blocked
            @@ Session.Stuck
                 (Printf.sprintf "%s depends on %s through a variable type"
                    (Session.show e ctx value)
                    (Session.show e ctx (Term.VRigid (slot, []))))
          else if not (Metas.usable_index_solution e ctx slot value) then
            blocked
            @@ Session.Stuck
                 (Printf.sprintf "cannot use %s as a run-time solution for %s"
                    (Session.show e ctx value)
                    (Session.show e ctx (Term.VRigid (slot, []))))
          else
            let value =
              Index_parameters.solution e ctx slot value original depends
            in
            unify_indices ~strict e
              (Session.refine e ctx ~flexible slot value)
              ~flexible rest
      in
      let refine_record slot value =
        (* A fully determined slot is a definition for new metavariables. *)
        let ctx =
          Context.refine e.core ctx
            ~keep_bound:(Session.mentions e ctx slot value)
            ~flexible slot value
        in
        unify_indices ~strict e ctx ~flexible rest
      in
      let refine_field slot field projection replacement compatible =
        let type_ = Eval.force e.core (Context.slot_type ctx slot) in
        match eta_record_field e type_ field projection with
        | Some record when compatible type_ ->
            let value = Context.slot_value e.core ctx slot in
            refine_record slot
              (replace_eta_field e record value field replacement)
        | _ -> undecided ()
      in
      let solve_field slot other field projection other_field other_projection
          replacement =
        refine_field slot field projection replacement @@ fun type_ ->
        if field = other_field && projection = other_projection then
          let other_type = Context.slot_type ctx other in
          Unify.convertible e.core ctx.level type_ other_type
          || field = 0
             && same_first_field e ctx ~domain slot other projection type_
                  other_type
        else
          match product_field e ctx slot field projection with
          | None -> false
          | Some id ->
              product_field e ctx other other_field other_projection = Some id
      in
      (* A closed constructor can determine the first field independently. *)
      let solve_first slot projection id replacement =
        refine_field slot 0 projection replacement @@ fun type_ ->
        let binder = Context.slot_binder ctx slot in
        let info = Session.constructor_of e id in
        (not
           (binder.Term.irrelevant || binder.erased
           || Session.Ids.mem e.session.erased projection
           || Session.Ids.mem e.session.erased id))
        && info.Term.fields = 0
        &&
        match Session.datatype_of e info.datatype with
        | Some { Term.record = false; Term.indices = 0; _ } -> (
            match
              Session.spine_type e type_
                (Context.slot_value e.core ctx slot)
                [ Term.EProj (0, projection) ]
            with
            | Some field_type -> (
                match Eval.force e.core field_type with
                | Term.VDef (data, _) when data = info.datatype ->
                    Option.fold ~none:true
                      ~some:(Unify.convertible e.core ctx.level field_type)
                      domain
                | _ -> false)
            | None -> false)
        | _ -> false
      in
      (* An equation can determine a projection of an eta record without
         determining its other fields. Earlier projections may occur both
         in the solution and in the types of its free variables. *)
      let solve_projection slot field projection replacement =
        refine_field slot field projection replacement @@ fun type_ ->
        let binder = Context.slot_binder ctx slot in
        (not
           (binder.Term.erased || binder.irrelevant
           || Session.Ids.mem e.session.erased projection))
        &&
        match
          Session.spine_type e type_
            (Context.slot_value e.core ctx slot)
            [ Term.EProj (field, projection) ]
        with
        | None -> false
        | Some expected ->
            let agrees = Unify.convertible e.core ctx.level expected in
            Option.fold ~none:true ~some:agrees domain
            && (match replacement with
               | Term.VLam (binder, body) ->
                   field = 0 && constant_field e ctx expected binder body
               | Term.VCon (id, fields) ->
                   constructor_fits_field e ctx expected id fields
               | _ ->
                   Option.fold ~none:false ~some:agrees
                     (Session.type_of e ctx replacement))
            &&
            let term = Eval.quote e.core ctx.level replacement in
            (not
               (Index_parameters.blocked e ctx.level slot field term
               || depends_through_types ~before_field:field e ctx slot term))
            && Metas.usable_index_solution ~expected e ctx slot replacement
      in
      (* In [point (base n) = f x], the type of [f] may end in
         [Carrier (base n)]. This projection precedes the point in
         the inner eta telescope. Check the codomain under a fresh
         variable and require both input and argument to be independent
         of [n]. Rebuild [base n] with its original carrier, then let
         [refine_field] retain the outer structure at the new point. *)
      let solve_point slot first second fn argument value =
        let live id =
          not
            (Session.Ids.mem e.session.erased id
            || Session.Ids.mem e.session.irrelevant id)
        in
        let accessible x =
          let b = Context.slot_binder ctx x in
          not (b.Term.erased || b.irrelevant)
        in
        let independent v =
          let t = Eval.quote e.core ctx.level v in
          not (Session.term_has_meta e t || depends_through_types e ctx slot t)
        in
        let compatible carrier expected =
          match Eval.force e.core (Context.slot_type ctx fn) with
          | Term.VPi
              ({ Term.erased = false; irrelevant = false; _ }, input, closure)
            ->
              let codomain =
                Eval.instantiate e.core closure (Term.VRigid (ctx.level, []))
              in
              (match Eval.force e.core codomain with
              | Term.VRigid (s, [ Term.EProj (0, c); Term.EProj (0, f) ]) ->
                  s = slot && c = carrier && f = first
              | _ -> false)
              && Unify.convertible e.core (ctx.level + 1) expected codomain
              && Option.fold ~none:true
                   ~some:(Unify.convertible e.core ctx.level expected)
                   domain
              && independent input
              && independent (Eval.force_operand e.core argument)
              && Metas.usable_index_solution ~expected e ctx slot value
          | _ -> false
        in
        let parent = Context.slot_type ctx slot in
        let old = Context.slot_value e.core ctx slot in
        match
          ( old,
            Option.map (Eval.force e.core)
              (Session.spine_type e parent old [ Term.EProj (0, first) ]) )
        with
        | Term.VRigid (owner, []), Some (Term.VDef (data, _) as ty)
          when owner = slot && accessible slot && accessible fn && live first
               && live second -> (
            match Session.datatype_of e data with
            | Some
                {
                  Term.record = true;
                  Term.eta = true;
                  Term.defined = true;
                  Term.projections = [| carrier; point |];
                  Term.constructors = [| pack |];
                  Term.irrelevant = [| false; false |];
                  _;
                }
              when point = second && live carrier && live pack ->
                let nested = Eval.project e.core old 0 first in
                let saved = Eval.project e.core nested 0 carrier in
                let base =
                  Term.VCon
                    ( pack,
                      [
                        { Term.operand_raw = value };
                        { Term.operand_raw = saved };
                      ] )
                in
                refine_field slot 0 first base (fun _ ->
                    Option.fold ~none:false ~some:(compatible carrier)
                      (Session.spine_type e ty nested [ Term.EProj (1, point) ]))
            | _ -> undecided ())
        | _ -> undecided ()
      in
      let solve_record slot = function
        | Some refined -> refine_record slot refined
        | None -> undecided ()
      in
      let solve_nested slot later parent field inner value =
        solve_record slot
          (nested_eta_refinement e ctx ~domain slot (later, parent)
             (field, inner) value)
      in
      let solve_tail slot spine value =
        solve_record slot (tail_field e ctx ~domain slot spine value)
      in
      let reflexive () =
        if (not strict) && Options.without_k e.options then
          blocked
          @@ Session.Needs_generalization
               (Printf.sprintf
                  "cannot eliminate the reflexive equation %s = %s without K"
                  (Session.show e ctx left) (Session.show e ctx right))
        else unify_indices ~strict e ctx ~flexible rest
      in
      match (left, right) with
      | Term.VRigid (x, []), Term.VRigid (y, []) when x = y -> reflexive ()
      | Term.VRigid (x, []), Term.VRigid (y, [])
        when x >= flexible && y >= flexible ->
          let solve_left =
            if
              Options.erasure e.options && e.compile_time = 0
              && (Context.slot_binder ctx x).Term.erased
                 <> (Context.slot_binder ctx y).Term.erased
            then (Context.slot_binder ctx x).Term.erased
            else x > y
          in
          if solve_left && fits x then solve x right r
          else if fits y then solve y left l
          else if fits x then solve x right r
          else undecided ()
      | ( (Term.VRigid (x, []) as variable),
          Term.VRigid (slot, [ Term.EProj (field, projection) ]) )
      | ( Term.VRigid (slot, [ Term.EProj (field, projection) ]),
          (Term.VRigid (x, []) as variable) )
        when slot >= flexible && x <> slot
             && (x < flexible
                || depends_through_types e ctx x
                     (Term.Var (ctx.level - 1 - slot))) ->
          solve_projection slot field projection variable
      | Term.VRigid (x, xs), Term.VRigid (y, ys)
        when Index_parameters.paired_tails e ~flexible x xs y ys ->
          if x > y then solve_tail x xs right else solve_tail y ys left
      | ( Term.VRigid (slot, (_ :: _ :: _ as spine)),
          (( Term.VCon _ | Term.VBlocked _
           | Term.VRigid (_, ([] | [ Term.EProj _ ])) ) as value) )
      | ( (( Term.VCon _ | Term.VBlocked _
           | Term.VRigid (_, ([] | [ Term.EProj _ ])) ) as value),
          Term.VRigid (slot, (_ :: _ :: _ as spine)) )
        when slot >= flexible && prefer_tail e ctx ~flexible slot spine value ->
          solve_tail slot spine value
      | Term.VRigid (x, []), _ when x >= flexible && fits x -> solve x right r
      | _, Term.VRigid (y, []) when y >= flexible && fits y -> solve y left l
      | ( Term.VRigid
            (slot, [ Term.EProj (0, inner); Term.EProj (later, parent) ]),
          (Term.VRigid (other, [ Term.EProj _ ]) as value) )
      | ( (Term.VRigid (other, [ Term.EProj _ ]) as value),
          Term.VRigid
            (slot, [ Term.EProj (0, inner); Term.EProj (later, parent) ]) )
        when slot = other && slot >= flexible ->
          solve_nested slot later parent 0 inner value
      | ( Term.VRigid
            (slot, [ Term.EProj (field, inner); Term.EProj (later, parent) ]),
          (( Term.VCon _ | Term.VDef _ | Term.VLam _
           | Term.VLit (Term.Nat _ | Term.Wide_nat _) ) as value) )
      | ( (( Term.VCon _ | Term.VDef _ | Term.VLam _
           | Term.VLit (Term.Nat _ | Term.Wide_nat _) ) as value),
          Term.VRigid
            (slot, [ Term.EProj (field, inner); Term.EProj (later, parent) ]) )
        when slot >= flexible ->
          solve_nested slot later parent field inner value
      | ( Term.VRigid (x, [ Term.EProj (i, a); Term.EProj (j, b) ]),
          Term.VRigid (y, [ Term.EProj (k, c); Term.EProj (l, d) ]) )
        when x <> y && i = k && j = l
             && i + j = 1
             && a = c && b = d
             && max x y >= flexible ->
          if x > y then solve_nested x j b i a right
          else solve_nested y j d i c left
      | ( Term.VRigid (x, [ Term.EProj (0, p) ]),
          (Term.VRigid (y, [ Term.EProj (1, q) ]) as v) )
      | ( (Term.VRigid (y, [ Term.EProj (1, q) ]) as v),
          Term.VRigid (x, [ Term.EProj (0, p) ]) )
        when x >= flexible && Index_parameters.earlier_second e ctx x p y q ->
          solve_projection x 0 p v
      | ( Term.VRigid (x, [ Term.EProj (field, projection) ]),
          Term.VRigid (y, [ Term.EProj (other_field, other_projection) ]) )
        when x <> y && max x y >= flexible ->
          if x > y then
            solve_field x y field projection other_field other_projection right
          else
            solve_field y x other_field other_projection field projection left
      | ( Term.VRigid (slot, [ Term.EProj (1, second); Term.EProj (0, first) ]),
          (Term.VRigid (fn, [ Term.EApp argument ]) as value) )
      | ( (Term.VRigid (fn, [ Term.EApp argument ]) as value),
          Term.VRigid (slot, [ Term.EProj (1, second); Term.EProj (0, first) ])
        )
        when slot >= flexible && slot <> fn ->
          solve_point slot first second fn argument value
      (* Keep the other record intact when solving a projected field. *)
      | ( Term.VRigid (slot, [ Term.EProj (field, projection) ]),
          (Term.VRigid (other, [ Term.EProj (_, p); Term.EProj (_, q) ]) as
           value) )
      | ( (Term.VRigid (other, [ Term.EProj (_, p); Term.EProj (_, q) ]) as value),
          Term.VRigid (slot, [ Term.EProj (field, projection) ]) )
        when slot >= flexible && slot <> other
             && Index_parameters.live_pair e ctx other p q ->
          solve_projection slot field projection value
      | ( Term.VRigid (x, [ Term.EProj (0, projection) ]),
          (Term.VCon (id, []) as value) )
      | ( (Term.VCon (id, []) as value),
          Term.VRigid (x, [ Term.EProj (0, projection) ]) )
        when x >= flexible -> (
          (* Only a constructor of an unindexed datatype is closed. An
             indexed one is checked like any other replacement. *)
          match
            Session.datatype_of e (Session.constructor_of e id).Term.datatype
          with
          | Some { Term.record = false; Term.indices = 0; _ } ->
              solve_first x projection id value
          | _ -> solve_projection x 0 projection value)
      | ( Term.VRigid (x, [ Term.EProj (field, projection) ]),
          (( Term.VBlocked _ | Term.VLit _ | Term.VDef _ | Term.VCon _
           | Term.VLam _
           | Term.VRigid (_, Term.EApp _ :: _) ) as value) )
      | ( (( Term.VBlocked _ | Term.VLit _ | Term.VDef _ | Term.VCon _
           | Term.VLam _
           | Term.VRigid (_, Term.EApp _ :: _) ) as value),
          Term.VRigid (x, [ Term.EProj (field, projection) ]) )
        when x >= flexible ->
          solve_projection x field projection value
      (* A partial constructor is a function. Only use disjointness and
         injectivity after both constructors have received all fields. *)
      | Term.VCon (left, left_fields), Term.VCon (right, right_fields)
        when List.length left_fields
             = (Session.constructor_of e left).Term.fields
             && List.length right_fields
                = (Session.constructor_of e right).Term.fields -> (
          if left <> right then Session.Impossible
          else if strict || not (Options.without_k e.options) then
            unify_indices ~strict e ctx ~flexible
              (List.rev_append
                 (Eval.combine_values e.core left_fields right_fields)
                 rest)
          else
            let info = Session.constructor_of e left in
            match
              ( Session.datatype_of e info.Term.datatype,
                Option.map (Eval.force e.core) domain )
            with
            | ( Some { Term.record; Term.indices; _ },
                Some (Term.VDef (id, spine)) )
              when id = info.datatype
                   && (record
                      || indices > 0 && Sizes.active e
                         && Option.is_some info.index_fields) -> (
                (* Keep dependent fields at their equation types to
                   prevent solving a smaller size at a larger one. *)
                let parameters =
                  Context.take info.parameters
                    (Session.arguments_of_spine e spine)
                in
                let fields =
                  List.rev (Eval.combine_values e.core left_fields right_fields)
                in
                match
                  unify_telescope ?index_fields:info.index_fields ~strict e ctx
                    ~flexible left parameters fields
                with
                | Session.Unified ctx ->
                    unify_indices ~strict e ctx ~flexible rest
                | Session.Impossible -> Session.Impossible
                | (Session.Stuck _ | Session.Needs_generalization _) as outcome
                  ->
                    blocked outcome)
            | Some { Term.indices; _ }, _
              when indices > 0 && Option.is_none info.index_fields -> (
                (* Field equations can expose a clash, but success alone
                   does not justify injectivity at a fixed index. Even a
                   nullary constructor such as [refl] needs its indices
                   checked in the dependent equation telescope. *)
                let equations =
                  constructor_equations e ctx left left_fields right_fields rest
                in
                match unify_indices ~strict e ctx ~flexible equations with
                | Session.Unified _ ->
                    Session.Needs_generalization
                      "cannot apply constructor injectivity without K"
                | outcome -> outcome)
            | _ ->
                unify_indices ~strict e ctx ~flexible
                  (constructor_equations e ctx left left_fields right_fields
                     rest))
      | Term.VLit left, Term.VLit right -> (
          if
            (* A text literal can be a slice of a longer string, so equal
             literals need not be structurally equal. A natural is a
             constructor form and is decided by injectivity. Equal strings,
             characters, or words are deleted as Agda does, which needs K. *)
            not (Term.equal_literals left right)
          then Session.Impossible
          else
            match left with
            | Term.Nat _ | Term.Wide_nat _ ->
                unify_indices ~strict e ctx ~flexible rest
            | Term.Text _ | Term.Character _ | Term.Word _ | Term.Float _
            | Term.Name _ | Term.Metavariable _ ->
                reflexive ())
      | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number),
          Term.VCon (constructor, fields) )
      | ( Term.VCon (constructor, fields),
          Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) ) -> (
          match (Session.builtin e "ZERO", Session.builtin e "SUC", fields) with
          | Some zero, _, [] when constructor = zero ->
              if Term.natural_zero number then
                unify_indices ~strict e ctx ~flexible rest
              else Session.Impossible
          | _, Some suc, [ field ] when constructor = suc ->
              if Term.natural_zero number then Session.Impossible
              else
                unify_indices ~strict e ctx ~flexible
                  (( Term.VLit (Term.natural_pred number),
                     Eval.force_operand e.core field )
                  :: rest)
          | _ -> Session.Impossible)
      | _ -> (
          let fallback () =
            if Unify.convertible e.core ctx.level left right then reflexive ()
            else undecided ()
          in
          (* Agda's [StripSizeSuc]: [↑ u = ↑ v] is [u = v], and as
             [↑ ∞ = ∞], [↑ u = ∞] is [u = ∞]. *)
          let successor value =
            match (Session.builtin e "SIZESUC", value) with
            | Some suc, Term.VDef (id, [ Term.EApp argument ]) when id = suc ->
                let argument = Eval.force_operand e.core argument in
                Some argument
            | _ -> None
          in
          let infinity value =
            match (Session.builtin e "SIZEINF", value) with
            | Some inf, Term.VDef (id, []) -> id = inf
            | _ -> false
          in
          if not (Options.sized_types e.options) then fallback ()
          else
            match (successor left, successor right) with
            | Some left, Some right ->
                unify_indices ~strict e ctx ~flexible ((left, right) :: rest)
            | Some left, None when infinity right ->
                unify_indices ~strict e ctx ~flexible ((left, right) :: rest)
            | None, Some right when infinity left ->
                unify_indices ~strict e ctx ~flexible ((left, right) :: rest)
            | _ -> fallback ()))

(* After a blocked equation, inspect later domains in the symbolic
   telescope. Distinct constructors of [D i] clash even with [i]
   unknown. At a variable type [B], neither endpoint determines the
   datatype of the equation. *)
and unify_telescope ?fresh ?index_fields ~strict e ctx ~flexible data parameters
    equations =
  let rec comparable (ctx : Session.ctx) index solved type_ pending = function
    | [] -> List.rev pending
    | ((left, _) as pair) :: rest -> (
        Term.tick e.Session.core;
        match Eval.force e.core type_ with
        | Term.VPi (_, domain, body) ->
            let pending =
              if index <= solved then pending
              else
                match Eval.force e.core domain with
                | Term.VDef (id, _)
                  when Option.is_some (Session.datatype_of e id) ->
                    pair :: pending
                | _ -> pending
            in
            let value =
              if index < solved then Session.refresh e ctx left
              else Term.VRigid (ctx.level + index - solved, [])
            in
            comparable ctx (index + 1) solved
              (Eval.instantiate e.core body value)
              pending rest
        | _ -> raise (Term.Internal "index telescope arity"))
  in
  let telescope () =
    List.fold_left (Session.instantiate_pi e)
      (Term.global e.core data).Term.type_value parameters
  in
  let rec loop ctx solved type_ = function
    | [] -> Session.Unified ctx
    | [ _ ] as last when Option.is_none type_ ->
        unify_indices ?fresh ~strict e ctx ~flexible last
    | ((left, _) as pair) :: rest -> (
        let domain =
          Option.map
            (fun type_ ->
              match Eval.force e.core type_ with
              | Term.VPi (_, domain, _) ->
                  Index_parameters.refresh_domain e ctx domain
              | _ -> raise (Term.Internal "index telescope domain"))
            type_
        in
        let outcome =
          match pair with
          | Term.VDef (l, _), Term.VDef (r, _)
            when l = Term.erased && r = Term.erased ->
              Session.Unified ctx
          | l, r
            when match index_fields with
                 | Some fields ->
                     fields.(Array.length fields - 1 - solved)
                     && Unify.convertible e.core ctx.level
                          (Session.refresh e ctx l) (Session.refresh e ctx r)
                 | None -> false ->
              Session.Unified ctx
          | (Term.VCall _ as call), Term.VRigid (slot, [])
            when solved = 0 && index_fields = None
                 && Index_parameters.initial_field e ctx fresh flexible slot
                      call (fun e ctx slot term ->
                        depends_through_types e ctx slot term) ->
              Session.Unified
                (Session.refine e ctx ~flexible:ctx.level slot call)
          | _ -> unify_indices ?fresh ?domain ~strict e ctx ~flexible [ pair ]
        in
        match outcome with
        | Session.Unified ctx ->
            let type_ =
              Option.map
                (fun type_ -> Session.instantiate_pi e type_ left)
                type_
            in
            loop ctx (solved + 1) type_ rest
        | Session.Impossible -> Session.Impossible
        | (Session.Stuck _ | Session.Needs_generalization _) as blocked
          when rest = [] ->
            blocked
        | (Session.Stuck _ | Session.Needs_generalization _) as blocked -> (
            let later = comparable ctx 0 solved (telescope ()) [] equations in
            (* A final index independent of the blocked equation may
               determine a variable needed to reduce that equation.
               Keep both domain checks and the original split boundary. *)
            let retry =
              match (blocked, rest, later, type_, index_fields) with
              | Session.Stuck _, [ _ ], [ _ ], Some type_, None
                when not (Options.sized_types e.options) -> (
                  match Eval.force e.core type_ with
                  | Term.VPi (_, _, { Term.body = Term.Pi (_, next, _); _ })
                    when not (Term.free_in 0 next) ->
                      Some (Session.instantiate_pi e type_ left)
                  | _ -> None)
              | _ -> None
            in
            match retry with
            | Some next -> (
                match loop ctx (solved + 1) (Some next) rest with
                | Session.Unified refined -> loop refined solved type_ [ pair ]
                | Session.Impossible -> Session.Impossible
                | _ -> blocked)
            | None -> (
                match unify_indices ~strict e ctx ~flexible later with
                | Session.Impossible -> Session.Impossible
                | _ -> blocked)))
  in
  (* Subtyping lets an endpoint inhabit a larger type than its own.
     Only a variable at the equation's exact type can be instantiated. *)
  let type_ =
    if
      equations <> []
      && (Options.sized_types e.options
         || ((not strict) && Options.without_k e.options))
    then Some (telescope ())
    else None
  in
  loop ctx 0 type_ equations
