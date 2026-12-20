module Limits = Eval_limits
module Operands = Eval_operands
module Rewriting = Eval_rewriting

type interval_view =
  | Interval_endpoint of Term.primitive
  | Interval_meet of Term.value * Term.value
  | Interval_join of Term.value * Term.value
  | Interval_complement of Term.value
  | Interval_atom

(* The primitive compares untyped normal forms. Restrict comparison to
   data and bare variables, even under constructors. In particular neither
   normalizing a lambda body nor typed eta conversion is sound here (0664). *)
let rec erase_endpoints (engine : Operands.engine) st left right =
  Term.tick st;
  Term.enter st;
  let rec fields left right =
    match (left, right) with
    | [], [] -> Rewriting.Matched
    | x :: xs, y :: ys -> (
        let x = Operands.force_operand st x in
        let y = Operands.force_operand st y in
        match erase_endpoints engine st x y with
        | Rewriting.Matched -> fields xs ys
        | outcome -> outcome)
    | _ -> Rewriting.Unmatched
  in
  let result =
    match (engine.force st left, engine.force st right) with
    | Term.VFlex (meta, _), _ | _, Term.VFlex (meta, _) ->
        Rewriting.Waiting meta
    | Term.VBlocked (_, _, blocker), _ when blocker <> Term.rigid ->
        Rewriting.Waiting blocker
    | _, Term.VBlocked (_, _, blocker) when blocker <> Term.rigid ->
        Rewriting.Waiting blocker
    | Term.VLit x, Term.VLit y ->
        (match x with
        | Term.Text (bytes, start) ->
            Term.charge st (String.length bytes - start)
        | _ -> ());
        if Term.equal_literals x y then Rewriting.Matched
        else Rewriting.Unmatched
    | Term.VRigid (x, []), Term.VRigid (y, []) when x = y -> Rewriting.Matched
    | Term.VCon (x, xs), Term.VCon (y, ys) when x = y -> fields xs ys
    | _ -> Rewriting.Undecided
  in
  st.Term.depth <- st.depth - 1;
  result

and apply_injective (engine : Operands.engine) st id refl arguments =
  match arguments with
  | [ _; _; proof ] -> (
      Term.tick st;
      match engine.force st proof with
      | Term.VCon (constructor, []) when constructor = refl ->
          Term.VCon (refl, [])
      | proof -> blocked_primitive id arguments proof)
  | _ -> Term.VDef (id, Term.spine_of arguments)

(* Agda's reduction of the De Morgan operations on the interval. A
   connection returns its absorbing element, or its other argument, when one
   argument is an endpoint. Negation swaps the endpoints, cancels a negation,
   and moves inwards through the connections by De Morgan's laws. Anything
   else stays an application, and conversion compares those by their
   disjunctive normal forms. *)
and interval_connection (engine : Operands.engine) st id primitive left right
    arguments =
  Term.tick st;
  (* The unit of the connection and its absorbing element. *)
  let unit =
    if primitive = Term.Interval_min then Term.Interval_one
    else Term.Interval_zero
  in
  let left = engine.force st left in
  match interval_endpoint st left with
  | Some endpoint -> if endpoint = unit then right else left
  | None -> (
      let right = engine.force st right in
      match interval_endpoint st right with
      | Some endpoint -> if endpoint = unit then left else right
      | None -> interval_stuck id arguments [ left; right ])

and interval_negation (engine : Operands.engine) st id names operand arguments =
  Term.tick st;
  let negate operand = engine.apply_global st id [ operand ] in
  let operand = engine.force st operand in
  match interval_view st operand with
  | Interval_endpoint Term.Interval_zero -> Term.VDef (names.Term.one, [])
  | Interval_endpoint _ -> Term.VDef (names.zero, [])
  | Interval_meet (left, right) ->
      engine.apply_global st names.max [ negate left; negate right ]
  | Interval_join (left, right) ->
      engine.apply_global st names.min [ negate left; negate right ]
  | Interval_complement inner -> inner
  | Interval_atom -> interval_stuck id arguments [ operand ]

(* Universal face quantification drops each disjunct that mentions the
   fresh variable, in either polarity. Distribute through connections to
   avoid constructing the disjunctive normal form. A neutral depending
   on the binder keeps the quantification stuck. *)
and face_forall (engine : Operands.engine) st id names line arguments =
  match engine.force st line with
  | Term.VLam (_, closure) -> (
      let size = Limits.rigid_bound engine st line in
      let body = engine.instantiate st closure (Term.VRigid (size, [])) in
      match uniform_face engine st names size body with
      | Some result -> result
      | None -> interval_stuck id arguments [ engine.force st body ])
  | line -> interval_stuck id arguments [ line ]

and uniform_face (engine : Operands.engine) st (names : Term.kan_names) size
    body =
  let zero = Term.VDef (names.Term.endpoints.zero, []) in
  let rec visit value =
    Term.tick st;
    Term.enter st;
    let value = engine.force st value in
    let result =
      match interval_view st value with
      | Interval_meet (x, y) -> combine names.endpoints.min x y
      | Interval_join (x, y) -> combine names.endpoints.max x y
      | Interval_complement (Term.VRigid (slot, [])) when slot = size ->
          Some zero
      | _ -> (
          match value with
          | Term.VRigid (slot, []) when slot = size -> Some zero
          | _ ->
              if Limits.rigid_bound engine st value <= size then Some value
              else None)
    in
    st.Term.depth <- st.depth - 1;
    result
  and combine op x y =
    match visit x with
    | None -> None
    | Some x ->
        Option.map (fun y -> engine.apply_global st op [ x; y ]) (visit y)
  in
  visit body

(* A projection body returns before its field takes any surplus arguments. *)
and project_field_call (engine : Operands.engine) st record field projection =
  Term.enter st;
  Term.tick st;
  let value = engine.project st record field projection in
  st.depth <- st.depth - 1;
  value

(* On the glue face the equivalence maps the partial type to the base. *)
and glue_image (engine : Operands.engine) st equiv_fun la lt base family equiv
    element =
  let at side = engine.apply st side (Term.VDef (Term.erased, [])) in
  engine.apply_global st equiv_fun
    [ lt; la; at family; base; at equiv; element ]

(* On the total face a universe composition reduces to its final type.
   Both unglueU and the glueU boundary check transport back to the base. *)
and transport_back (engine : Operands.engine) st names transport level family
    element =
  transport_side engine st names transport ~reverse:true level family element

and transport_side (engine : Operands.engine) st names transport ~reverse level
    family element =
  let level_line =
    Term.VLam
      ( Term.explicit "i",
        { Term.env = [ { Term.operand_raw = level } ]; Term.body = Term.Var 1 }
      )
  in
  let point =
    if reverse then Term.App (Term.Def names.Term.negation, Term.Var 0)
    else Term.Var 0
  in
  let family_line =
    Term.VLam
      ( Term.explicit "i",
        {
          Term.env = [ { Term.operand_raw = family } ];
          Term.body =
            Term.App (Term.App (Term.Var 1, point), Term.Def Term.erased);
        } )
  in
  engine.apply_global st transport
    [ level_line; family_line; Term.VDef (names.endpoints.zero, []); element ]

(* [primSubOut] of an element of [Sub A φ u] is [u] applied to a proof where
   [φ] is [i1], and [x] for [inS x], as upstream [primSubOut'] reduces. *)
and sub_out (engine : Operands.engine) st id inclusion face partial element rest
    arguments =
  Term.tick st;
  let face = engine.force st face in
  match interval_endpoint st face with
  | Some Term.Interval_one ->
      engine.apply_all st
        (engine.apply st partial (Term.VDef (Term.erased, [])))
        rest
  | _ -> (
      match engine.force st element with
      | Term.VDef (head, [ Term.EApp inner; _; _; _ ]) when head = inclusion ->
          let inner = Operands.force_operand st inner in
          engine.apply_all st inner rest
      | element -> interval_stuck id arguments [ face; element ])

(* A path applied at an endpoint is that endpoint of its type. A path
   lambda, or a function defined by interval clauses, is applied. Any other
   path is neutral, and the application keeps the endpoints for later. *)
and path_apply (engine : Operands.engine) st id left right path point rest
    arguments =
  Term.tick st;
  let point = engine.force st point in
  match interval_endpoint st point with
  | Some Term.Interval_zero -> engine.apply_all st left rest
  | Some _ -> engine.apply_all st right rest
  | None -> (
      let original = path in
      let path = engine.force st path in
      match path_body engine st path point with
      | This value -> (
          match (original, arguments) with
          | Term.VCall _, level :: family :: left :: right :: _ :: _ :: _
            when retains_path st ->
              engine.apply_all st
                (Operands.remember_call st id
                   (Term.spine_of
                      [ level; family; left; right; original; point ])
                   value)
                rest
          | _ -> engine.apply_all st value rest)
      | Null when path != original -> (
          (* A solved constructor must remain visible to the path split.
             Retaining the old meta here would make the wrapper rigid. *)
          match (path, arguments) with
          | Term.VCon _, level :: family :: _ ->
              interval_stuck id
                (level :: family :: left :: right :: path :: point :: rest)
                [ point; path ]
          | _ -> interval_stuck id arguments [ point; path ])
      | Null -> interval_stuck id arguments [ point; path ])

(* A retained call applied at an interior point stays a call of the
   eliminator, so a later endpoint can select it without the path. *)
and retains_path st =
  st.Term.call_inference <> Term.Unique
  && st.operand_capture = None
  && (not st.scope.reading_line)
  && not (Operands.rewriting_active st)

and path_transport_ready st (names : Term.kan_names) =
  st.Term.faces.path_elim >= 0
  && st.faces.union >= 0 && st.faces.hcomp >= 0
  &&
  match st.globals.(st.faces.hcomp).Term.definition with
  | Term.Primitive (Term.Kan (Term.Homogeneous_composition, other)) ->
      names = other
  | _ -> false

and path_transport (engine : Operands.engine) st head spine =
  match (st.Term.globals.(head).Term.definition, spine) with
  | ( Term.Primitive (Term.Kan (Term.Transport, names)),
      [ Term.EApp _; Term.EApp _; Term.EApp family; Term.EApp _ ] )
    when path_transport_ready st names -> (
      let family = Operands.force_operand st family in
      match engine.force st family with
      | Term.VLam _ as family -> (
          let #(_, line) = engine.open_record_line st family in
          match line with Term.VDef (p, _) -> p = st.faces.path | _ -> false)
      | _ -> false)
  | _ -> false

and path_body (engine : Operands.engine) st path point =
  match path with
  | Term.VLam (_, closure) -> This (engine.instantiate st closure point)
  | Term.VDef (head, _) when awaits_arguments st head ->
      This (engine.apply st path point)
  (* Keep Kan operations under the path eliminator until conversion needs
     its value. The eliminator stores both endpoints and the interior
     coordinate. [Unify.path_unfold] applies the operation at that point. *)
  | _ -> Null

and awaits_arguments st id =
  match st.Term.globals.(id).Term.definition with
  | Term.Function { Term.tree = Some _; _ } -> true
  | _ -> false

(* [primPOr i j u v] is [u] where [i] is [i1] or [j] is [i0], and [v] where
   [i] is [i0] or [j] is [i1], as upstream [primPOr] reduces. *)
and partial_union (engine : Operands.engine) st id left_face right_face left
    right rest arguments =
  Term.tick st;
  let left_face = engine.force st left_face in
  match interval_endpoint st left_face with
  | Some Term.Interval_one -> engine.apply_all st left rest
  | Some _ -> engine.apply_all st right rest
  | None -> (
      let right_face = engine.force st right_face in
      match interval_endpoint st right_face with
      | Some Term.Interval_one -> engine.apply_all st right rest
      | Some _ -> engine.apply_all st left rest
      | None -> interval_stuck id arguments [ left_face; right_face ])

(* A stuck interval operation waits for the first operand that waits for a
   metavariable, so it runs again once that is solved. *)
and interval_stuck id arguments operands =
  let rec waiting = function
    | [] -> Term.VDef (id, Term.spine_of arguments)
    | (Term.VFlex (meta, _) | Term.VBlocked (_, _, meta)) :: _
      when meta <> Term.rigid ->
        Term.VBlocked (id, Term.spine_of arguments, meta)
    | _ :: rest -> waiting rest
  in
  waiting operands

and interval_endpoint st value =
  match value with
  | Term.VDef (id, []) -> (
      match st.Term.globals.(id).Term.definition with
      | Term.Primitive ((Term.Interval_zero | Term.Interval_one) as endpoint) ->
          Some endpoint
      | _ -> None)
  | _ -> None

(* The outermost operation of an interval value that is already forced. *)
and interval_view st value =
  match value with
  | Term.VDef (id, spine) | Term.VBlocked (id, spine, _) -> (
      match (st.Term.globals.(id).Term.definition, spine) with
      | ( Term.Primitive ((Term.Interval_zero | Term.Interval_one) as endpoint),
          [] ) ->
          Interval_endpoint endpoint
      | Term.Primitive Term.Interval_min, [ Term.EApp right; Term.EApp left ] ->
          let right = Operands.force_operand st right in
          let left = Operands.force_operand st left in
          Interval_meet (left, right)
      | Term.Primitive Term.Interval_max, [ Term.EApp right; Term.EApp left ] ->
          let right = Operands.force_operand st right in
          let left = Operands.force_operand st left in
          Interval_join (left, right)
      | Term.Primitive (Term.Interval_negation _), [ Term.EApp operand ] ->
          let operand = Operands.force_operand st operand in
          Interval_complement operand
      | _ -> Interval_atom)
  | _ -> Interval_atom

and blocked_primitive id arguments = function
  | Term.VFlex (meta, _) | Term.VBlocked (_, _, meta) ->
      Term.VBlocked (id, Term.spine_of arguments, meta)
  | _ -> Term.VBlocked (id, Term.spine_of arguments, Term.rigid)

(* Keep neutral universe transports until elimination. At the head
   expose only a glued element or a transport from an empty extent
   followed by one with a single interval literal. *)
let adjacent_transport (engine : Operands.engine) st id extent base =
  match base with
  | Term.VDef (head, _) when head >= 0 && not st.Term.globals.(head).sealed -> (
      match st.globals.(head).definition with
      | Term.Primitive (Term.Kan (Term.Glue_universe tr, _)) -> tr = id
      | Term.Primitive (Term.Kan (Term.Transport, _)) when head = id -> (
          match base with
          | Term.VDef (_, [ _; Term.EApp initial; _; _ ]) ->
              (match extent with
              | Term.VRigid (_, []) -> true
              | _ -> (
                  match interval_view st extent with
                  | Interval_complement (Term.VRigid (_, [])) -> true
                  | _ -> false))
              && interval_endpoint st
                   (engine.force st (Operands.force_operand st initial))
                 = Some Term.Interval_zero
          | _ -> false)
      | _ -> false)
  | _ -> false

(* A wall may expose its numeral only on its face, for example when
   glueU becomes the partial element there. Restrict each literal of a
   small join independently. Keep the composition coordinate fresh. *)
let literal_walls (engine : Operands.engine) st size face sides literal =
  match literal with
  | None -> false
  | Some expected when size > 0 && size < 256 ->
      let names = st.Term.faces.endpoints in
      let wall = lazy (Eval_readback.quote engine st size sides) in
      let check slot endpoint =
        if slot < 0 || slot >= size || endpoint < 0 then false
        else (
          Term.charge st size;
          let env =
            List.init size (fun index ->
                let i = size - 1 - index in
                let operand_raw =
                  if i = slot then Term.VDef (endpoint, [])
                  else Term.VRigid (i, [])
                in
                { Term.operand_raw })
          in
          let value = engine.eval st env (Lazy.force wall) in
          let partial = engine.apply st value (Term.VRigid (size, [])) in
          match
            engine.force st
              (engine.apply st partial (Term.VRigid (size + 1, [])))
          with
          | Term.VLit number -> Term.equal_literals expected number
          | _ -> false)
      in
      let rec visit depth v =
        Term.tick st;
        match engine.force st v with
        | Term.VRigid (slot, []) -> check slot names.one
        | v -> (
            match interval_view st v with
            | Interval_complement (Term.VRigid (slot, [])) ->
                check slot names.zero
            | Interval_join (a, b) when depth > 0 ->
                visit (depth - 1) a && visit (depth - 1) b
            (* Constancy on one entire face suffices on its intersection. *)
            | Interval_meet (a, b) when depth > 0 ->
                visit (depth - 1) a || visit (depth - 1) b
            | _ -> false)
      in
      visit 3 face
  | _ -> false
