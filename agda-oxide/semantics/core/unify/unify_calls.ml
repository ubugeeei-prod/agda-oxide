(* Agda's [checkSyntacticEquality] compares two terms before reducing them.
   Two applications of one definition to syntactically equal arguments are
   convertible by congruence, whatever their unfolded images. Retained calls
   give conversion the same shortcut. The walk reads solved metavariables,
   assigns nothing and spends at most [budget] steps. A difference or an
   exhausted budget leaves ordinary conversion in charge. Identical
   values are trivially the same. *)

let budget = 256

let same_arguments st s t =
  let start = st.Term.fuel in
  (* After a local solve, two copies of a proof can differ only in
     the identity of the syntax in their closures. Share the larger
     probe between the code and the captured arguments. *)
  let budget = if Unify_bodies.can_compare_copies st then 1024 else budget in
  let step () =
    if start - st.Term.fuel >= budget then false
    else (
      Term.tick st;
      true)
  in
  let rec expose = function
    | Term.VFlex (meta, spine) as value -> (
        match st.Term.metas.(meta).Term.solution with
        | Some solution -> expose (Eval.apply_spine st solution spine)
        | None -> value)
    | Term.VLevel _ as value -> Eval.force st value
    | value -> value
  in
  let rec same a b =
    a == b
    || step ()
       &&
       match (expose a, expose b) with
       | Term.VCall (i, s, _), Term.VCall (j, t, _) -> i = j && spine s t
       | Term.VRigid (i, s), Term.VRigid (j, t)
       | Term.VDef (i, s), Term.VDef (j, t)
       | Term.VFlex (i, s), Term.VFlex (j, t) ->
           i = j && spine s t
       | Term.VBlocked (i, s, k), Term.VBlocked (j, t, l) ->
           i = j && k = l && spine s t
       | Term.VCon (i, xs), Term.VCon (j, ys) -> i = j && cells xs ys
       (* Structural [=] identifies the two float zeros, which Agda's
          [doubleDenotEq] distinguishes. *)
       | Term.VLit i, Term.VLit j -> Term.equal_literals i j
       | Term.VLam (p, c), Term.VLam (q, d) -> p == q && closure c d
       | Term.VPi (p, x, c), Term.VPi (q, y, d) ->
           p == q && same x y && closure c d
       | Term.VSort (Term.VUniverse x), Term.VSort (Term.VUniverse y) ->
           same x y
       | Term.VLevel (i, xs), Term.VLevel (j, ys) -> i = j && levels xs ys
       | _ -> false
  and levels xs ys =
    xs == ys
    ||
    match (xs, ys) with
    | (x, i) :: xs, (y, j) :: ys -> i = j && same x y && levels xs ys
    | _ -> false
  and cells xs ys =
    xs == ys
    ||
    match (xs, ys) with
    | x :: xs, y :: ys ->
        same (Eval.force_operand st x) (Eval.force_operand st y) && cells xs ys
    | _ -> false
  and spine xs ys =
    xs == ys
    ||
    match (xs, ys) with
    | Term.EApp x :: xs, Term.EApp y :: ys ->
        same (Eval.force_operand st x) (Eval.force_operand st y) && spine xs ys
    | Term.EProj (i, j) :: xs, Term.EProj (k, l) :: ys ->
        i = k && j = l && spine xs ys
    | _ -> false
  and closure (c : Term.closure) d =
    Unify_bodies.same_body st ~project:true ~depth:64
      ~remaining:(budget - (start - st.fuel))
      c.Term.body d.Term.body
    && cells c.env d.env
  in
  st.Term.operand_capture = None && spine s t

let same_call st left right =
  left == right
  ||
  match (left, right) with
  | Term.VCall (i, s, _), Term.VCall (j, t, _) when i = j ->
      same_arguments st s t
  | _ -> false

let call_body = Unify_projected_calls.call_body

(* A named function [below j x = carrier (relation j x)] can be
   compared to the projected relation itself or its composition. *)
let relation_call st wrapper a b opposite =
  let target receiver =
    match opposite with
    | Term.VCall (g, _, _) when g = receiver -> This opposite
    | Term.VCall (g, (_ :: _ :: _ :: _ as args), _) -> (
        match call_body st g args with
        | This
            ( env,
              (Term.App
                 ( (Term.Var 2 | Term.App (Term.Var 2, _)),
                   Term.App (Term.Var 1, Term.Var 0) ) as expr) ) -> (
            match Eval.eval st env expr with
            | Term.VCall (id, _, _) as result when id = receiver -> This result
            | _ -> Null)
        | _ -> Null)
    | _ -> Null
  in
  match (Term.global st wrapper).definition with
  | Term.Function
      {
        tree =
          Some
            (Term.Bind
              (Term.Bind
                (Term.Body
                  (Term.App
                     ( fn,
                       Term.App (Term.App (Term.Def rel, Term.Var 1), Term.Var 0)
                     ) as expr))));
        builtin = None;
        _;
      }
    when rel <> wrapper && not (Term.global st wrapper).sealed -> (
      let receiver =
        match fn with
        | Term.Def f -> f
        | Term.App (Term.Def f, Term.Def l) when l = Term.level_zero -> f
        | Term.App
            ( Term.Def f,
              Term.App (Term.App (Term.Meta m, Term.Var 1), Term.Var 0) )
          when Term.meta_solved st m ->
            f
        | _ -> -1
      in
      if receiver < 0 then Null
      else
        match target receiver with
        | This
            (Term.VCall
               (_, Term.EApp { operand_raw = Term.VCall (head, _, _) } :: _, _)
             as other)
          when head = rel -> (
            Term.tick st;
            match Eval.eval st [ b; a ] expr with
            | Term.VCall
                (id, Term.EApp { operand_raw = Term.VCall (h, _, _) } :: _, _)
              as call
              when id = receiver && h = rel ->
                This (call, other)
            | _ -> Null)
        | _ -> Null)
  | _ -> Null

(* When an inferred local field denotes [fst (letValue Γ)], expose
   its record only if the checked binding is the very same binary
   operation as the receiver of the opposite first projection. *)
let projected_argument st accessor outer arguments operation =
  (* A generated projection applies the captured value to its original
     context. Reject extra, missing or permuted arguments before evaluation. *)
  let rec forwarded index args term =
    match (args, term) with
    | Term.EApp _ :: more, Term.App (fn, Term.Var slot) when slot = index ->
        Term.tick st;
        forwarded (index + 1) more fn
    | [], Term.Def id when id <> outer -> id
    | _ -> -1
  in
  match call_body st outer arguments with
  | This (_, Term.Proj (receiver, 0, field)) when field = accessor -> (
      let local = forwarded 0 arguments receiver in
      match call_body st local arguments with
      | This (env, (Term.App (Term.App (Term.Def op, _), _) as expr))
        when op = operation -> (
          match Eval.eval st env expr with
          | Term.VCall (id, _, _) as arg when id = operation -> This arg
          | _ -> Null)
      | _ -> Null)
  | _ -> Null

let projected_trial compare (engine : Unify_spines.engine) st level left right =
  let attempt a b =
    match (a, b) with
    | ( Term.VCall
          ( field,
            Term.EApp
              {
                operand_raw =
                  Term.VCall (op, ([ Term.EApp _; Term.EApp _ ] as spine), _) as
                  arg;
              }
            :: _,
            _ ),
        Term.VCall (alias, args, _) )
      when alias <> field && op >= 0
           && op < Term.global_count st
           && st.Term.call_inference = Term.Lossy
           && st.faces.path < 0 && st.operand_capture = None
           && (not (Eval.rewriting_active st))
           && alias >= 0
           && alias < Term.global_count st
           && (Term.global st alias).projection_status = Term.Pattern_projection
      -> (
        match projected_argument st field alias args op with
        | Null -> false
        | This other ->
            Unify_trials.trial ~commit:true st (fun () ->
                (match
                   Unify_spines.applied_type st (Term.global st op) spine
                 with
                | Term.VDef (data, _)
                  when data >= 0
                       && data < Term.global_count st
                       && Term.eta_record st data ->
                    let info = Term.datatype_info st data in
                    if
                      not
                        (info.defined
                        && Array.length info.projections = 2
                        && info.projections.(0) = field
                        && not (Term.irrelevant_field info 0))
                    then raise Term.Mismatch
                | _ -> raise Term.Mismatch);
                let #(ok, _, _) = compare engine st level arg other in
                if not (ok && engine.same st level left right) then
                  raise Term.Mismatch)
            = Unify_trials.Fits)
    | _ -> false
  in
  attempt left right || attempt right left

(* The image of a local lambda no longer names the binary operation
   in its body. Recover one such call before projecting the pair would
   discard the evidence for its other field. *)
let paired_trial compare (engine : Unify_spines.engine) st level left right =
  let attempt field a b =
    match (a, b) with
    | ( Term.VCall
          ( op,
            [
              Term.EApp { operand_raw = Term.VFlex (m, _) };
              Term.EApp { operand_raw = Term.VFlex (n, _) };
            ],
            Term.VCon (c, [ _; _ ]) ),
        Term.VCall (alias, Term.EApp arg :: args, Term.VCon (d, [ _; _ ])) )
      when op <> alias && op >= 0 && c = d && c >= 0
           && c < Term.global_count st
           && st.call_inference = Term.Lossy
           && st.faces.path < 0 && st.operand_capture = None
           && (not (Eval.rewriting_active st))
           && (not (Term.meta_solved st m || Term.meta_solved st n))
           &&
           let data = (Term.constructor_info st c).datatype in
           Term.eta_record st data
           &&
           match field with
           | None -> true
           | Some id ->
               let info = Term.datatype_info st data in
               info.defined
               && Array.length info.projections = 2
               && info.projections.(0) = id
               && not (Term.irrelevant_field info 0) -> (
        match call_body st alias args with
        | This
            (env, Term.Lam (_, (Term.App (Term.App (Term.Def f, _), _) as body)))
          when f = op ->
            Unify_trials.trial ~commit:true st (fun () ->
                match Eval.eval st (arg :: env) body with
                | Term.VCall (id, _, _) as recovered when id = op ->
                    let #(ok, _, _) = compare engine st level a recovered in
                    if
                      not
                        (ok
                        && (field = None || engine.same st level a b)
                        && engine.same st level left right)
                    then raise Term.Mismatch
                | _ -> raise Term.Mismatch)
            = Unify_trials.Fits
        | _ -> false)
    | _ -> false
  in
  (* Different relation heads may already have exposed the first
     projections. Check both receivers as well as the original equation. *)
  match (left, right) with
  | Term.VCall (i, Term.EApp x :: _, _), Term.VCall (j, Term.EApp y :: _, _)
    when i = j && i >= 0 && st.Term.call_inference = Term.Lossy ->
      let a = x.operand_raw and b = y.operand_raw in
      attempt (Some i) a b || attempt (Some i) b a
  | _ -> attempt None left right || attempt None right left

let waits_on_join st = Unify_level_order.waits_on_join same_arguments st

(* The first field is already available on both sides. Comparing
   the pairs first can force an unrelated proof that the selector
   discards. Continue with ordinary conversion of the images. *)
let projects_product st left right =
  let exposed cell image =
    match cell.Term.operand_raw with
    | Term.VCall (_, _, field) -> field == image
    | field -> field == image
  in
  let selected (st : Term.t) x y l r xs ys =
    exposed x l && exposed y r
    &&
    match (l, r, xs, ys) with
    | ( Term.VDef (a, _ :: _),
        Term.VDef (b, _ :: _),
        [ Term.EApp _ ],
        [ Term.EApp _ ] ) ->
        a = b && a >= 0
        && a < st.scope.completed_globals
        && Term.eta_record st a
    | ( Term.VCon (a, [ _; _ ]),
        Term.VCon (b, [ _; _ ]),
        [ Term.EApp _; Term.EApp _ ],
        [ Term.EApp _; Term.EApp _ ] ) ->
        a = b && a >= 0 && a < st.scope.completed_globals
    | _ -> false
  in
  match (left, right) with
  | ( Term.VCall
        ( i,
          Term.EApp { operand_raw = Term.VCall (m, _, Term.VCon (p, [ _; x ])) }
          :: xs,
          l ),
      Term.VCall
        ( j,
          Term.EApp { operand_raw = Term.VCall (n, _, Term.VCon (q, [ _; y ])) }
          :: ys,
          r ) )
    when i = j && i >= 0 && m <> n && p = q && p >= 0
         && st.Term.call_inference = Term.Lossy
         && st.faces.path < 0 && st.operand_capture = None
         && (not (Eval.rewriting_active st))
         && i < st.scope.completed_globals
         && m >= 0
         && m < st.scope.completed_globals
         && n >= 0
         && n < st.scope.completed_globals
         && p < st.scope.completed_globals
         && Eval.can_reuse_opening st ->
      selected st x y l r xs ys
  | _ -> false

let compare compare_calls (engine : Unify_spines.engine) st level left right :
    #(bool * Term.value * Term.value) =
  let expand v w =
    match (v, w) with
    | ( Term.VCall
          ( f,
            Term.EApp b :: Term.EApp a :: (_ :: _ as prefix),
            Term.VCon (p, [ _; _ ]) ),
        Term.VCall
          ( g,
            Term.EApp { operand_raw = Term.VFlex (n, _) }
            :: Term.EApp { operand_raw = Term.VFlex (m, _) }
            :: _,
            Term.VCon (q, [ _; _ ]) ) )
      when f <> g && f >= 0 && g >= 0 && p = q && p >= 0
           && f < st.Term.scope.completed_globals
           && g < st.scope.completed_globals
           && st.call_inference = Term.Lossy
           && st.faces.path < 0 && st.operand_capture = None
           && (not
                 (Term.meta_solved st n || Term.meta_solved st m
                || Eval.rewriting_active st))
           && Term.eta_record st (Term.constructor_info st p).datatype -> (
        match Unify_projected_calls.relation st f prefix a b g with
        | This call -> This (call, w)
        | Null -> Null)
    | ( Term.VCall
          ( f,
            (Term.EApp { operand_raw = Term.VCall _ } :: Term.EApp _ :: _ as
             args),
            (Term.VCon (p, [ _; _ ]) as image) ),
        Term.VCall (g, Term.EApp arg :: _, other) )
      when f <> g && f >= 0 && g >= 0 && p >= 0
           && (match (other, arg.operand_raw) with
              | Term.VCon (q, _), Term.VFlex (m, _) ->
                  p = q && not (Term.meta_solved st m)
              | Term.VFlex (m, _), Term.VCon _ -> not (Term.meta_solved st m)
              | _ -> false)
           && f < st.Term.scope.completed_globals
           && g < st.scope.completed_globals
           && st.call_inference = Term.Lossy
           && st.faces.path < 0 && st.operand_capture = None
           && (not (Eval.rewriting_active st))
           && Term.eta_record st (Term.constructor_info st p).datatype -> (
        match Unify_projected_calls.pair_alias st f args image g with
        | This call -> This (call, w)
        | Null -> Null)
    | Term.VCall (f, [ Term.EApp b; Term.EApp a ], _), Term.VCall (g, _, _)
      when f <> g && f >= 0
           && f < Term.global_count st
           && g >= 0
           && g < Term.global_count st
           && st.Term.call_inference = Term.Lossy
           && st.faces.path < 0 && st.operand_capture = None
           && not (Eval.rewriting_active st) ->
        relation_call st f a b w
    | _ -> Unify_projected_calls.selected_family st v w
  in
  let trial a b =
    let #(ok, _, _) = compare_calls engine st level a b in
    #(ok, left, right)
  in
  let notation = Unify_projected_calls.paired_notation engine st level in
  if projects_product st left right then #(false, left, right)
  else if notation left right || notation right left then #(true, left, right)
  else
    match expand left right with
    | This (x, y) -> trial x y
    | Null -> (
        match expand right left with
        | This (y, x) -> trial x y
        | Null ->
            if
              projected_trial compare_calls engine st level left right
              || paired_trial compare_calls engine st level left right
            then #(true, left, right)
            else
              let #(equal, x, y) = compare_calls engine st level left right in
              if
                (not equal)
                && (((x != left || y != right) && waits_on_join st x y)
                   || Unify_level_order.pending_parameters st level x y)
              then (
                engine.postpone st Unify_spines.Solve level left right;
                #(true, left, right))
              else if
                (not equal)
                && (x != left || y != right)
                && Unify_level_order.compare_section_pair same_arguments engine
                     st level left right x y
              then #(true, left, right)
              else #(equal, x, y))

(* Limit the extra inspection to functions that construct several fields.
   Stop on any split, unknown head, or long telescope. *)
let record_builder st id =
  let rec constructor room supplied = function
    | Term.App (f, _) when room > 0 -> constructor (room - 1) (supplied + 1) f
    | Term.Con c when c >= 0 && c < st.Term.scope.completed_globals -> (
        match (Term.global st c).definition with
        | Term.Constructor info ->
            info.fields >= 2 && supplied >= info.fields
            && Term.eta_record st info.datatype
        | _ -> false)
    | _ -> false
  in
  let rec body room = function
    | (Term.Bind t | Term.Bound (_, t)) when room > 0 -> body (room - 1) t
    | Term.Body t -> constructor room 0 t
    | _ -> false
  in
  match (Term.global st id).definition with
  | Term.Function { tree = Some t; _ } -> body 64 t
  | _ -> false

(* A completed map can duplicate its arguments throughout the spine of
   an opaque elimination. Inspect the original arguments when both
   calls are stuck on the same previously checked declaration. *)
let inspect_images st id left right =
  match (left, right) with
  | (Term.VPending _ | Term.VCon _), (Term.VPending _ | Term.VCon _) ->
      record_builder st id
  | Term.VBlocked (i, _ :: _, x), Term.VBlocked (j, _ :: _, y) ->
      i = j && i >= 0
      && i < st.Term.scope.completed_globals
      && x = y && Term.is_undefined x
      && Term.undefined_function x < st.scope.completed_globals
      && (not st.scope.reading_endpoint)
      (* A solve rules out reusing the openings, but both images still
         block on the same completed definition. Inspect fresh arguments. *)
      && (Eval.can_reuse_opening st || Unify_bodies.can_compare_copies st)
  | _ -> false

(* A module parameter may be repeated across several fields of a record
   or along a stuck elimination. For long applications in lossy mode,
   inspect every original argument before trying the inferred inputs.
   A mismatch or a request to solve leaves the normal trial in charge. *)
let inspect_lossy st id xs left right =
  st.Term.call_inference = Term.Lossy
  && (not st.scope.reading_endpoint)
  && st.scope.flexible_scrutinee = Null
  && Eval.can_reuse_opening st
  && List.compare_length_with xs 3 > 0
  && (not (Term.global st id).sealed)
  &&
  match (left, right) with
  | Term.VCon (i, _), Term.VCon (j, _)
  | Term.VDef (i, _ :: _), Term.VDef (j, _ :: _) ->
      i = j && i >= 0 && i < st.scope.completed_globals
  | Term.VBlocked (i, _ :: _, x), Term.VBlocked (j, _ :: _, y) ->
      i = j && i >= 0
      && i < st.scope.completed_globals
      && x = Term.rigid && y = x
  | _ -> false

(* After a solve the conversion can no longer reuse earlier openings.
   A deferred call with a large telescope may duplicate the same input
   throughout its image. Compare the original arguments in the bounded
   inspector before demanding either image. *)
let deferred_copies st id xs ys x y =
  match (x, y) with
  | Term.VPending a, Term.VPending b ->
      a.callee = id && b.callee = id && a.arguments == xs && b.arguments == ys
      && Unify_bodies.can_compare_copies st
      && List.compare_length_with xs 5 >= 0
      && List.compare_length_with xs 32 <= 0
      && List.compare_length_with ys 32 <= 0
  | _ -> false

(* A record builder may duplicate its parameters in every field. Inspect
   the arguments of a completed call once before forcing either image.
   A mismatch says nothing about a non-injective function. A request to
   replay solving also falls back to the images, never to argument solving. *)
let inspected_call (engine : Unify_spines.engine) st (mode @ local) level left
    right =
  match (mode, left, right) with
  | Unify_spines.Solve, Term.VCall (i, xs, x), Term.VCall (j, ys, y)
    when i = j && i >= 0
         && i < st.Term.scope.completed_globals
         && st.faces.path < 0 && st.retain_calls && st.operand_capture = None
         && (not (Eval.rewriting_active st))
         && ((Unify_bodies.can_project st && inspect_images st i x y)
            || deferred_copies st i xs ys x y
            || inspect_lossy st i xs x y) -> (
      Term.tick st;
      let depth = st.depth in
      Term.enter st;
      (* Only a replay-free inspection can discharge this comparison.
         Replay or a long probe returns to the ordinary solving walk. *)
      let read = Unify_spines.inspect_with ~stop_on_replay:true st in
      let equal =
        try engine.compare_partial_spine st read level xs ys
        with Unify_spines.Replay_required -> false
      in
      st.depth <- depth;
      equal
      && match read with Inspect { replay = false; _ } -> true | _ -> false)
  | _ -> false

(* Both images have already exposed the same stuck function. A completed
   map may duplicate an argument throughout the two stuck spines. Compare
   its original arguments first, sharing the enclosing replay request. *)
let blocked_call (engine : Unify_spines.engine) st (mode @ local) level id left
    right =
  match (mode, left, right) with
  | ( (Unify_spines.Solve | Inspect _),
      Term.VCall (i, (_ :: _ as xs), Term.VPending a),
      Term.VCall (j, (_ :: _ as ys), Term.VPending b) )
    when i = j && a.callee = i && b.callee = j && i >= 0
         && i < st.Term.scope.completed_globals
         && id >= 0
         && id < st.scope.completed_globals
         && st.faces.path < 0 && st.retain_calls
         && Unify_bodies.can_project st
         && (not st.scope.reading_endpoint)
         && Eval.can_reuse_opening st -> (
      Term.tick st;
      let read =
        match mode with Inspect _ -> mode | _ -> Unify_spines.inspect st
      in
      engine.compare_partial_spine st read level xs ys
      &&
      match (mode, read) with
      | Inspect _, _ | _, Inspect { replay = false; _ } -> true
      | _ -> false)
  | _ -> false

(* A checked nullary call can be the entire solution of a fresh
   pattern. It cannot refer to the newer meta or to a local variable.
   Keep the name of a wide record as instance search does, so a second
   use does not compare separate copies of every method. *)
let assign_record st level meta spine original forced =
  match (original, forced) with
  | Term.VCall (id, [], _), Term.VCon (constructor, fields)
    when st.Term.call_inference = Term.Unique
         && st.retain_calls && st.faces.path < 0 && st.operand_capture = None
         && (not st.scope.reading_line)
         && (not st.scope.reading_endpoint)
         && id >= 0
         && id < st.scope.completed_globals
         && Term.meta_birth st meta >= st.scope.completed_metas
         && (not (Term.meta_frozen st meta || Term.meta_solved st meta))
         && (not (Eval.rewriting_active st || (Term.global st id).sealed))
         && List.compare_length_with fields 8 > 0
         && Term.eta_record st (Term.constructor_info st constructor).datatype
         && level <= 32
         && Rename.full_context level spine ->
      Term.tick st;
      Unify_metavariables.install st meta level (Term.Def id)
  | _ -> false

(* Prefix projections may keep the defining call around their value. *)
let field_value st cell =
  match Eval.force_operand st cell with
  | Term.VCall (_, _, field) -> field
  | field -> field

(* A retained argument can be an eta expansion of one unknown record.
   Find a candidate in the first field, then require every projection
   to lead back to that same application, in declaration order. *)
let record_argument st constructor fields =
  let rec first fuel = function
    | _ when fuel = 0 -> Null
    | [ field ] -> (
        match field_value st field with
        | Term.VFlex (id, Term.EProj (0, _) :: spine)
          when not (Term.meta_solved st id) ->
            This (Term.VFlex (id, spine))
        | _ -> Null)
    | _ :: tail -> first (fuel - 1) tail
    | [] -> Null
  in
  match first 64 fields with
  | This (Term.VFlex (id, spine) as candidate) ->
      let start = st.Term.fuel in
      let rec record constructor fields path =
        let data = (Term.constructor_info st constructor).Term.datatype in
        let info = Term.datatype_info st data in
        (* A constructor stores the last field first. *)
        let rec check count = function
          | [] -> count = 0
          | _ when count <= 0 || start - st.fuel >= budget -> false
          | field :: rest ->
              Term.tick st;
              let index = count - 1 in
              let prefix =
                Term.EProj (index, info.projections.(index)) :: path
              in
              (match field_value st field with
              | Term.VFlex (other, actual) ->
                  other = id && same_arguments st actual prefix
              | Term.VCon (child, inner) -> record child inner prefix
              | _ -> false)
              && check index rest
        in
        info.defined && Term.eta_record st data
        && check (Array.length info.projections) fields
      in
      if record constructor fields spine then This candidate else Null
  | _ -> Null

let contract st value other =
  match (value, other) with
  | Term.VCon (constructor, fields), (Term.VRigid (_, []) | Term.VCon _) -> (
      match record_argument st constructor fields with
      | This arg -> arg
      | Null -> value)
  | _ -> value

(* Only a rollback-capable comparison may propose an assignment. *)
let[@inline] record_arguments st left right =
  if
    st.Term.call_inference = Term.Lossy
    && st.solution_trail <> None && st.operand_capture = None
    && not (Eval.rewriting_active st)
  then #(contract st left right, contract st right left)
  else #(left, right)
