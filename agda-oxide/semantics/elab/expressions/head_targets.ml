(* A datatype of the shape of propositional equality: two indices and one
   constructor. *)
let is_equality e id =
  match Session.datatype_of e id with
  | Some
      { record = false; defined = true; indices = 2; constructors = [| _ |]; _ }
    ->
      true
  | _ -> false

(* The premises and the result of a mapped equation such as
   [R x y → S (f x) (f y)], after [hidden] hidden binders: how many premises
   there are, the relations of the first and the last, and the result. *)
let rec mapped_equation hidden body =
  match body with
  | Term.Pi ({ visibility = Term.Implicit; _ }, _, body) when hidden > 0 ->
      mapped_equation (hidden - 1) body
  | Term.Pi
      ( { visibility = Term.Explicit; _ },
        Term.App (Term.App (input, Term.Var 1), Term.Var 0),
        (Term.App
           ( Term.App (_, Term.App (Term.Var 3, Term.Var 2)),
             Term.App (Term.Var 3, Term.Var 1) ) as result) )
    when hidden = 0 ->
      Some (1, input, input, result)
  | Term.Pi
      ( { visibility = Term.Explicit; _ },
        Term.App (Term.App (left, Term.Var 3), Term.Var 2),
        Term.Pi
          ( { visibility = Term.Explicit; _ },
            Term.App (Term.App (right, Term.Var 2), Term.Var 1),
            (Term.App
               ( Term.App
                   (_, Term.App (Term.App (Term.Var 6, Term.Var 5), Term.Var 3)),
                 Term.App (Term.App (Term.Var 6, Term.Var 4), Term.Var 2) ) as
             result) ) )
    when hidden = 0 ->
      Some (2, left, right, result)
  | _ -> None

(* The variable that is the codomain of a map with [arity] inputs, in the
   environment of its type. *)
let output_carrier arity domain =
  match (arity, domain) with
  | 1, Term.VPi (_, _, { body = Term.Var i; env }) when i >= 1 ->
      Some (env, i - 1)
  | 2, Term.VPi (_, _, { body = Term.Pi (_, _, Term.Var i); env }) when i >= 2
    ->
      Some (env, i - 2)
  | _ -> None

(* When the premises, the result and the target all are one equality, the
   target's carrier is the map's codomain. *)
let compare_carrier (e : Session.state) (ctx : Context.t) expected domain
    (arity, first, second, result) =
  let applies id relation =
    match Term.spine_view [] relation with
    | Term.Def other, _ -> other = id
    | _ -> false
  in
  match (output_carrier arity domain, result) with
  | Some (env, index), Term.App (Term.App (Term.App (head, _), _), _) -> (
      match Term.spine_view [] head with
      | Term.Def id, _ when id >= 0 && applies id first && applies id second
        -> (
          match Eval.force e.core expected with
          | Term.VDef (target, _ :: _ :: Term.EApp output :: _)
            when id = target && is_equality e id ->
              let actual = Eval.eval e.core env (Term.Var index) in
              Unify.try_equate e.core ctx.level actual
                (Eval.force_operand e.core output)
          | _ -> false)
      | _ -> false)
  | _ -> false

(* A curried map takes one or two independent inputs. The result
   equality determines its carrier before an overloaded constructor or
   a section is chosen. Its endpoints then constrain the proofs. *)
let mapped_endpoints (e : Session.state) (ctx : Context.t) expected
    (argument : Operators.argument) domain (closure : Term.closure)
    (rest : Operators.argument list) =
  let mapped hidden =
    match mapped_equation hidden closure.body with
    | Some equation -> compare_carrier e ctx expected domain equation
    | None -> false
  in
  e.core.call_inference = Term.Lossy
  && e.core.faces.path < 0
  && e.core.operand_capture = None
  && (not (Eval.rewriting_active e.core))
  &&
  match rest with
  | [ { arg_visibility = Term.Explicit; _ } ]
    when Head_operands.operand_kind e ctx argument.arg_tree = `Section ->
      mapped 2
  | [
   { arg_visibility = Term.Explicit; _ }; { arg_visibility = Term.Explicit; _ };
  ] -> (
      match argument.arg_tree with
      | Mixfix.Leaf { form = Parse.Ident; _ } -> mapped 4
      | _ -> false)
  | _ -> false

(* The body of [{x y : A} → P → x ≡ y], where the equality is the head of
   [expected]. *)
let proves_equality (e : Session.state) expected = function
  | Term.Pi
      ( { visibility = Term.Implicit; _ },
        _,
        Term.Pi
          ( { visibility = Term.Implicit; _ },
            _,
            Term.Pi
              ( { visibility = Term.Explicit; _ },
                _,
                Term.App (Term.App (head, Term.Var 2), Term.Var 1) ) ) ) -> (
      match (Term.spine_view [] head, Eval.force e.core expected) with
      | (Term.Def id, _), Term.VDef (target, _) ->
          id = target && id >= 0 && is_equality e id
      | _ -> false)
  | _ -> false

(* A cancellation law can hide both endpoints behind a family
   applied to a map. Inspect only a saturated, unsplit definition. *)
let unfolds_to_equality (e : Session.state) expected = function
  | Term.Pi
      ( { visibility = Term.Implicit; _ },
        _,
        (Term.App (_, Term.App (_, Term.Var 0)) as call) ) -> (
      let rec inspect args tree =
        match (args, tree) with
        | _ :: rest, Term.Bind tree -> inspect rest tree
        | [], Term.Body body -> proves_equality e expected body
        | _ -> false
      in
      match Term.spine_view [] call with
      | Term.Def id, args when id >= 0 -> (
          match (Term.global e.core id).definition with
          | Term.Function { tree = Some tree; _ } -> inspect args tree
          | _ -> false)
      | _ -> false)
  | _ -> false

(* For [join A B refl], compare the two hidden endpoints with the
   target before reflexivity compares their images. The explicit
   parameters determine the domain of each endpoint. *)
let endpoint_proof (e : Session.state) expected (closure : Term.closure)
    (rest : Operators.argument list) =
  e.core.call_inference = Term.Lossy
  && e.core.faces.path < 0
  &&
  match (rest, closure.body) with
  | ( [
        {
          arg_visibility = Term.Explicit;
          arg_tree = Mixfix.Leaf { form = Parse.Ident; _ };
          _;
        };
      ],
      body ) ->
      proves_equality e expected body || unfolds_to_equality e expected body
  | ( [
        { arg_visibility = Term.Explicit; _ };
        {
          arg_visibility = Term.Explicit;
          arg_tree = Mixfix.Leaf { form = Parse.Ident; _ };
          _;
        };
      ],
      Term.Pi ({ visibility = Term.Explicit; _ }, _, body) ) ->
      proves_equality e expected body
  | _ -> false

(* For [forward e (refl _)] the target can determine both endpoints
   before reflexivity identifies their images. Require the record to
   carry the input and result as its last two parameters. *)
let pending_endpoint = function
  | Mixfix.Leaf
      {
        Parse.form =
          Parse.Paren
            { form = Parse.Raw_app [ _; { form = Parse.Underscore; _ } ]; _ };
        _;
      }
  | Mixfix.Apply (_, [ Mixfix.Leaf { form = Parse.Underscore; _ } ]) ->
      true
  | _ -> false

(* In [cong (a ,_) $ ext λ x → ...], checking the section can fix
   the family of the two functions. Compare the result before entering
   the proof lambda, but only after the map's result is independent. *)
let section_proof (e : Session.state) ctx expected operands argument =
  let lambda = function
    | Mixfix.Leaf atom -> Head_operands.written_function atom
    | _ -> false
  in
  match (operands, argument.Operators.arg_tree) with
  | ( Head_plan.Waiting
        ( {
            Operators.arg_tree = Mixfix.Apply (_, [ section ]);
            arg_checker = None;
            arg_binders = [];
            _;
          },
          Term.VPi _,
          Unrestricted )
      :: _,
      Mixfix.Apply (_, args) )
    when e.core.operand_capture = None
         && (not (Eval.rewriting_active e.core))
         && List.exists lambda args
         && Head_operands.operand_kind e ctx section = `Section -> (
      match Eval.force e.core expected with
      | Term.VRigid (_, Term.EApp _ :: Term.EApp _ :: Term.EApp _ :: _) -> true
      | _ -> false)
  | _ -> false

let proof (e : Session.state) ctx expected operands argument =
  match operands with
  | Head_plan.Waiting (_, Term.VPi _, Unrestricted) :: _ ->
      e.core.call_inference = Term.Lossy
      && Head_operands.clausal_operand argument.Operators.arg_tree
      && Option.is_some (Session.path_type e expected)
      || Head_macros.proof_operand e ctx argument
         && Head_macros.indexed_proof e expected
      || section_proof e ctx expected operands argument
  | _ -> false

let projection_target (e : Session.state) (ctx : Context.t) operands result
    expected =
  match operands with
  | Head_plan.Waiting (proof, _, Unrestricted) :: earlier
    when section_proof e ctx expected earlier proof -> (
      match Eval.force e.core result with
      | Term.VFlex _ ->
          ignore (Unify.try_equate e.core ctx.level result expected)
      | _ -> ())
  | Head_plan.Waiting (proof, input, Unrestricted)
    :: Head_plan.Waiting (_, record, Unrestricted)
    :: _
    when pending_endpoint proof.arg_tree -> (
      match (Eval.force e.core result, Eval.force e.core record) with
      | Term.VFlex _, Term.VDef (id, Term.EApp output :: Term.EApp domain :: _)
        when id <> Term.erased -> (
          match (Session.datatype_of e id, Eval.force e.core expected) with
          | ( Some { Term.record = true; _ },
              ( Term.VRigid (_, Term.EApp _ :: Term.EApp _ :: _)
              | Term.VDef (_, Term.EApp _ :: Term.EApp _ :: _) ) )
            when Unify.convertible e.core ctx.level result
                   (Eval.force_operand e.core output)
                 && Unify.convertible e.core ctx.level input
                      (Eval.force_operand e.core domain) ->
              ignore (Unify.try_equate e.core ctx.level result expected)
          | _ -> ())
      | _ -> ())
  | _ -> ()

(* In [make f _ section retraction] checking the forward map without
   its codomain can specialize a field at fresh implicit arguments.
   Compare the record first only if none of the four operands occurs
   in the result. The ordinary application still checks both maps,
   both laws and the full result. *)
let inverse_target (e : Session.state) (ctx : Context.t) expected type_
    arguments =
  let visible (b : Term.binder) =
    b.visibility = Term.Explicit && not (b.erased || b.irrelevant)
  in
  let written (a : Operators.argument) =
    a.arg_visibility = Term.Explicit
    && a.arg_checker = None && a.arg_name = None && a.arg_binders = []
  in
  match (arguments, type_) with
  | ( [
        forward;
        ({ Operators.arg_tree = Mixfix.Leaf { form = Parse.Underscore; _ }; _ }
         as inverse);
        section;
        retraction;
      ],
      Term.VPi
        ( f,
          Term.VPi (input, _, _),
          {
            Term.env;
            body =
              Term.Pi
                ( g,
                  Term.Pi (output, _, _),
                  Term.Pi (s, left, Term.Pi (r, right, result)) );
          } ) )
    when visible f && visible g && visible input && visible output && visible s
         && visible r && written forward && written inverse && written section
         && written retraction
         && Head_order.has_lambda forward
         && e.core.operand_capture = None
         && not (Eval.rewriting_active e.core) -> (
      let budget = ref 512 in
      let reads mask term =
        let bits = Term.term_reads budget 0 term in
        bits >= 0 && bits land mask = mask
      in
      if
        Term.term_reads budget 0 result land 15 = 0
        && reads 3 left && reads 6 right
      then
        let dummy = { Term.operand_raw = Term.VDef (Term.erased, []) } in
        let actual =
          Eval.eval e.core (dummy :: dummy :: dummy :: dummy :: env) result
        in
        match (Eval.force e.core actual, Eval.force e.core expected) with
        | Term.VDef (id, _ :: _ :: _), Term.VDef (other, _)
          when id >= 0 && id = other && Term.eta_record e.core id ->
            ignore (Unify.try_equate e.core ctx.level actual expected)
        | _ -> ())
  | _ -> ()

(* A projected method can index a pair that contains a large proof.
   Resolve just that instance before comparing the fields of the two
   endpoints. The caller still checks the entire relation. *)
let retry_index (e : Session.state) inferred expected =
  let st = e.core in
  if
    e.instance_obligations <> []
    && st.call_inference = Term.Lossy
    && st.faces.path < 0 && st.solution_trail = None
    && st.operand_capture = None
    && not (Eval.rewriting_active st)
  then
    let index = function
      | Term.VDef
          ( d,
            Term.EApp
              {
                operand_raw =
                  Term.VCall (_, Term.EApp arg :: _, Term.VCon (c, [ _; _ ]));
              }
            :: _ ) -> (
          match arg.operand_raw with
          | Term.VCall (f, _, value) -> This (d, c, f, value)
          | _ -> Null)
      | _ -> Null
    in
    match index inferred with
    | This (d, c, f, Term.VFlex (m, spine)) when not (Term.meta_solved st m)
      -> (
        match index expected with
        | This (d', c', g, _) when d = d' && c = c' && f = g ->
            ignore (Instances.resolve_projection e m spine)
        | _ -> ())
    | _ -> ()

(* A family checked under a lambda can leave its level waiting on a
   second, now solved level. Comparing the specialized function types
   first can copy this same equation throughout the result. Retry the
   original small queue before opening those functions. *)
let retry_section (e : Session.state) inferred expected =
  retry_index e inferred expected;
  let st = e.core in
  match (st.postponed, inferred, expected) with
  | ( (q :: _ as pending),
      Term.VCall (_, _, Term.VPi _),
      Term.VCall
        ( _,
          _ :: _
          :: Term.EApp
               {
                 operand_raw =
                   Term.VFlex
                     (m, Term.EApp { operand_raw = Term.VFlex (n, _) } :: _);
               }
          :: _,
          _ ) )
    when st.call_inference = Term.Lossy
         && st.faces.path < 0 && st.solution_trail = None
         && st.operand_capture = None
         && (not (q.guarded || Eval.rewriting_active st))
         && (not (Term.meta_solved st m || Term.meta_frozen st m))
         && Term.meta_solved st n && q.arguments = 1 -> (
      match (q.left, q.right) with
      | ( Term.VLevel (_, [ (Term.VFlex (i, _), a) ]),
          Term.VLevel (_, [ (Term.VFlex (j, _), b) ]) )
        when i = m && a = b && Term.meta_solved st j
             && List.compare_length_with pending 64 <= 0 ->
          Metas.retry_equations e
      | _ -> ())
  | _ -> ()

(* In [hom≡ $ p : f ≡ g] with [p : f .fst ≡ g .fst], the target determines
   the omitted records [f] and [g]. Checking [p] first would split both into
   fields, and comparing the fields that [p] does not mention can evaluate
   a large proof. Compare the result of the type family [family] with the
   target at a fresh argument. That argument is out of scope for every
   metavariable and for the target, so success holds for each argument and
   the result needs no second comparison. *)
let equal_records (e : Session.state) ctx family expected =
  let st = e.core in
  let level = ctx.Context.level in
  let variable level = Term.VRigid (level, []) in
  (* The whole outer context, and so not the fresh argument. Assigning at
     [level] then keeps the target's record as it is written. *)
  let unknown operand =
    match Eval.force_operand st operand with
    | Term.VFlex (_, spine) ->
        Rename.full_context level (Eval.observed_spine st spine)
    | _ -> false
  in
  let line carrier =
    Eval.apply st (Eval.force_operand st carrier) (variable (level + 1))
  in
  let record carrier =
    match Eval.force st (line carrier) with
    | Term.VDef (data, _) -> (
        match Session.datatype_of e data with
        | Some { record; eta; defined; _ } -> record && eta && defined
        | None -> false)
    | _ -> false
  in
  let path value =
    match Eval.force st value with
    | Term.VDef
        (id, [ Term.EApp y; Term.EApp x; Term.EApp carrier; Term.EApp sort ])
      when id = st.faces.path ->
        Some (sort, carrier, x, y)
    | _ -> None
  in
  match Eval.force st family with
  | Term.VLam (_, body) -> (
      let result = Eval.instantiate st body (variable level) in
      match (path result, path expected) with
      | Some (sort, carrier, f, g), Some (sort', carrier', f', g')
        when unknown f && unknown g && record carrier -> (
          let equate level a b =
            Unify.equate st level (Eval.force_operand st a)
              (Eval.force_operand st b)
          in
          match
            Unify.undo_on_error st (fun () ->
                equate (level + 1) sort sort';
                Unify.equate st (level + 2) (line carrier) (line carrier');
                equate level f f';
                equate level g g')
          with
          | () -> true
          | exception Term.Mismatch -> false)
      | _ -> false)
  | _ -> false
