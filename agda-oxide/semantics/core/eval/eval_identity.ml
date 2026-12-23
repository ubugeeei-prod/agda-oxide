module Index = Eval_identity_index
module Interval = Eval_interval
module Limits = Eval_limits
module Operands = Eval_operands
module Build = Operands.Build

(* The family and its reflexivity constructor share the telescope
   (ℓ : Level) (A : Set ℓ) (x : A). Kan operations reuse that level.
   Check relevance at each binder before entering its scope. *)
let identity_family st data con =
  let relevant (b : Term.binder) = not (b.Term.erased || b.irrelevant) in
  let point = function
    | Term.Pi (x, Term.Var 0, body) when relevant x -> This body
    | _ -> Null
  in
  let carrier = function
    | Term.Pi (a, Term.Sort (Term.Universe (Term.Var 0)), body) when relevant a
      ->
        point body
    | _ -> Null
  in
  let[@inline always] parameters = function
    | Term.Pi (level, Term.Def id, body)
      when id = Term.level_type && relevant level ->
        carrier body
    | _ -> Null
  in
  (* Id ℓ A x takes one more endpoint (y : A) and returns Set ℓ. *)
  let family_type ty =
    match parameters ty with
    | This (Term.Pi (y, Term.Var 1, Term.Sort (Term.Universe (Term.Var 3)))) ->
        relevant y
    | _ -> false
  in
  (* refl has no fields. Its result must be exactly Id ℓ A x x. *)
  let reflexivity_type ty =
    match parameters ty with
    | Null -> false
    | This result -> (
        match Term.spine4 result with
        | Term.Applied4
            (Term.Def id, Term.Var 2, Term.Var 1, Term.Var 0, Term.Var 0) ->
            id = data
        | _ -> false)
  in
  let constructor = (Term.global st con).Term.type_ in
  let family = (Term.global st data).Term.type_ in
  family_type family && reflexivity_type constructor

(* Empty compositions disappear on concrete point constructors whose
   only fields are natural literals. Retain a neutral application for
   other targets until full composition on datatypes is available. *)
let closed_point (engine : Operands.engine) st v =
  match engine.force st v with
  | Term.VCon (id, fields) ->
      let info = Term.constructor_info st id in
      let ty = Term.datatype_info st info.Term.datatype in
      (not
         ((Term.global st id).Term.sealed
        || (Term.global st info.datatype).Term.sealed))
      && ty.Term.defined && (not ty.record) && ty.indices = 0
      && ty.parameters = 0
      && List.compare_length_with fields info.fields = 0
      && List.for_all
           (fun f ->
             let f = Operands.force_operand st f in
             match engine.force st f with
             | Term.VLit (Term.Nat _ | Term.Wide_nat _) -> true
             | _ -> false)
           fields
  | _ -> false

(* A function that splits on a proof of [Id A x y], stuck on [proof]. [rest]
   are its earlier arguments, newest first, and [args] the later ones. *)
type elimination = {
  engine : Operands.engine;
  st : Term.t;
  names : Term.kan_names;
  fn : int;
  reflexivity : int;
  split : Index.split;
  x : Term.value;
  rest : Term.operand list;
  args : Term.value list;
}

(* The universe level of [P x], for the family [P] among the parameters. *)
let motive_level e parameters =
  let engine = e.engine and st = e.st in
  let rec target type_ = function
    | [] -> (
        match engine.force st type_ with
        | Term.VPi (_, Term.VPi (_, _, c), _)
          when not (Term.free_in 0 c.Term.body) -> (
            match engine.force st (engine.instantiate st c e.x) with
            | Term.VSort (Term.VUniverse l) -> This l
            | _ -> Null)
        | _ -> Null)
    | a :: more -> (
        let a = Operands.force_operand st a in
        Term.tick st;
        match engine.force st type_ with
        | Term.VPi (_, _, c) -> target (engine.instantiate st c a) more
        | _ -> Null)
  in
  target (Term.global st e.fn).Term.type_value (List.rev parameters)

(* The eliminator [P x → P y] is a transport of its argument in the fixed
   starting fiber, then along the index. *)
let eliminate_transport e (index : Index.index) motive parameters arg rest =
  let engine = e.engine and st = e.st in
  let motive = Operands.force_operand st motive in
  match motive_level e parameters with
  | Null -> Null
  | This l ->
      let zero = Term.VDef (e.names.Term.endpoints.zero, []) in
      let const v =
        Term.VLam
          ( Term.explicit "i",
            { Term.env = [ { Term.operand_raw = v } ]; Term.body = Term.Var 1 }
          )
      in
      let line =
        Term.VLam
          ( Term.explicit "i",
            {
              Term.env =
                [
                  { Term.operand_raw = motive };
                  { Term.operand_raw = index.line };
                ];
              Term.body =
                Term.App (Term.Var 1, Term.App (Term.Var 2, Term.Var 0));
            } )
      in
      let move line v =
        engine.apply_global st st.Term.faces.transport
          [ const l; line; zero; v ]
      in
      let value = move line (move (const (engine.apply st motive e.x)) arg) in
      (* Here P x and P y coincide. On a concrete ordinary
         datatype transport in the fixed type is the identity, and
         its empty composites compute field by field. *)
      if index.depth = 0 || closed_point engine st value then
        This (engine.apply_all st value rest)
      else Null

(* Whether [codomain] is the path type from x to y in the carrier [a]. *)
let paths_in_carrier e a codomain =
  let engine = e.engine and st = e.st and slot = e.split.slot in
  match Operands.observed st codomain with
  | Term.VDef
      ( p,
        [
          Term.EApp { Term.operand_raw = Term.VRigid (r, []) };
          Term.EApp { Term.operand_raw = Term.VRigid (l, []) };
          Term.EApp family;
          _;
        ] )
    when p = st.Term.faces.path && l = slot - 2 && r = slot - 1 -> (
      let family = Operands.force_operand st family in
      match
        engine.force st (engine.apply st family (Term.VRigid (slot + 1, [])))
      with
      | Term.VRigid (v, []) -> v = a
      | _ -> false)
  | _ -> false

(* The conversion [Id A x y → x ≡ y] reads the index itself, provided that it
   sends reflexivity to the constant path. *)
let eliminate_path e a (index : Index.index) =
  let engine = e.engine and st = e.st in
  match e.rest with
  | _ :: _ :: _ :: parameters when paths_in_carrier e a e.split.result ->
      let start =
        engine.apply_global st e.fn
          (Operands.rev_values st parameters
             [ e.x; e.x; Term.VCon (e.reflexivity, []) ])
      in
      let fresh =
        max
          (Limits.rigid_bound engine st start)
          (Limits.rigid_bound engine st e.x)
      in
      let at_fresh = engine.apply st start (Term.VRigid (fresh, [])) in
      if Index.same_endpoint engine st at_fresh e.x then
        This (engine.apply_all st (index.make (`Correct index.line)) e.args)
      else Null
  | _ -> Null

let eliminate_index e a (index : Index.index) =
  match (e.split.codomain, e.split.branch, e.rest, e.args) with
  | ( Term.Pi
        (_, Term.App (Term.Var 3, Term.Var 2), Term.App (Term.Var 4, Term.Var 2)),
      Term.Bind (Term.Body (Term.Var 0)),
      _ :: _ :: _ :: motive :: parameters,
      arg :: rest ) ->
      eliminate_transport e index motive parameters arg rest
  | Term.App (Term.App (_, Term.Var 2), Term.Var 1), _, _, _
    when index.depth = 0 && a = e.split.slot - 3 ->
      eliminate_path e a index
  | _ -> Null

(* The identity eliminator at Set takes a value from the starting type to
   the final type. Its trX clause transports the argument in the fixed
   starting fiber, then transports the result along the corrected index. *)
let eliminate_type_index e (index : Index.index) =
  let engine = e.engine and st = e.st and slot = e.split.slot in
  match
    ( e.split.branch,
      e.split.codomain,
      e.split.result,
      engine.force st index.carrier )
  with
  | ( Term.Bind (Term.Body (Term.Var 0)),
      Term.Pi (_, Term.Var 2, Term.Var 2),
      Term.VPi (binder, Term.VRigid (from, []), body),
      Term.VSort (Term.VUniverse level) )
    when from = slot - 2
         && (not (binder.Term.erased || binder.irrelevant))
         &&
         match
           engine.force st
             (engine.instantiate st body (Term.VRigid (slot + 1, [])))
         with
         | Term.VRigid (into, []) -> into = slot - 1
         | _ -> false ->
      let b = Build.create () in
      let level = Build.capture b level in
      let source = Build.capture b e.x and index = Build.capture b index.line in
      let const value = Build.lambda "i" (fun _ -> value) in
      let move line value =
        Build.applied
          (Build.global st.Term.faces.transport)
          [ const level; line; Build.global e.names.Term.endpoints.zero; value ]
      in
      let term = (move index (move (const source) (fun _ -> Term.Var 0))) 1 in
      let cast =
        Term.VLam (binder, { Term.env = Build.environment b; body = term })
      in
      This (engine.apply_all st cast e.args)
  | _ -> Null

(* Run a function that splits on an identity proof whose two endpoints
   agree, although the proof itself is a stuck transport. *)
let split_index_transport (engine : Operands.engine) st fn data slot env args =
  let info = Term.datatype_info st data in
  match
    ( (Term.global st st.Term.faces.transport).Term.definition,
      env,
      info.Term.constructors )
  with
  | ( Term.Primitive (Term.Kan (Term.Transport, names)),
      proof :: y :: x :: _,
      [| reflexivity |] )
    when (not
            ((Term.global st data).Term.sealed
           || (Term.global st reflexivity).Term.sealed))
         && (not (Operands.rewriting_active st))
         && info.defined && (not info.record) && info.indices = 1
         && info.parameters = 3
         && identity_family st data reflexivity
         && Interval.path_transport_ready st names -> (
      let proof = Operands.force_operand st proof in
      let y = Operands.force_operand st y in
      let x = Operands.force_operand st x in
      match Index.identity_split engine st data fn with
      | Some split
        when split.slot = slot
             && split.start = slot - 2
             && Index.same_endpoint engine st x y -> (
          let e =
            { engine; st; names; fn; reflexivity; split; x; rest = env; args }
          in
          match
            ( split.carrier,
              Index.identity_index engine st names data reflexivity x proof )
          with
          | `Term a, Some index -> eliminate_index e a index
          | `Type, Some ({ depth = 0; _ } as index) ->
              eliminate_type_index e index
          | _ -> Null)
      | _ -> Null)
  | _ -> Null
