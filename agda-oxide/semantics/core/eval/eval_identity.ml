module Build = Eval_operands.Build
module Constructor_tag = Eval_operands.Constructor_tag

let ( <@> ) = Eval_operands.( <@> )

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

(* Open the actual signature at fresh variables. Only the first split,
   with plain binders through the proof argument, is eligible. *)
let rec identity_split (engine : Eval_operands.engine) st data fn =
  let rec walk i tree ty =
    Term.tick st;
    match (tree, engine.force st ty) with
    | Term.Bind next, Term.VPi (b, domain, c)
      when not (b.Term.irrelevant || b.erased) -> (
        let result = engine.instantiate st c (Term.VRigid (i, [])) in
        match (next, Eval_operands.observed st (engine.force st domain)) with
        | ( Term.Split { slot; data = d; branches; _ },
            Term.VDef
              ( id,
                [
                  Term.EApp { Term.operand_raw = Term.VRigid (y, []) };
                  Term.EApp { Term.operand_raw = Term.VRigid (x, []) };
                  Term.EApp carrier;
                  Term.EApp l;
                ] ) )
          when i = slot && slot >= 3 && d = data && id = d && x + 1 = y -> (
            let carrier = Eval_operands.force_operand st carrier in
            let l = Eval_operands.force_operand st l in
            let carrier =
              match carrier with
              | Term.VRigid (a, []) when a < x -> (
                  match engine.force st l with
                  | Term.VRigid (v, []) when v < a -> Some (`Term a)
                  | Term.VLevel (_, []) -> Some (`Term a)
                  | _ -> None)
              | _ -> (
                  match engine.force st carrier with
                  | Term.VSort (Term.VUniverse _) -> Some `Type
                  | _ -> None)
            in
            match (carrier, Iarray.get branches 0) with
            | Some carrier, Some (0, body) ->
                Some
                  (slot, x, carrier, c.Term.body, engine.force st result, body)
            | _ -> None)
        | _ -> walk (i + 1) next result)
    | _ -> None
  in
  let root = Term.global st fn in
  match root.Term.definition with
  | Term.Function { Term.tree = Some tree; _ } when not root.sealed ->
      walk 0 tree root.type_value
  | _ -> None

(* At extent zero the constructor clause of trD corrects the varying
   index with two walls. Transport of an existing trX first slides its
   index along the incoming line. Keep each resulting empty composition
   in the count until the target of elimination is known. *)
and identity_line (engine : Eval_operands.engine) st (names : Term.kan_names)
    level carrier base kind =
  let b = Build.create () in
  let cap = Build.capture b in
  let l = cap level and a = cap carrier and x = cap base in
  let side v = Build.lambda ~irrelevant:true "o" (fun _ -> v) in
  let neg v = Build.global names.Term.negation <@> v in
  let bottom, walls =
    match kind with
    | `Correct y ->
        let y = cap y in
        ((fun _ -> x), fun j -> (x, y <@> j))
    | `Reverse p ->
        let p = cap p in
        ((fun i -> p <@> neg i), fun _ -> (x, x))
    | `Slide p ->
        let p = cap p in
        ((fun _ -> x), fun j -> (p <@> neg j, x))
    | `Combine (p, y) ->
        let p = cap p and y = cap y in
        ((fun i -> p <@> i), fun j -> (x, y <@> j))
  in
  let body =
    Build.lambda "i"
      (fun i ->
        let face =
          Build.applied (Build.global names.endpoints.max) [ neg i; i ]
        in
        let wall =
          Build.lambda "j" (fun j ->
              let u, v = walls j in
              Build.applied
                (Build.global st.Term.faces.union)
                [ l; neg i; i; side a; side u; side v ])
        in
        Build.applied
          (Build.global st.faces.hcomp)
          [ l; a; face; wall; bottom i ])
      0
  in
  engine.eval st (Build.environment b) body

(* Only admit closed point or type constants as endpoints. In particular,
   avoid comparing unrelated arguments of an arbitrary stuck application
   by record eta before inspecting its signature. *)
and same_endpoint (engine : Eval_operands.engine) st u v =
  match (engine.force st u, engine.force st v) with
  | Term.VCon (a, []), Term.VCon (b, []) | Term.VDef (a, []), Term.VDef (b, [])
    ->
      a = b
  | _ -> false

and identity_index (engine : Eval_operands.engine) st (names : Term.kan_names)
    data con endpoint proof =
  let same = same_endpoint engine st in
  let eq a x y value =
    match Eval_operands.observed st value with
    | Term.VDef
        ( d,
          [
            Term.EApp { Term.operand_raw = Term.VRigid (r, []) };
            Term.EApp { Term.operand_raw = Term.VRigid (l, []) };
            Term.EApp { Term.operand_raw = Term.VRigid (t, []) };
            _;
          ] ) ->
        d = data && a = t && l = x && r = y
    | _ -> false
  in
  let rec view fuel v =
    Term.tick st;
    if fuel = 0 then None
    else
      match engine.force st v with
      | Term.VDef
          ( head,
            [ Term.EApp base; Term.EApp face; Term.EApp family; Term.EApp _ ] )
        when let face = Eval_operands.force_operand st face in
             head = st.Term.faces.transport
             && Eval_interval.interval_endpoint st (engine.force st face)
                = Some Term.Interval_zero -> (
          let base = Eval_operands.force_operand st base in
          let family = Eval_operands.force_operand st family in
          let #(size, line) = engine.open_record_line st family in
          match (line, engine.force st base) with
          | ( Term.VDef
                ( id,
                  [
                    Term.EApp y; Term.EApp x; Term.EApp carrier; Term.EApp level;
                  ] ),
              Term.VCon (c, []) )
            when let x = Eval_operands.force_operand st x in
                 let carrier = Eval_operands.force_operand st carrier in
                 let level = Eval_operands.force_operand st level in
                 id = data && c = con
                 && Eval_limits.rigid_bound engine st level = 0
                 && Eval_limits.rigid_bound engine st x = 0
                 && Eval_limits.rigid_bound engine st carrier = 0
                 && same x endpoint
                 &&
                 match
                   Eval_function.transport_line engine st names size
                     (engine.force st carrier)
                 with
                 | `Base -> true
                 | _ -> false ->
              let y = Eval_operands.force_operand st y in
              let x = Eval_operands.force_operand st x in
              let carrier = Eval_operands.force_operand st carrier in
              let level = Eval_operands.force_operand st level in
              Term.charge st size;
              let make = identity_line engine st names level carrier x in
              Some
                ( make,
                  make (`Correct (Eval_function.abstract_line engine st size y)),
                  0,
                  carrier )
          | _ -> None)
      | Term.VBlocked (fn, spine, blocker) when blocker = Term.rigid && fn >= 0
        -> (
          match (identity_split engine st data fn, spine) with
          | ( Some (n, x, `Term a, _, result, Term.Body (Term.Con constructor)),
              Term.EApp p :: Term.EApp r :: Term.EApp l :: rest )
            when let r = Eval_operands.force_operand st r in
                 let l = Eval_operands.force_operand st l in
                 n = x + 2
                 && constructor = con
                 && eq a (x + 1) x result
                 && List.compare_length_with rest x = 0
                 && same r endpoint && same l endpoint -> (
              let p = Eval_operands.force_operand st p in
              match view (fuel - 1) p with
              | Some (make, k, 0, carrier) ->
                  Some (make, make (`Reverse k), 0, carrier)
              | _ -> None)
          | ( Some
                ( n,
                  x,
                  `Term a,
                  _,
                  Term.VPi (b, dom, c),
                  Term.Bind (Term.Body (Term.Var 0)) ),
              Term.EApp q
              :: Term.EApp p
              :: Term.EApp z
              :: Term.EApp r
              :: Term.EApp l
              :: rest )
            when let z = Eval_operands.force_operand st z in
                 let r = Eval_operands.force_operand st r in
                 let l = Eval_operands.force_operand st l in
                 n = x + 3
                 && (not (b.Term.erased || b.irrelevant))
                 && eq a (x + 1) (x + 2) (engine.force st dom)
                 && eq a x (x + 2)
                      (engine.force st
                         (engine.instantiate st c (Term.VRigid (n + 1, []))))
                 && List.compare_length_with rest x = 0
                 && same z endpoint && same l endpoint && same r endpoint -> (
              let q = Eval_operands.force_operand st q in
              let p = Eval_operands.force_operand st p in
              match (view (fuel - 1) p, view (fuel - 1) q) with
              | Some (make, k, m, carrier), Some (_, h, n, _)
                when (3 * m) + n + 2 <= 16 ->
                  let slide p = make (`Slide p) in
                  let shift p = make (`Correct (slide p)) in
                  let rec repeat n p =
                    if n = 0 then p
                    else (
                      Term.tick st;
                      repeat (n - 1) (shift p))
                  in
                  (* Each outer composition transports the right proof in,
                      transports the result out and composes once. The
                      constructor clause itself adds two transports. *)
                  let combined = make (`Combine (k, slide (repeat m h))) in
                  Some (make, repeat (m + 1) combined, (3 * m) + n + 2, carrier)
              | _ -> None)
          | _ -> None)
      | _ -> None
  in
  view 8 proof

(* Indexed transport does not expose its payload. A final case split
   returning a closed point can still observe the constructor selected
   by Agda's index transport clauses. Follow just that ordinal through
   constructor-producing splits. Never construct intermediate values. *)
and observed_tag (engine : Eval_operands.engine) st id data slot scrutinee =
  (* Check the head on neutral inputs. A result family computing
     by case analysis on the transported value is not sufficient. *)
  let rec codomain i n result value =
    Term.tick st;
    match engine.force st value with
    | Term.VPi (_, _, c) when n > 0 ->
        codomain (i + 1) (n - 1) result
          (engine.instantiate st c (Term.VRigid (i, [])))
    | Term.VDef (d, _) when n = 0 && d = result -> ()
    | _ -> raise Constructor_tag.Unknown
  in
  let rec tag depth moved d v =
    if depth = 0 then raise Constructor_tag.Unknown;
    Term.tick st;
    match engine.force st v with
    | Term.VCon (c, xs)
      when moved
           && (Term.constructor_info st c).Term.datatype = d
           && List.compare_length_with xs
                (Term.constructor_info st c).Term.fields
              = 0 ->
        c
    | Term.VDef
        (f, [ Term.EApp base; Term.EApp face; Term.EApp line; Term.EApp _ ])
      when f = st.Term.faces.transport -> (
        let base = Eval_operands.force_operand st base in
        let face = Eval_operands.force_operand st face in
        let line = Eval_operands.force_operand st line in
        Constructor_tag.require
          (Eval_interval.interval_endpoint st (engine.force st face)
          = Some Term.Interval_zero);
        (* A neutral base has no observable tag. Look for the point
           before opening any families or codomains along the way. *)
        let c = tag (depth - 1) true d base in
        Constructor_tag.indexed st d;
        let size = Eval_limits.transport_bound engine st line in
        match
          engine.force st (engine.apply st line (Term.VRigid (size, [])))
        with
        | Term.VDef (head, Term.EApp _ :: Term.EApp _ :: params) when head = d
          ->
            Constructor_tag.require
              (List.for_all
                 (function
                   | Term.EApp v ->
                       let v = Eval_operands.force_operand st v in
                       not (Eval_readback.mentions_parent engine st size v)
                   | _ -> false)
                 params);
            c
        | _ -> raise Constructor_tag.Unknown)
    | Term.VBlocked (f, sp, k) when k = Term.rigid && f >= 0 ->
        let count, src, branches =
          Constructor_tag.split st 0 (Constructor_tag.root st f)
        in
        Constructor_tag.require
          ((Constructor_tag.ordinary st src).Term.indices = 2
          && List.compare_length_with sp 65 <= 0
          && List.for_all (function Term.EApp _ -> true | _ -> false) sp);
        let n = List.length sp in
        Constructor_tag.require (n = count || n = count + 1);
        (* Spines store the latest argument first. *)
        let arg =
          match List.nth sp (n - count) with
          | Term.EApp v ->
              let v = Eval_operands.force_operand st v in
              v
          | _ -> raise Constructor_tag.Unknown
        in
        let c = tag (depth - 1) moved src arg in
        Constructor_tag.indexed st src;
        codomain 0 n d (Term.global st f).Term.type_value;
        Constructor_tag.select st src branches c (n - count) d
    | _ -> raise Constructor_tag.Unknown
  in
  try
    let n, src, branches =
      Constructor_tag.split st 0 (Constructor_tag.root st id)
    in
    Constructor_tag.require (n = slot + 1 && src = data);
    match Constructor_tag.target st n (Term.global st id).Term.type_ with
    | Term.Def d ->
        let info = Constructor_tag.ordinary st d in
        Constructor_tag.require
          (info.Term.parameters = 0 && info.indices = 0
          && Array.length info.constructors <= 32
          && Array.for_all
               (fun c -> (Term.constructor_info st c).Term.fields = 0)
               info.constructors
          &&
          match (Term.global st d).Term.type_value with
          | Term.VSort (Term.VUniverse _) -> true
          | _ -> false);
        let c = tag 32 false data scrutinee in
        Constructor_tag.points st d info;
        let source = Constructor_tag.ordinary st data in
        if source.Term.indices = 0 then Constructor_tag.points st data source;
        let out = Constructor_tag.select st data branches c 0 d in
        This (engine.eval st [] (Term.Con out))
    | _ -> Null
  with Constructor_tag.Unknown -> Null

and split_index_transport (engine : Eval_operands.engine) st fn data slot env
    args =
  let root = Term.global st fn in
  let info = Term.datatype_info st data in
  match
    ( (Term.global st st.Term.faces.transport).Term.definition,
      env,
      info.Term.constructors )
  with
  | ( Term.Primitive (Term.Kan (Term.Transport, names)),
      proof :: y :: x :: _,
      [| con |] )
    when (not
            ((Term.global st data).Term.sealed
           || (Term.global st con).Term.sealed))
         && (not (Eval_operands.rewriting_active st))
         && info.defined && (not info.record) && info.indices = 1
         && info.parameters = 3
         && identity_family st data con
         && Eval_interval.path_transport_ready st names -> (
      let proof = Eval_operands.force_operand st proof in
      let y = Eval_operands.force_operand st y in
      let x = Eval_operands.force_operand st x in
      match identity_split engine st data fn with
      | Some (n, i, carrier, result, codomain, branch)
        when n = slot && i = slot - 2 && same_endpoint engine st x y -> (
          match (carrier, identity_index engine st names data con x proof) with
          | `Term a, Some (make, index, depth, _) ->
              eliminate_index engine st root fn slot a env args branch result
                codomain names make x index
                (Term.VCon (con, []))
                depth
          | `Type, Some (_, index, 0, carrier) ->
              eliminate_type_index engine st names slot branch result codomain
                carrier x index args
          | _ -> Null)
      | _ -> Null)
  | _ -> Null

(* The identity eliminator at Set takes a value from the starting type to
   the final type. Its trX clause transports the argument in the fixed
   starting fiber, then transports the result along the corrected index. *)
and eliminate_type_index (engine : Eval_operands.engine) st
    (names : Term.kan_names) slot branch result codomain carrier x index args =
  match (branch, result, codomain, engine.force st carrier) with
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
      let source = Build.capture b x and index = Build.capture b index in
      let const value = Build.lambda "i" (fun _ -> value) in
      let tr line value =
        Build.applied
          (Build.global st.Term.faces.transport)
          [ const level; line; Build.global names.Term.endpoints.zero; value ]
      in
      let term = (tr index (tr (const source) (fun _ -> Term.Var 0))) 1 in
      let cast =
        Term.VLam (binder, { Term.env = Build.environment b; body = term })
      in
      This (engine.apply_all st cast args)
  | _ -> Null

(* Empty compositions disappear on concrete point constructors whose
   only fields are natural literals. Retain a neutral application for
   other targets until full composition on datatypes is available. *)
and closed_point (engine : Eval_operands.engine) st v =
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
             let f = Eval_operands.force_operand st f in
             match engine.force st f with
             | Term.VLit (Term.Nat _ | Term.Wide_nat _) -> true
             | _ -> false)
           fields
  | _ -> false

and eliminate_index (engine : Eval_operands.engine) st root fn slot a env args
    branch result codomain (names : Term.kan_names) make x index base depth =
  match (result, branch, env, args) with
  | ( Term.Pi
        (_, Term.App (Term.Var 3, Term.Var 2), Term.App (Term.Var 4, Term.Var 2)),
      Term.Bind (Term.Body (Term.Var 0)),
      _ :: _ :: _ :: motive :: prefix,
      arg :: rest ) -> (
      let motive = Eval_operands.force_operand st motive in
      let rec target type_ = function
        | [] -> (
            match engine.force st type_ with
            | Term.VPi (_, Term.VPi (_, _, c), _)
              when not (Term.free_in 0 c.Term.body) -> (
                match engine.force st (engine.instantiate st c x) with
                | Term.VSort (Term.VUniverse l) -> This l
                | _ -> Null)
            | _ -> Null)
        | a :: more -> (
            let a = Eval_operands.force_operand st a in
            Term.tick st;
            match engine.force st type_ with
            | Term.VPi (_, _, c) -> target (engine.instantiate st c a) more
            | _ -> Null)
      in
      match target root.Term.type_value (List.rev prefix) with
      | Null -> Null
      | This l ->
          let zero = Term.VDef (names.Term.endpoints.zero, []) in
          let const v =
            Term.VLam
              ( Term.explicit "i",
                {
                  Term.env = [ { Term.operand_raw = v } ];
                  Term.body = Term.Var 1;
                } )
          in
          let line =
            Term.VLam
              ( Term.explicit "i",
                {
                  Term.env =
                    [
                      { Term.operand_raw = motive };
                      { Term.operand_raw = index };
                    ];
                  Term.body =
                    Term.App (Term.Var 1, Term.App (Term.Var 2, Term.Var 0));
                } )
          in
          let tr line v =
            engine.apply_global st st.Term.faces.transport
              [ const l; line; zero; v ]
          in
          let value = tr line (tr (const (engine.apply st motive x)) arg) in
          (* Here P x and P y coincide. On a concrete ordinary
              datatype transport in the fixed type is the identity, and
              its empty composites compute field by field. *)
          if depth = 0 || closed_point engine st value then
            This (engine.apply_all st value rest)
          else Null)
  | Term.App (Term.App (_, Term.Var 2), Term.Var 1), _, _ :: _ :: _ :: prefix, _
    when depth = 0 && a = slot - 3 ->
      let path =
        match Eval_operands.observed st codomain with
        | Term.VDef
            ( p,
              [
                Term.EApp { Term.operand_raw = Term.VRigid (r, []) };
                Term.EApp { Term.operand_raw = Term.VRigid (l, []) };
                Term.EApp fam;
                _;
              ] )
          when p = st.faces.path && l = slot - 2 && r = slot - 1 -> (
            let fam = Eval_operands.force_operand st fam in
            match
              engine.force st (engine.apply st fam (Term.VRigid (slot + 1, [])))
            with
            | Term.VRigid (v, []) -> v = a
            | _ -> false)
        | _ -> false
      in
      if not path then Null
      else
        let start =
          engine.apply_global st fn
            (Eval_operands.rev_values st prefix [ x; x; base ])
        in

        let i =
          Term.VRigid
            ( max
                (Eval_limits.rigid_bound engine st start)
                (Eval_limits.rigid_bound engine st x),
              [] )
        in
        if same_endpoint engine st (engine.apply st start i) x then
          This (engine.apply_all st (make (`Correct index)) args)
        else Null
  | _ -> Null
