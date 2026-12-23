module Function = Eval_function
module Interval = Eval_interval
module Limits = Eval_limits
module Lines = Eval_lines
module Operands = Eval_operands
module Build = Operands.Build

let ( <@> ) = Operands.( <@> )

(* A function whose first split is on a proof of [Id A x y], with only plain
   binders before it. The proof is argument [slot] and [x] is argument
   [start]. [result] is the type after the split and [codomain] the same type
   before the proof is bound. [branch] is the clause at reflexivity. *)
type split = {
  slot : int;
  start : int;
  carrier : [ `Term of int | `Type ];
  codomain : Term.term;
  result : Term.value;
  branch : Term.tree;
}

(* The carrier is an earlier argument at a fixed or earlier level, or a
   universe. *)
let split_carrier (engine : Operands.engine) st start carrier level =
  match carrier with
  | Term.VRigid (a, []) when a < start -> (
      match engine.force st level with
      | Term.VRigid (v, []) when v < a -> Some (`Term a)
      | Term.VLevel (_, []) -> Some (`Term a)
      | _ -> None)
  | _ -> (
      match engine.force st carrier with
      | Term.VSort (Term.VUniverse _) -> Some `Type
      | _ -> None)

(* Open the actual signature at fresh variables. Only the first split,
   with plain binders through the proof argument, is eligible. *)
let identity_split (engine : Operands.engine) st data fn =
  let rec walk i tree ty =
    Term.tick st;
    match (tree, engine.force st ty) with
    | Term.Bind next, Term.VPi (b, domain, c)
      when not (b.Term.irrelevant || b.erased) -> (
        let result = engine.instantiate st c (Term.VRigid (i, [])) in
        match (next, Operands.observed st (engine.force st domain)) with
        | ( Term.Split { slot; data = d; branches; _ },
            Term.VDef
              ( id,
                [
                  Term.EApp { Term.operand_raw = Term.VRigid (finish, []) };
                  Term.EApp { Term.operand_raw = Term.VRigid (start, []) };
                  Term.EApp carrier;
                  Term.EApp level;
                ] ) )
          when i = slot && slot >= 3 && d = data && id = d && start + 1 = finish
          -> (
            let carrier = Operands.force_operand st carrier in
            let level = Operands.force_operand st level in
            let carrier = split_carrier engine st start carrier level in
            match (carrier, Iarray.get branches 0) with
            | Some carrier, Some (0, branch) ->
                let result = engine.force st result in
                Some
                  {
                    slot;
                    start;
                    carrier;
                    codomain = c.Term.body;
                    result;
                    branch;
                  }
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
let identity_line (engine : Operands.engine) st (names : Term.kan_names) level
    carrier base kind =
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
let same_endpoint (engine : Operands.engine) st u v =
  match (engine.force st u, engine.force st v) with
  | Term.VCon (a, []), Term.VCon (b, []) | Term.VDef (a, []), Term.VDef (b, [])
    ->
      a = b
  | _ -> false

(* A proof of [Id A x x] as a line in [A]. [make] builds further lines over
   the same carrier and point. [depth] counts the empty compositions that
   elimination still has to remove. *)
type index = {
  make :
    [ `Correct of Term.value
    | `Reverse of Term.value
    | `Slide of Term.value
    | `Combine of Term.value * Term.value ] ->
    Term.value;
  line : Term.value;
  depth : int;
  carrier : Term.value;
}

(* What every step of [identity_index] reads: the identity type [data], its
   [reflexivity] constructor, and the one endpoint of the loop. *)
type loop = {
  engine : Operands.engine;
  st : Term.t;
  names : Term.kan_names;
  data : int;
  reflexivity : int;
  endpoint : Term.value;
}

(* Whether [value] is the type [Id a x y] of argument variables. *)
let identifies loop a x y value =
  match Operands.observed loop.st value with
  | Term.VDef
      ( d,
        [
          Term.EApp { Term.operand_raw = Term.VRigid (r, []) };
          Term.EApp { Term.operand_raw = Term.VRigid (l, []) };
          Term.EApp { Term.operand_raw = Term.VRigid (t, []) };
          _;
        ] ) ->
      d = loop.data && a = t && l = x && r = y
  | _ -> false

let at_endpoint loop value =
  same_endpoint loop.engine loop.st value loop.endpoint

(* Reflexivity transported along a family that only moves its second
   endpoint. *)
let transported_reflexivity loop base family =
  let engine = loop.engine and st = loop.st in
  let base = Operands.force_operand st base in
  let family = Operands.force_operand st family in
  let #(size, line) = engine.open_record_line st family in
  match (line, engine.force st base) with
  | ( Term.VDef
        (id, [ Term.EApp y; Term.EApp x; Term.EApp carrier; Term.EApp level ]),
      Term.VCon (c, []) )
    when id = loop.data && c = loop.reflexivity ->
      let x = Operands.force_operand st x in
      let carrier = Operands.force_operand st carrier in
      let level = Operands.force_operand st level in
      if
        Limits.rigid_bound engine st level = 0
        && Limits.rigid_bound engine st x = 0
        && Limits.rigid_bound engine st carrier = 0
        && at_endpoint loop x
        &&
        match
          Function.transport_line engine st loop.names size
            (engine.force st carrier)
        with
        | `Base -> true
        | _ -> false
      then (
        let y = Operands.force_operand st y in
        Term.charge st size;
        let make = identity_line engine st loop.names level carrier x in
        let line = make (`Correct (Lines.abstract_line engine st size y)) in
        Some { make; line; depth = 0; carrier })
      else None
  | _ -> None

(* The composite of two loops, from the constructor clause of a function
   that splits on the left one and returns the right one. *)
let combine st left right =
  let { make; line = k; depth = m; carrier } = left in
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
  let combined = make (`Combine (k, slide (repeat m right.line))) in
  let depth = (3 * m) + right.depth + 2 in
  { make; line = repeat (m + 1) combined; depth; carrier }

(* Read a proof that starts and ends at the loop's endpoint. Besides
   transported reflexivity, look through functions defined by splitting on
   such a proof: one that reverses it and one that composes two of them. *)
let rec view loop fuel proof =
  let st = loop.st in
  Term.tick st;
  if fuel = 0 then None
  else
    match loop.engine.force st proof with
    | Term.VDef
        (head, [ Term.EApp base; Term.EApp face; Term.EApp family; Term.EApp _ ])
      ->
        let face = Operands.force_operand st face in
        if
          head = st.Term.faces.transport
          && Interval.interval_endpoint st (loop.engine.force st face)
             = Some Term.Interval_zero
        then transported_reflexivity loop base family
        else None
    | Term.VBlocked (fn, spine, blocker) when blocker = Term.rigid && fn >= 0
      -> (
        match identity_split loop.engine st loop.data fn with
        | Some ({ carrier = `Term a; branch; _ } as split) -> (
            match branch with
            | Term.Body (Term.Con constructor)
              when constructor = loop.reflexivity ->
                view_reversed loop fuel split a spine
            | Term.Bind (Term.Body (Term.Var 0)) ->
                view_composed loop fuel split a spine
            | _ -> None)
        | _ -> None)
    | _ -> None

and view_reversed loop fuel split a spine =
  let st = loop.st and x = split.start in
  match spine with
  | Term.EApp p :: Term.EApp r :: Term.EApp l :: rest
    when let r = Operands.force_operand st r in
         let l = Operands.force_operand st l in
         split.slot = x + 2
         && identifies loop a (x + 1) x split.result
         && List.compare_length_with rest x = 0
         && at_endpoint loop r && at_endpoint loop l -> (
      match view loop (fuel - 1) (Operands.force_operand st p) with
      | Some ({ depth = 0; _ } as index) ->
          Some { index with line = index.make (`Reverse index.line) }
      | _ -> None)
  | _ -> None

and view_composed loop fuel split a spine =
  let engine = loop.engine and st = loop.st and x = split.start in
  match (split.result, spine) with
  | ( Term.VPi (b, domain, c),
      Term.EApp q
      :: Term.EApp p
      :: Term.EApp z
      :: Term.EApp r
      :: Term.EApp l
      :: rest )
    when let z = Operands.force_operand st z in
         let r = Operands.force_operand st r in
         let l = Operands.force_operand st l in
         split.slot = x + 3
         && (not (b.Term.erased || b.irrelevant))
         && identifies loop a (x + 1) (x + 2) (engine.force st domain)
         && identifies loop a x (x + 2)
              (engine.force st
                 (engine.instantiate st c (Term.VRigid (split.slot + 1, []))))
         && List.compare_length_with rest x = 0
         && at_endpoint loop z && at_endpoint loop l && at_endpoint loop r -> (
      let q = Operands.force_operand st q in
      let p = Operands.force_operand st p in
      let left = view loop (fuel - 1) p in
      let right = view loop (fuel - 1) q in
      match (left, right) with
      | Some left, Some right when (3 * left.depth) + right.depth + 2 <= 16 ->
          Some (combine st left right)
      | _ -> None)
  | _ -> None

let identity_index engine st names data reflexivity endpoint proof =
  view { engine; st; names; data; reflexivity; endpoint } 8 proof
