module Function = Eval_function
module Interval = Eval_interval
module Limits = Eval_limits
module Operands = Eval_operands
module Specialization = Eval_specialization
module Build = Operands.Build

let ( <@> ) = Build.( <@> )

exception Unsupported

let require b = if not b then raise Unsupported

(* The two sides of a face [k ∨ ~ k], and whether [left] holds at i1. *)
type ends = { left : Term.value; right : Term.value; slot : int; high : bool }

let complementary_ends st face =
  let axis = function
    | Term.VRigid (k, []) -> (k, true)
    | x -> (
        match Interval.interval_view st x with
        | Interval_complement (Term.VRigid (k, [])) -> (k, false)
        | _ -> raise Unsupported)
  in
  match Interval.interval_view st face with
  | Interval_join (left, right) ->
      let slot, high = axis left and other, opposite = axis right in
      require (slot >= 0 && slot = other && high <> opposite);
      { left; right; slot; high }
  | _ -> raise Unsupported

(* The only constructor of a datatype applied to all its parameters, when
   it has two fields. *)
let pair_constructor st (data : Term.datatype) params =
  require
    (Array.length data.constructors = 1
    && data.parameters >= 2 && data.parameters <= 8
    && List.compare_length_with params data.parameters = 0
    && List.for_all (function Term.EApp _ -> true | _ -> false) params);
  let constructor = data.constructors.(0) in
  let info = Term.constructor_info st constructor in
  require
    ((not (Term.global st constructor).sealed)
    && info.fields = 2
    && info.parameters = data.parameters);
  constructor

(* The parameters that type the two fields, as de Bruijn indices below all
   the parameters. The result must repeat the parameters in order. *)
let field_parameters head parameters type_ =
  let rec repeats k = function
    | Term.App (f, Term.Var m) when k < parameters && m = k + 2 ->
        repeats (k + 1) f
    | Term.Def h -> h = head && k = parameters
    | _ -> false
  in
  let rec skip n = function
    | Term.Pi (_, _, body) when n > 0 -> skip (n - 1) body
    | Term.Pi (x, Term.Var i, Term.Pi (y, Term.Var j, target))
      when i < parameters && j > 0 && j <= parameters
           && not (x.erased || x.irrelevant || y.erased || y.irrelevant) ->
        require (repeats 0 target);
        (i, j - 1)
    | _ -> raise Unsupported
  in
  skip parameters type_

(* A plain datatype without arguments, with the level of its universe.
   Transport along the constant line at such a type is the identity. *)
let closed_data (engine : Operands.engine) st type_ =
  let type_ = engine.force st type_ in
  match type_ with
  | Term.VDef (d, []) when d >= 0 && not (Term.global st d).sealed -> (
      match ((Term.global st d).definition, (Term.global st d).type_value) with
      | ( Term.Datatype
            { record = false; parameters = 0; indices = 0; defined = true; _ },
          Term.VSort (Term.VUniverse level) ) ->
          (level, type_)
      | _ -> raise Unsupported)
  | _ -> raise Unsupported

let unpack (engine : Operands.engine) st constructor value =
  match engine.force st value with
  | Term.VCon (c, [ second; first ]) when c = constructor ->
      (Operands.force_operand st first, Operands.force_operand st second)
  | _ -> raise Unsupported

(* The fields of the wall where [slot] is at [endpoint], each as a line over
   the composition coordinate [size]. [line] abstracts that coordinate. *)
let wall_fields (engine : Operands.engine) st ~line size constructor sides slot
    endpoint =
  let partial =
    match
      Specialization.specialize engine st slot (Term.VDef (endpoint, [])) sides
    with
    | Some v -> v
    | None -> raise Unsupported
  in
  let first, second =
    unpack engine st constructor
      (engine.apply st
         (engine.apply st partial (Term.VRigid (size, [])))
         (Term.VDef (Term.erased, [])))
  in
  (line first, line second)

(* Compose one field over [left ↦ left_wall, right ↦ right_wall]. *)
let compose_field (engine : Operands.engine) st face ends (level, type_) base
    left_wall right_wall =
  let b = Build.create () in
  let cap = Build.capture b in
  let k = cap level and carrier = cap type_ in
  let p = cap ends.left and q = cap ends.right in
  let u = cap left_wall and v = cap right_wall in
  let partial x = Build.lambda ~irrelevant:true "o" (fun _ -> x) in
  let walls =
    Build.lambda "i"
      (fun i ->
        Build.applied
          (Build.global st.Term.faces.union)
          [ k; p; q; partial carrier; partial (u <@> i); partial (v <@> i) ])
      0
  in
  let sides = engine.eval st (Build.environment b) walls in
  let value =
    engine.apply_global st st.faces.hcomp [ level; type_; face; sides; base ]
  in
  { Term.operand_raw = value }

(* For an ordinary product the two fields are independent. Require
   the same constructor on the base and both faces, and a closed
   data type in each field so constant transport is the identity. *)
let product (engine : Operands.engine) st head params face sides base =
  try
    let ends = complementary_ends st face in
    let data = Term.datatype_info st head in
    let constructor = pair_constructor st data params in
    let arguments = Operands.arguments_of st params in
    let i, j =
      field_parameters head data.parameters (Term.global st constructor).type_
    in
    let field index =
      closed_data engine st (List.nth arguments (data.parameters - index - 1))
    in
    let first = field i and second = field j in
    let a, b = unpack engine st constructor base in
    let size = max (ends.slot + 1) (Limits.rigid_bound engine st sides) in
    require (size < 512);
    let endpoints = st.Term.faces.endpoints in
    let line =
      Function.close_transport_line engine st size
        (Function.abstract_line engine st size)
    in
    let wall high =
      wall_fields engine st ~line size constructor sides ends.slot
        (if high then endpoints.one else endpoints.zero)
    in
    let x0, y0 = wall ends.high and x1, y1 = wall (not ends.high) in
    let compose = compose_field engine st face ends in
    Some
      (Term.VCon (constructor, [ compose second b y0 y1; compose first a x0 x1 ]))
  with Unsupported -> None
