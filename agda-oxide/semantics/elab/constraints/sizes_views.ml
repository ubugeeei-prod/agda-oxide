(* Sized types as Agda 2.8.0 checks them (Agda.TypeChecking.SizedTypes,
   .Polarity, and the size cases of .Conversion). Sizes are postulates, so
   evaluation never computes with them; they are related only here, by
   comparisons that may wait for metavariables and by the solver of
   [Size_solver]. Comments name the upstream function each definition
   follows. *)

let active e = Options.sized_types e.Session.options

let is_builtin e name id =
  match Session.builtin e name with Some found -> found = id | None -> false

(* [isSizeType]: [Some None] for [Size], [Some (Some u)] for [Size< u]. *)
let size_type (e : Session.state) value =
  if not (active e) then None
  else
    match Eval.force e.core value with
    | Term.VDef (id, []) when is_builtin e "SIZE" id -> Some None
    | Term.VDef (id, [ Term.EApp bound ]) when is_builtin e "SIZELT" id ->
        let bound = Eval.force_operand e.core bound in
        Some (Some bound)
    | _ -> None

(* Recognize only a variable below a chain of builtin size successors. *)
let rec size_index e = function
  | Term.App (Term.Def suc, inner) when is_builtin e "SIZESUC" suc ->
      Term.tick e.Session.core;
      size_index e inner
  | Term.Var index -> Some index
  | _ -> None

let infinity e =
  match Session.builtin e "SIZEINF" with
  | Some id -> Term.VDef (id, [])
  | None -> raise (Term.Internal "SIZEINF")

let successor e value =
  match Session.builtin e "SIZESUC" with
  | Some id -> Term.VDef (id, [ Term.EApp { Term.operand_raw = value } ])
  | None -> raise (Term.Internal "SIZESUC")

let rec successors e count value =
  if count <= 0 then value else successors e (count - 1) (successor e value)

(* The deep size view: [∞], a variable or a metavariable plus an offset, or
   any other size, whose successors stay in it. *)
type view =
  | Infinite
  | Variable of int * int
  | Meta_size of int * Term.spine * int
  | Other of Term.value

let view_successor e = function
  | Infinite -> Infinite
  | Variable (level, n) -> Variable (level, n + 1)
  | Meta_size (meta, spine, n) -> Meta_size (meta, spine, n + 1)
  | Other value -> Other (successor e value)

let unview e = function
  | Infinite -> infinity e
  | Variable (level, n) -> successors e n (Term.VRigid (level, []))
  | Meta_size (meta, spine, n) -> successors e n (Term.VFlex (meta, spine))
  | Other value -> value

(* [sizeViewComparable] and [maxViewCons]: a maximum keeps only the views
   that no other view of it is known to be above. *)
let comparable left right =
  match (left, right) with
  | Infinite, _ -> `Above
  | _, Infinite -> `Below
  | Variable (x, n), Variable (y, m) when x = y ->
      if n >= m then `Above else `Below
  | _ -> `Incomparable

let max_cons view views =
  match (view, views) with
  | _, Infinite :: _ | Infinite, _ -> [ Infinite ]
  | view, views -> (
      let rec go = function
        | [] -> `Incomparable
        | w :: rest -> (
            match comparable view w with
            | `Incomparable -> (
                match go rest with
                | `Incomparable -> `Incomparable
                | `Above rest -> `Above (w :: rest)
                | `Below -> `Below)
            | `Above -> `Above rest
            | `Below -> `Below)
      in
      match go views with
      | `Incomparable -> view :: views
      | `Above rest -> view :: rest
      | `Below -> views)

let max_max left right =
  match (left, right) with
  | Infinite :: _, _ | _, Infinite :: _ -> [ Infinite ]
  | _ -> List.fold_right max_cons left right

(* [sizeMaxView]. *)
let rec max_view (e : Session.state) value =
  Term.tick e.core;
  match Eval.force e.core value with
  | Term.VDef (id, []) when is_builtin e "SIZEINF" id -> [ Infinite ]
  | Term.VDef (id, [ Term.EApp inner ]) when is_builtin e "SIZESUC" id ->
      let inner = Eval.force_operand e.core inner in
      List.map (view_successor e) (max_view e inner)
  | Term.VDef (id, [ Term.EApp second; Term.EApp first ])
    when is_builtin e "SIZEMAX" id ->
      let second = Eval.force_operand e.core second in
      let first = Eval.force_operand e.core first in
      max_max (max_view e first) (max_view e second)
  | Term.VRigid (level, []) -> [ Variable (level, 0) ]
  | Term.VFlex (meta, spine) -> [ Meta_size (meta, spine, 0) ]
  | other -> [ Other other ]

let generalized_bound (e : Session.state) value =
  match e.generalizing with
  | None -> false
  | Some g ->
      let written id (_, variable, _) =
        Term.tick e.core;
        match variable with Term.VFlex (other, _) -> id = other | _ -> false
      in
      List.exists
        (function
          | Meta_size (id, _, _) -> List.exists (written id) g.instances
          | _ -> false)
        (max_view e value)

let unview_max e views =
  match List.rev views with
  | [] -> raise (Term.Internal "empty size maximum")
  | last :: rest -> (
      match Session.builtin e "SIZEMAX" with
      | Some id ->
          List.fold_left
            (fun right left ->
              Term.VDef
                ( id,
                  [
                    Term.EApp { Term.operand_raw = right };
                    Term.EApp { Term.operand_raw = unview e left };
                  ] ))
            (unview e last) rest
      | None -> raise (Term.Internal "SIZEMAX"))

(* [removeSucs]. *)
let remove_successors left right =
  let offset = function
    | Infinite -> None
    | Variable (_, n) | Meta_size (_, _, n) -> Some n
    | Other _ -> Some 0
  in
  let k =
    match (offset left, offset right) with
    | Some n, Some m -> min n m
    | Some n, None | None, Some n -> n
    | None, None -> 0
  in
  let pred = function
    | Variable (level, n) -> Variable (level, n - k)
    | Meta_size (meta, spine, n) -> Meta_size (meta, spine, n - k)
    | view -> view
  in
  (pred left, pred right)

(* [sizeExpr]: a size the solver understands, and for a metavariable the
   variables it is applied to. *)
let rec solver_expression (e : Session.state) value =
  let module Solver = Size_solver in
  match Eval.force e.core value with
  | Term.VDef (id, []) when is_builtin e "SIZEINF" id ->
      Some (Solver.Infinity, None)
  | Term.VDef (id, [ Term.EApp inner ]) when is_builtin e "SIZESUC" id -> (
      let inner = Eval.force_operand e.core inner in
      match solver_expression e inner with
      | Some (Solver.Infinity, _) -> Some (Solver.Infinity, None)
      | Some (Solver.Rigid (r, n), meta) -> Some (Rigid (r, n + 1), meta)
      | Some (Solver.Flex (x, n), meta) -> Some (Flex (x, n + 1), meta)
      | Some (Solver.Const n, meta) -> Some (Const (n + 1), meta)
      | None -> None)
  | Term.VRigid (level, []) -> Some (Solver.Rigid (level, 0), None)
  | Term.VFlex (meta, spine)
    when List.for_all
           (function Term.EApp _ -> true | Term.EProj _ -> false)
           spine ->
      (* Upstream's metavariables are applied to variables only. agx's can
         also be applied to the values of definitions in scope; the
         solution is assigned by unification all the same. *)
      Some (Solver.Flex (meta, 0), Some (meta, spine))
  | _ -> None
