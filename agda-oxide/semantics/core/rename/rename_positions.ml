(* Renamings map variables to positions; compare their keys as integers. *)
let[@zero_alloc strict] rec position key (map : (int * int) list @ local) =
  match map with
  | [] -> Null
  | (other, found) :: rest ->
      if Int.equal other key then This found else position key rest

let[@zero_alloc strict] mapped key (map @ local) =
  match position key map with Null -> false | This _ -> true

(* Disjoint projections are distinct pattern variables. A path cannot
   overlap a prefix such as [p] or [fst p] in [snd (fst p)]. Negative
   keys encode the receiver times [base] and a path code below [base]. *)
let field_limit = 4096

(* For three to eight binary projections, use a leading one followed by
   the fields in order from the receiver. Removing a low bit recovers
   the preceding path, including at the two-field boundary. *)
let binary_paths = field_limit * (field_limit + 1)
let binary_depth = 8
let base = binary_paths + (1 lsl (binary_depth + 1))
let binary field = field = 0 || field = 1
let deep_key variable path = -(1 + binary_paths + path + (base * variable))
let path2 inner outer = 4 + (2 * inner) + outer

let[@zero_alloc strict] rec prefix parent path =
  path = parent || (path > parent && prefix parent (path lsr 1))

let[@zero_alloc strict] rec first_two path =
  if path < 8 then path else first_two (path lsr 1)

let[@zero_alloc strict] rec path_code remaining = function
  | [] -> 1
  | Term.EProj (i, _) :: rest when remaining > 0 && binary i ->
      let path = path_code (remaining - 1) rest in
      if path = 0 then 0 else (2 * path) + i
  | _ -> 0

let projected_key variable field = -(1 + field + (base * variable))

let nested_key variable inner outer =
  -(1 + field_limit + (inner * field_limit) + outer + (base * variable))

let[@zero_alloc strict] rec projected variable (map : (int * int) list @ local)
    =
  match map with
  | [] -> false
  | (key, _) :: rest ->
      (key < 0 && (-key - 1) / base = variable) || projected variable rest

(* Whether a projection of the field [inner] of [variable] is an argument. *)
let[@zero_alloc strict] rec nested_under variable inner
    (map : (int * int) list @ local) =
  match map with
  | [] -> false
  | (key, _) :: rest ->
      (key < 0
      && (-key - 1) / base = variable
      &&
      let code = (-key - 1) mod base in
      if code >= binary_paths then
        binary inner && prefix (2 + inner) (code - binary_paths)
      else code >= field_limit && (code - field_limit) / field_limit = inner)
      || nested_under variable inner rest

let[@zero_alloc strict] rec overlaps_path variable path
    (map : (int * int) list @ local) =
  match map with
  | [] -> false
  | (key, _) :: rest ->
      (key < 0
      && (-key - 1) / base = variable
      &&
      let p = ((-key - 1) mod base) - binary_paths in
      p >= 8 && (prefix path p || prefix p path))
      || overlaps_path variable path rest

let[@zero_alloc strict] child_projection variable inner middle (map @ local) =
  binary inner && binary middle
  && overlaps_path variable (path2 inner middle) map

let repeated = -1
let absent = -2
let min_dense_width = 32
let max_dense_width = 4096

(* Use a dense table only for raw variables in a sufficiently dense
   context. The slow path forces operands and handles projected keys. *)
let[@zero_alloc strict] rec dense_width level width = function
  | [] -> if width >= min_dense_width && level <= 4 * width then width else 0
  | Term.EApp { Term.operand_raw = Term.VRigid (variable, []) } :: rest
    when width < max_dense_width && variable >= 0 && variable < level ->
      dense_width level (width + 1) rest
  | _ -> 0

external make_positions : int -> int -> int array @ local @@ portable
  = "%makearray_dynamic"

(* Only after [dense_width] accepted the same spine, so every argument is a
   raw variable and its operand needs no observation. *)
let[@zero_alloc] rec fill_positions (positions : int array @ local) slot =
  function
  | [] -> ()
  | Term.EApp { Term.operand_raw = Term.VRigid (variable, []) } :: rest ->
      positions.(variable) <-
        (if positions.(variable) = absent then slot else repeated);
      fill_positions positions (slot - 1) rest
  | _ -> raise (Term.Internal "non-variable argument in a dense inverse")

type reads =
  | Direct
  | Shared of Eval.Recent.t @@ global
  | Limited of int ref
  | Retain_calls of int ref
  | Refined of int * Term.value * int ref

type inverse =
  | Identity
  | Bounded of int ref
  | Retained_identity of int ref
  (* Inside a rigidly blocked projection, up to the next binder. *)
  | Projected_identity
  | Sparse of (int * int) list * reads
  | Dense of int array
  | Eta_pair of (int * int) list * int * int

let[@zero_alloc strict] rigid_position domain codomain (inverse @ local)
    variable =
  match inverse with
  | Identity | Projected_identity | Bounded _ | Retained_identity _ ->
      if variable >= 0 && variable < codomain then This variable else Null
  | Sparse (map, _) | Eta_pair (map, _, _) -> position variable map
  | Dense positions ->
      let level = Array.length positions in
      if variable < 0 || variable >= codomain then Null
      else if variable >= level then This (domain - (codomain - variable))
      else
        let slot = positions.(variable) in
        if slot = absent then Null else This slot

let extend domain codomain (inverse @ local) @ local =
  match inverse with
  | Sparse (map, recent) -> exclave_ Sparse ((codomain, domain) :: map, recent)
  | Eta_pair (map, source, constructor) ->
      exclave_ Eta_pair ((codomain, domain) :: map, source, constructor)
  | Projected_identity -> Identity
  | Identity | Bounded _ | Retained_identity _ | Dense _ -> inverse

(* For an eta record, a field variable maps to a projection of a
   parameter. The position is below [repeated]. The record key stores
   the constructor. The first path at depth d has code 2^d - 2. *)
let pair_depth = 16
let field_stride = 1 lsl (pair_depth + 1)
let field_position position field = -(3 + (position * field_stride) + field)

(* Number the two projections 0 and 1, then their children 2 to 5 and
   so on. The stride keeps up to sixteen projections in one slot. *)
let child path side = 2 + (2 * path) + side

let nested_field_position position outer inner =
  field_position position (child outer inner)

let record_key position = (min_int / 2) + position

(* The key under which a frozen metavariable that is an argument is kept:
   below every key of a variable or of a projection. *)
let frozen_key meta = min_int + meta

(* Recognize the identity on an already observed spine without allocating. *)
let[@zero_alloc strict] rec full_context size = function
  | [] -> size = 0
  | Term.EApp { Term.operand_raw = Term.VRigid (variable, []) } :: rest
    when size > 0 && variable = size - 1 ->
      full_context (size - 1) rest
  | _ -> false

(* Whether an argument that is this variable, or a projection of it, is
   distinct from every argument in [map]. A variable overlaps all of its
   projections, and a projection those of the field it selects. *)
let[@zero_alloc strict] free_variable variable (map @ local) =
  (not (mapped variable map)) && not (projected variable map)

let[@zero_alloc strict] free_field variable field (map @ local) =
  field < field_limit
  && (not (mapped variable map))
  && (not (mapped (projected_key variable field) map))
  && not (nested_under variable field map)

let[@zero_alloc strict] free_nested_field variable inner outer (map @ local) =
  inner < field_limit && outer < field_limit
  && (not (mapped variable map))
  && (not (mapped (projected_key variable inner) map))
  && (not (child_projection variable inner outer map))
  && not (mapped (nested_key variable inner outer) map)

(* [path] has at least three binary projections. *)
let[@zero_alloc strict] free_path variable path (map @ local) =
  let parent = first_two path in
  let inner = (parent lsr 1) land 1 and outer = parent land 1 in
  path >= 8
  && (not (mapped variable map))
  && (not (mapped (projected_key variable inner) map))
  && (not (mapped (nested_key variable inner outer) map))
  && not (overlaps_path variable path map)
