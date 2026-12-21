(* Renamings map variables to positions; compare their keys as integers. *)
let[@zero_alloc strict] rec position key (map : (int * int) list @ local) =
  match map with
  | [] -> Null
  | (other, found) :: rest ->
      if Int.equal other key then This found else position key rest

let[@zero_alloc strict] mapped key (map @ local) =
  match position key map with Null -> false | This _ -> true

(* The arguments of a pattern are distinct variables. A projection of a
   variable counts as a variable of its own, [fst p] and [snd p] being as
   good as two variables, provided [p] itself is not also an argument. So
   does a projection of such a projection, [snd (fst p)], provided neither
   [p] nor [fst p] is an argument too. Such an argument is kept in the map
   under a negative key: the variable times [base] plus a code below [base].
   A field [f] has the code [f], and the field [g] of the field [f] has the
   code [field_limit + f * field_limit + g]. *)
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

type reads = Direct | Shared of Eval.Recent.t @@ global | Limited of int ref

type inverse =
  | Identity
  | Bounded of int ref
  (* Inside a rigidly blocked projection, up to the next binder. *)
  | Projected_identity
  | Sparse of (int * int) list * reads
  | Dense of int array
  | Eta_pair of (int * int) list * int * int

let[@zero_alloc strict] rigid_position domain codomain (inverse @ local)
    variable =
  match inverse with
  | Identity | Projected_identity | Bounded _ ->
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
  | Identity | Bounded _ | Dense _ -> inverse

(* An argument that is a constructor of a record with eta and relevant
   fields, such as [?f (x , y)], stands for its fields: Agda's [inverseSubst] maps each
   field's variable to the projection of the solution's parameter. Such a
   variable is kept at a position below [repeated] that codes the
   parameter's position and the field, and the parameter's own key, below
   every other key but those of frozen metavariables, holds the
   constructor. The first path at depth d has code 2^d - 2. *)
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

(* A refinement can build [(p.fst , (p.fst , p.snd.snd))] while leaving both
   parts of [p] available to a new metavariable. The inner first projection
   is already determined by the outer first field. *)
let refined_eta_source st constructor fields =
  if st.Term.operand_capture <> None || Eval.rewriting_active st then Null
  else
    match fields with
    | [
     {
       Term.operand_raw =
         Term.VCon
           ( nested,
             [
               {
                 operand_raw =
                   Term.VRigid
                     (suffix, [ Term.EProj (1, tail); Term.EProj (1, second) ]);
               };
               { operand_raw = Term.VRigid (alias, [ Term.EProj (0, copied) ]) };
             ] );
     };
     { operand_raw = Term.VRigid (source, [ Term.EProj (0, first) ]) };
    ]
      when nested = constructor && source = suffix && source = alias
           && first = copied && tail = second -> (
        let info = Term.constructor_info st constructor in
        match (Term.global st info.Term.datatype).Term.definition with
        | Term.Datatype
            {
              Term.record = true;
              eta = true;
              defined = true;
              projections = [| left; right |];
              irrelevant = [| false; false |];
              _;
            }
          when left = first && right = second ->
            This source
        | _ -> Null)
    | _ -> Null

(* Fresh metavariables usually receive the entire context, newest first. That
   substitution is the identity: neither a position list nor a search is needed.
   Recognize only raw variables; every other spine keeps the general path.
   Callers decide by the answer, so they pass an observed spine, as
   [Eval.observed_spine] returns. Observing here would allocate. *)
let[@zero_alloc strict] rec full_context size = function
  | [] -> size = 0
  | Term.EApp { Term.operand_raw = Term.VRigid (variable, []) } :: rest
    when size > 0 && variable = size - 1 ->
      full_context (size - 1) rest
  | _ -> false

(* A function field may appear as [fun x -> r.f x]. Its receiver comes
   from the closure, outside [x]. Contract only the literal application
   to the bound variable and feed the resulting projection through the
   usual distinctness and receiver checks. *)
let pattern_argument st argument =
  match Eval.force st argument with
  | Term.VLam
      ( {
          visibility = Term.Explicit;
          erased = false;
          irrelevant = false;
          tactic = None;
          transport_levels = Term.Unknown_levels | Term.Closed_levels _;
          _;
        },
        { env; body = Term.App (Term.Proj (Term.Var n, field, id), Term.Var 0) }
      ) as value
    when n > 0 && field >= 0 && st.operand_capture = None
         && not (Eval.rewriting_active st) -> (
      Term.charge st n;
      match Eval.read_cell st env (n - 1) with
      | Term.VRigid (receiver, []) ->
          Term.VRigid (receiver, [ Term.EProj (field, id) ])
      | _ -> value)
  | value -> value

(* An argument may rebuild a nested eta pair from the projections of a
   single variable. Recover only a complete expansion, so dropping that
   variable does not hide a different receiver or a matchable field. *)
let expanded_receiver st value =
  let rec same xs ys =
    match (xs, ys) with
    | [], [] -> true
    | Term.EProj (i, p) :: xs, Term.EProj (j, q) :: ys ->
        Term.tick st;
        i = j && p = q && same xs ys
    | _ -> false
  in
  let rec receiver budget value =
    Term.tick st;
    match Eval.force st value with
    | Term.VRigid (source, spine) -> Some (source, spine)
    | Term.VCon (id, [ right; left ]) when budget > 0 -> (
        let info =
          Term.datatype_info st (Term.constructor_info st id).datatype
        in
        match info.projections with
        | [| fst; snd |]
          when info.defined && info.record && info.eta
               && not
                    (Term.irrelevant_field info 0
                    || Term.irrelevant_field info 1) -> (
            match
              ( receiver (budget - 1) (Eval.force_operand st left),
                receiver (budget - 1) (Eval.force_operand st right) )
            with
            | ( Some (x, Term.EProj (0, p) :: xs),
                Some (y, Term.EProj (1, q) :: ys) )
              when x = y && p = fst && q = snd && same xs ys ->
                Some (x, xs)
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  receiver 8 value

(* Only the unique bare argument can supply the result projection.
   Other rigid heads may be applied, as in ordinary neutral pruning. *)
let independent_projection st source spine =
  let rec find width slot = function
    | [] when slot >= 0 -> Some (width, slot)
    | Term.EApp arg :: rest -> (
        Term.tick st;
        match pattern_argument st (Eval.force_operand st arg) with
        | Term.VRigid (i, []) when i = source && slot < 0 ->
            find (width + 1) width rest
        | Term.VRigid (i, _) when i <> source -> find (width + 1) slot rest
        | Term.VCon _ as value -> (
            match expanded_receiver st value with
            | Some (i, _) when i <> source -> find (width + 1) slot rest
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  find 0 (-1) spine

(* The positions of the arguments of a metavariable, when they make a
   pattern: how many there are, and the key of each with its position. *)
let rec invert_spine st target spine = exclave_
  match spine with
  | [] -> Some (0, [])
  | Term.EApp argument :: rest -> (
      let argument = Eval.force_operand st argument in
      match invert_spine st target rest with
      | None -> None
      | Some (domain, map) -> (
          match pattern_argument st argument with
          | Term.VRigid (variable, [])
            when (not (mapped variable map)) && not (projected variable map) ->
              Some (domain + 1, (variable, domain) :: map)
          | Term.VFlex (frozen, _)
            when st.Term.metas.(frozen).Term.frozen
                 && not (mapped (frozen_key frozen) map) ->
              (* A frozen metavariable is a fixed unknown: as an argument it
                 is as good as a variable. *)
              Some (domain + 1, (frozen_key frozen, domain) :: map)
          | Term.VRigid (variable, []) when not (projected variable map) ->
              (* The same variable again. Which of its positions a solution
                 would mean cannot be told, so it may not mention the
                 variable at all; then the positions do not matter. *)
              Some (domain + 1, (variable, repeated) :: map)
          | Term.VRigid (variable, [ Term.EProj (field, _) ])
            when field < field_limit
                 && (not (mapped variable map))
                 && (not (mapped (projected_key variable field) map))
                 && not (nested_under variable field map) ->
              Some (domain + 1, (projected_key variable field, domain) :: map)
          | Term.VRigid
              (variable, [ Term.EProj (outer, _); Term.EProj (inner, _) ])
            when inner < field_limit && outer < field_limit
                 && (not (mapped variable map))
                 && (not (mapped (projected_key variable inner) map))
                 && (not (child_projection variable inner outer map))
                 && not (mapped (nested_key variable inner outer) map) ->
              Some (domain + 1, (nested_key variable inner outer, domain) :: map)
          | Term.VRigid (variable, (_ :: _ :: _ :: _ as fields))
            when st.operand_capture = None && not (Eval.rewriting_active st) ->
              let path = path_code binary_depth fields in
              let parent = first_two path in
              if
                path < 8 || mapped variable map
                || mapped (projected_key variable ((parent lsr 1) land 1)) map
                || mapped
                     (nested_key variable
                        ((parent lsr 1) land 1)
                        (parent land 1))
                     map
                || overlaps_path variable path map
              then None
              else Some (domain + 1, (deep_key variable path, domain) :: map)
          | Term.VCon (constructor, fields)
            when let data =
                   (Term.constructor_info st constructor).Term.datatype
                 in
                 Term.eta_record st data
                 && not
                      (Array.exists Fun.id
                         (Term.datatype_info st data).Term.irrelevant) -> (
              match refined_eta_source st constructor fields with
              | This source when not (mapped source map || projected source map)
                ->
                  Some
                    ( domain + 1,
                      (record_key domain, constructor)
                      :: (projected_key source 0, field_position domain 0)
                      :: ( nested_key source 1 1,
                           nested_field_position domain 1 1 )
                      :: map )
              | This _ -> None
              | Null -> (
                  match
                    invert_fields st target map domain constructor fields
                  with
                  | Some map ->
                      Some (domain + 1, (record_key domain, constructor) :: map)
                  | None -> None))
          | Term.VDef (head, _) when head = Term.erased ->
              (* An irrelevant argument cannot be matched on and any value
                 can stand for it, so it is not inverted: the solution
                 ignores it. Upstream also keeps an irrelevant variable for
                 irrelevant uses in the solution; agx does not, so such a
                 solution escapes the scope and stays unsolved. *)
              Some (domain + 1, map)
          | _ -> None))
  | Term.EProj _ :: _ -> None

(* The fields of a record constructor in the parameter at [domain], last
   field first: each a distinct variable, or a projection or a projection
   of a projection of one, that no other argument mentions. The unique
   constructor of a fieldless eta record contributes no variables. *)
and invert_fields st target (initial @ local) domain constructor fields
    = exclave_
  let count = List.length fields in
  (* The outer field has already been forced. Look inside raw pairs
     beyond it only without capture or rewrite rules. Require the same
     eta constructor and distinct bare leaves throughout. Limit breadth
     too since every leaf checks the inverse built so far. *)
  let rec invert_pair (map @ local) remaining path value = exclave_
    match value with
    | Term.VRigid (variable, [])
      when not (mapped variable map || projected variable map) ->
        Some ((variable, field_position domain path) :: map, remaining)
    | Term.VCon (id, [ right; left ])
      when id = constructor && remaining > 0
           && path < (1 lsl pair_depth) - 2
           && (path < 2
              || (st.operand_capture = None && not (Eval.rewriting_active st)))
      -> (
        Term.tick st;
        match
          invert_pair map (remaining - 1) (child path 1)
            (Eval.force_operand st right)
        with
        | None -> None
        | Some (map, remaining) ->
            invert_pair map remaining (child path 0)
              (Eval.force_operand st left))
    | _ -> None
  in
  let rec go (map @ local) reused_projection index fields = exclave_
    match fields with
    (* Inverting an argument made entirely from projections of earlier
       variables can prematurely fix a dependent family to those values.
       Leave the equation pending until another constraint gives its shape. *)
    | [] when reused_projection && map == initial -> None
    | [] -> Some map
    | field :: rest -> (
        let field = Eval.force_operand st field in
        let next key = exclave_
          go
            ((key, field_position domain index) :: map)
            reused_projection (index - 1) rest
        in
        match Eval.observed st (Eval.force st field) with
        | Term.VCon (id, [ _; _ ]) as pair
          when id = constructor && count = 2
               &&
               let info = Term.constructor_info st id in
               let record = Term.datatype_info st info.datatype in
               record.defined && Array.length record.projections = 2 -> (
            match invert_pair map 64 index pair with
            | None -> None
            | Some (map, _) -> go map reused_projection (index - 1) rest)
        | Term.VCon (id, [])
          when let info = Term.constructor_info st id in
               info.Term.fields = 0
               &&
               match (Term.global st info.datatype).Term.definition with
               | Term.Datatype
                   {
                     Term.record = true;
                     Term.eta = true;
                     Term.defined = true;
                     Term.constructors = [| only |];
                     Term.projections = [||];
                     _;
                   } ->
                   only = id
               | _ -> false ->
            (* In [lift tt], the declaration of [tt] guarantees eta.
               Skip its empty inverse but keep the other field positions. *)
            go map reused_projection (index - 1) rest
        | Term.VRigid (variable, [])
          when (not (mapped variable map)) && not (projected variable map) ->
            next variable
        | Term.VRigid (variable, [ Term.EProj (inner, _) ])
          when inner < field_limit
               && (not (mapped variable map))
               && (not (mapped (projected_key variable inner) map))
               && not (nested_under variable inner map) ->
            next (projected_key variable inner)
        | Term.VRigid
            (variable, [ Term.EProj (outer, _); Term.EProj (inner, _) ])
          when inner < field_limit && outer < field_limit
               && (not (mapped variable map))
               && (not (mapped (projected_key variable inner) map))
               && (not (child_projection variable inner outer map))
               && not (mapped (nested_key variable inner outer) map) ->
            next (nested_key variable inner outer)
        | Term.VRigid (variable, Term.EProj _ :: rest_of_projection)
          when match position variable map with
               | This at -> at >= 0
               | Null -> false ->
            (* A match that solves [fst x = fst y] refines [y] to
               [(fst x , snd y)], where upstream eta-expands both variables
               and binds [x₁], [x₂], and [y₂]. The field [fst x] is then
               determined by the earlier argument [x], which the solution
               reads instead. *)
            (* When solving [?m Γ (fst p , snd p) = q] for a distinct
               variable [q] or its projection, neither choice of where
               to read [p] affects the solution. *)
            let ambiguous =
              match (rest_of_projection, target) with
              | [], This other -> variable = other
              | _ -> true
            in
            go map (reused_projection || ambiguous) (index - 1) rest
        | _ -> None)
  in
  if
    count >= field_limit
    || count <> (Term.constructor_info st constructor).Term.fields
  then None
  else go initial false (count - 1) fields

let invert st spine = exclave_ invert_spine st Null spine

(* Composition still has both maps in scope when its hidden carrier has
   been pruned. Reopen only the direct application under a plain binder. *)
let composition = function
  | Term.VLam
      ( {
          visibility = Term.Explicit;
          erased = false;
          irrelevant = false;
          tactic = None;
          transport_levels = Term.Unknown_levels | Term.Closed_levels _;
          _;
        },
        { body = Term.App (Term.Var f, Term.App (Term.Var g, Term.Var 0)); _ }
      ) ->
      f > 0 && g > 0
  | _ -> false

let rec projected_result st = function
  | [ Term.EProj _ ] -> true
  | (Term.EApp _ | Term.EProj _) :: args ->
      Term.tick st;
      projected_result st args
  | _ -> false

let pair_projection st field projection domain =
  Term.tick st;
  match Eval.force st domain with
  | Term.VDef (data, _)
    when data >= 0 && data < Term.global_count st && Term.eta_record st data ->
      let info = Term.datatype_info st data in
      info.defined
      && Array.length info.projections = 2
      && info.projections.(field) = projection
      && not (Term.irrelevant_field info field)
  | _ -> false

(* A bound can be the projection of a closed operation on a pair.
   Use only the public result type and the active family budget. *)
let family_projection st (inverse @ local) result =
  match (inverse, result) with
  | ( Sparse (_, Limited _),
      Term.VBlocked
        ( head,
          Term.EProj (field, projection) :: (Term.EApp _ :: _ as args),
          blocker ) )
    when st.Term.faces.path < 0 && binary field && head >= 0
         && head < Term.global_count st
         && blocker = Term.undefined head -> (
      match Term.global st head with
      | {
       sealed = true;
       definition = Term.Function { tree = None; _ };
       type_value;
       _;
      } -> (
          let rec apply left = function
            | [] -> This type_value
            | Term.EApp x :: xs when left > 0 -> (
                Term.tick st;
                match apply (left - 1) xs with
                | This (Term.VPi (b, _, body))
                  when not (b.erased || b.irrelevant) ->
                    This (Eval.instantiate st body (Eval.force_operand st x))
                | _ -> Null)
            | _ -> Null
          in
          match apply 8 args with
          | This v -> pair_projection st field projection v
          | Null -> false)
      | _ -> false)
  | _ -> false

(* A section can hide a binary relation or its successor universe
   inside the type of a dependent pair. Recheck the entire family
   under the original inverse with a single bounded traversal. *)
let pruned_family st = function
  | Term.VLevel (0, [ (Term.VRigid (_, []), 1) ]) -> true
  | Term.VLevel (0, (([ _; _ ] | [ _; _; _ ]) as atoms)) ->
      List.for_all
        (function Term.VRigid (_, []), 0 -> true | _ -> false)
        atoms
  | Term.VPi (b, _, _) ->
      b.visibility = Term.Explicit
      && (not (b.erased || b.irrelevant))
      && b.tactic = None
  | Term.VRigid (_, [ Term.EApp _; Term.EApp _ ]) -> true
  (* For a sealed pair operation inspect only its public type. *)
  | Term.VBlocked
      (head, [ Term.EProj (field, projection); Term.EApp _ ], blocker)
    when binary field && head >= 0
         && head < Term.global_count st
         && blocker = Term.undefined head -> (
      match Term.global st head with
      | {
       sealed = true;
       definition = Term.Function { tree = None; _ };
       type_ = Term.Pi (binder, Term.Def input, Term.Def output);
       type_value = Term.VPi (_, domain, _);
       _;
      }
        when input = output
             && binder.visibility = Term.Explicit
             && (not (binder.erased || binder.irrelevant))
             && binder.tactic = None ->
          pair_projection st field projection domain
      | _ -> false)
  (* The image of a subtype predicate can be a fully applied
     postulate [{l : Level} → I → Set l → Set l]. The enclosing
     section's parameters need not occur in the image. *)
  | Term.VDef (id, [ Term.EApp _; Term.EApp _; Term.EApp _ ])
    when id >= 0 && id < Term.global_count st -> (
      let plain visibility (b : Term.binder) =
        b.visibility = visibility
        && (not (b.erased || b.irrelevant))
        && b.tactic = None
      in
      match Term.global st id with
      | {
       definition = Term.Axiom;
       sealed = false;
       type_ =
         Term.Pi
           ( level,
             Term.Def level_type,
             Term.Pi
               ( index,
                 Term.Def _,
                 Term.Pi
                   ( carrier,
                     Term.Sort (Term.Universe (Term.Var 1)),
                     Term.Sort (Term.Universe (Term.Var 2)) ) ) );
       _;
      } ->
          level_type = Term.level_type
          && plain Term.Implicit level && plain Term.Explicit index
          && plain Term.Explicit carrier
      | _ -> false)
  | Term.VDef (id, [ Term.EApp _; Term.EApp _; Term.EApp _; Term.EApp _ ])
    when id >= 0 && id < Term.global_count st -> (
      match (Term.global st id).definition with
      | Term.Datatype d ->
          d.defined && d.indices = 0 && d.parameters = 4 && d.record && d.eta
          && Array.length d.projections = 2
      | _ -> false)
  | _ -> false
