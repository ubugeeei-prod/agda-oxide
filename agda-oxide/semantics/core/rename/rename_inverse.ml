include Rename_positions
include Rename_families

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

(* Only contract a literal application of an outer variable or its
   projection to the fresh binder. Inversion still checks for overlap. *)
let pattern_argument st argument =
  match Eval.force st argument with
  | Term.VLam
      ( {
          visibility = Term.Explicit;
          erased = false;
          flat = false;
          irrelevant = false;
          tactic = None;
          transport_levels = Term.Unknown_levels | Term.Closed_levels _;
          _;
        },
        { env; body = Term.App (fn, Term.Var 0) } ) as value
    when st.operand_capture = None && not (Eval.rewriting_active st) -> (
      match fn with
      | Term.Var n when n > 0 -> (
          Term.charge st n;
          match Eval.read_cell st env (n - 1) with
          | Term.VRigid (_, []) as x -> x
          | _ -> value)
      | Term.Proj (Term.Var n, field, id) when n > 0 && field >= 0 -> (
          Term.charge st n;
          match Eval.read_cell st env (n - 1) with
          | Term.VRigid (receiver, []) ->
              Term.VRigid (receiver, [ Term.EProj (field, id) ])
          | _ -> value)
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

(* An empty eta record can end a vector of nested pairs, directly
   or under a single lift. Neither form contributes variables. *)
let eta_constructor st id fields =
  let c = Term.constructor_info st id in
  c.fields = fields
  && Term.eta_record st c.datatype
  &&
  let r = Term.datatype_info st c.datatype in
  r.defined
  && Array.length r.projections = fields
  && Array.length r.constructors = 1
  && r.constructors.(0) = id

(* The outer field has already been forced. Look inside raw pairs
   beyond it only without capture or rewrite rules. Require the same
   eta constructor and distinct bare leaves throughout. Limit breadth
   too since every leaf checks the inverse built so far. *)
let rec invert_pair st domain constructor (map @ local) remaining path value
    = exclave_
  match value with
  | Term.VCon (id, []) when eta_constructor st id 0 -> Some (map, remaining)
  | Term.VCon (id, [ { operand_raw = Term.VCon (unit, []) } ])
    when eta_constructor st id 1 && eta_constructor st unit 0 ->
      Some (map, remaining)
  | Term.VRigid (variable, []) when free_variable variable map ->
      Some ((variable, field_position domain path) :: map, remaining)
  | Term.VCon (id, [ right; left ])
    when id = constructor && remaining > 0
         && path < (1 lsl pair_depth) - 2
         && (path < 2
            || (st.operand_capture = None && not (Eval.rewriting_active st)))
    -> (
      Term.tick st;
      match
        invert_pair st domain constructor map (remaining - 1) (child path 1)
          (Eval.force_operand st right)
      with
      | None -> None
      | Some (map, remaining) ->
          invert_pair st domain constructor map remaining (child path 0)
            (Eval.force_operand st left))
  | _ -> None

(* Map each pattern key to its argument position. *)
let rec invert_spine st target spine = exclave_
  match spine with
  | [] -> Some (0, [])
  | Term.EApp argument :: rest -> (
      let argument = Eval.force_operand st argument in
      match invert_spine st target rest with
      | None -> None
      | Some (domain, map) -> (
          match pattern_argument st argument with
          | Term.VRigid (variable, []) when free_variable variable map ->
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
            when free_field variable field map ->
              Some (domain + 1, (projected_key variable field, domain) :: map)
          | Term.VRigid
              (variable, [ Term.EProj (outer, _); Term.EProj (inner, _) ])
            when free_nested_field variable inner outer map ->
              Some (domain + 1, (nested_key variable inner outer, domain) :: map)
          | Term.VRigid (variable, (_ :: _ :: _ :: _ as fields))
            when st.operand_capture = None && not (Eval.rewriting_active st) ->
              let path = path_code binary_depth fields in
              if free_path variable path map then
                Some (domain + 1, (deep_key variable path, domain) :: map)
              else None
          | Term.VCon (constructor, fields)
            when let data =
                   (Term.constructor_info st constructor).Term.datatype
                 in
                 Term.eta_record st data
                 && not
                      (Array.exists Fun.id
                         (Term.datatype_info st data).Term.irrelevant) ->
              invert_record st target map domain constructor fields
          | Term.VDef (head, _) when head = Term.erased ->
              (* An irrelevant argument cannot be matched on and any value
                 can stand for it, so it is not inverted: the solution
                 ignores it. Upstream also keeps an irrelevant variable for
                 irrelevant uses in the solution; agx does not, so such a
                 solution escapes the scope and stays unsolved. *)
              Some (domain + 1, map)
          | _ -> None))
  | Term.EProj _ :: _ -> None

(* A record in the parameter at [domain]: a refined pair whose source is a
   variable, or else a constructor over distinct patterns. *)
and invert_record st target (map @ local) domain constructor fields = exclave_
  match refined_eta_source st constructor fields with
  | This source when free_variable source map ->
      Some
        ( domain + 1,
          (record_key domain, constructor)
          :: (projected_key source 0, field_position domain 0)
          :: (nested_key source 1 1, nested_field_position domain 1 1)
          :: map )
  | This _ -> None
  | Null -> (
      match invert_fields st target map domain constructor fields with
      | Some map -> Some (domain + 1, (record_key domain, constructor) :: map)
      | None -> None)

(* The fields of a record constructor in the parameter at [domain], last
   field first: each a distinct variable, or a projection or a projection
   of a projection of one, that no other argument mentions. The unique
   constructor of a fieldless eta record contributes no variables. *)
and invert_fields st target (initial @ local) domain constructor fields
    = exclave_
  let count = List.length fields in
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
            match invert_pair st domain constructor map 64 index pair with
            | None -> None
            | Some (map, _) -> go map reused_projection (index - 1) rest)
        | Term.VCon (id, []) when eta_constructor st id 0 ->
            go map reused_projection (index - 1) rest
        | Term.VRigid (variable, []) when free_variable variable map ->
            next variable
        | Term.VRigid (variable, [ Term.EProj (inner, _) ])
          when free_field variable inner map ->
            next (projected_key variable inner)
        | Term.VRigid
            (variable, [ Term.EProj (outer, _); Term.EProj (inner, _) ])
          when free_nested_field variable inner outer map ->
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
