(* Find the first relevant projection paired with [second] under eta. *)
let pair_first core id second =
  let data = (Term.constructor_info core id).Term.datatype in
  match (Term.global core data).Term.definition with
  | Term.Datatype
      {
        record = true;
        eta = true;
        defined = true;
        projections = [| first; last |];
        irrelevant = [| false; false |];
        _;
      }
    when last = second ->
      Some first
  | _ -> None

let eta_pair core id second = Option.is_some (pair_first core id second)

(* Only a separate argument for the exact projection can supply
   a copied head. Passing its owner does not establish this. *)
let rec supplied_head core index first = function
  | Term.App (f, arg) ->
      Term.tick core;
      (match arg with
      | Term.Proj (Term.Var x, 0, p) -> x = index && p = first
      | _ -> false)
      || supplied_head core index first f
  | _ -> false

(* A match on the last two components of [(x , y) , z] copies
   both from one earlier pair. That pair is already a parameter.
   Pass only the independent first projection to a fresh typed meta. *)
let copied_suffix core ~level ~bound ~env variable owner constructor nested
    source second fields =
  match fields with
  | [
   {
     Term.operand_raw =
       Term.VRigid (slot, [ Term.EProj (1, snd); Term.EProj (0, fst) ]);
   };
   {
     Term.operand_raw =
       Term.VRigid (self, [ Term.EProj (0, inner); Term.EProj (0, outer) ]);
   };
  ]
    when owner = self && slot = source && source >= 0 && source < owner
         && fst = outer
         && core.Term.operand_capture = None
         && (not (Eval.rewriting_active core))
         && pair_first core constructor second = Some outer
         && pair_first core nested snd = Some inner -> (
      Term.charge core (level - source);
      let i = level - 1 - source in
      match (List.nth env i).Term.operand_raw with
      | Term.VRigid (x, []) when x = source && List.nth bound i ->
          Term.Proj (Term.Proj (variable, 0, outer), 0, inner)
      | _ -> variable)
  | _ -> variable

(* A later split of [(p , q , refl , refl , rest)] may leave a
   prefix of arguments and the final field bound. Every newer argument
   must be an unchanged variable in that very tuple, in order. An
   additional binder or a repeated field keeps the original spine. *)
let split_fields core ~level ~env ~bound owner constructor =
  let width = level - 1 - owner in
  if
    width < 2 || width > 24
    || core.Term.operand_capture <> None
    || Eval.rewriting_active core
  then false
  else
    let bit x = 1 lsl (level - 1 - x) in
    let rec fields depth previous slots value =
      Term.tick core;
      match value with
      | Term.VCon (pair, [ tail; { Term.operand_raw = Term.VRigid (x, []) } ])
        when depth < 4 && pair = constructor && previous < x && x < level
             && slots land bit x <> 0 ->
          fields (depth + 1) x (slots lxor bit x) tail.Term.operand_raw
      | Term.VCon
          ( pair,
            [
              {
                Term.operand_raw =
                  Term.VCon
                    ( nested,
                      [
                        { Term.operand_raw = Term.VRigid (x, []) };
                        { Term.operand_raw = Term.VCon (p, []) };
                      ] );
              };
              { Term.operand_raw = Term.VCon (q, []) };
            ] ) -> (
          pair = constructor && nested = constructor && p = q && previous < x
          && x < level
          && slots = bit x
          && p >= 0 && p < core.global_count
          &&
          match (Term.global core p).Term.definition with
          | Term.Constructor { fields = 0; _ } -> true
          | _ -> false)
      | _ -> false
    in
    let rec collect slot slots bound env =
      Term.tick core;
      match (bound, env) with
      | false :: _, cell :: _ when slot = owner + 1 ->
          fields 0 slot slots cell.Term.operand_raw
      | false :: rest, _ :: tail when slot > owner + 1 ->
          collect (slot - 1) slots rest tail
      | true :: rest, { Term.operand_raw = Term.VRigid (x, []) } :: tail
        when slot > owner + 1 && x = slot ->
          collect (slot - 1) (slots lor bit x) rest tail
      | _ -> false
    in
    collect (level - 1) 0 bound env

(* A copied parameter and further constructor splits fix consecutive
   pair heads. Preserve the canonical free tail in the typed spine. *)
let parameter_tail core ~level ~env ~bound variable owner constructor depth
    source right : Term.term or_null =
  let copied x =
    x >= 0 && x < owner
    &&
    (Term.charge core (level - x);
     List.nth bound (level - 1 - x)
     &&
     match (List.nth env (level - 1 - x)).Term.operand_raw with
     | Term.VRigid (slot, []) -> slot = x
     | _ -> false)
  in
  (* A split can define later slots, such as both proofs of equality.
     Keep the whole pair under a new binder, including a hidden
     argument inserted for a projected function. *)
  let rec last_bound remaining slots =
    if remaining = 0 then true
    else
      match slots with
      | false :: rest ->
          Term.tick core;
          last_bound (remaining - 1) rest
      | _ -> false
  in
  let rec follow depth = function
    | Term.VCon
        ( nested,
          [
            { Term.operand_raw = Term.VRigid (_, [ _; _ ]) as tail };
            { Term.operand_raw = Term.VRigid (x, []) };
          ] )
      when depth = 1 && nested = constructor && x <> source
           && (last_bound (level - 1 - owner) bound
              || split_fields core ~level ~env ~bound owner constructor)
           && copied x ->
        follow 2 tail
    | Term.VCon (nested, [ tail; { Term.operand_raw = Term.VCon _ } ])
      when depth < 4 && nested = constructor ->
        follow (depth + 1) tail.Term.operand_raw
    | Term.VRigid (slot, Term.EProj (1, second) :: rest)
      when slot = owner
           && core.Term.operand_capture = None
           && (not (Eval.rewriting_active core))
           && eta_pair core constructor second
           && copied source ->
        let rec select term count = function
          | [] when count = 0 -> (This term : Term.term or_null)
          | Term.EProj (1, field) :: rest when count > 0 && field = second ->
              select (Term.Proj (term, 1, field)) (count - 1) rest
          | _ -> Null
        in
        select (Term.Proj (variable, 1, second)) (depth - 1) rest
    | _ -> Null
  in
  follow depth right

let rec tail_path core second count = function
  | [] -> count = 0
  | Term.EProj (1, p) :: rest when p = second && count > 0 ->
      Term.tick core;
      tail_path core second (count - 1) rest
  | _ -> false

(* When matching copied indices of two pairs, the source already
   supplies the fixed heads. Keep the exact free suffix of the second
   argument. A masked or refined source cannot supply the original pair. *)
let copied_heads core ~level ~bound ~env fn variable owner value =
  let ordinary () = Term.App (fn, variable) in
  match value with
  | Term.VCon
      ( constructor,
        [
          {
            Term.operand_raw =
              Term.VCon
                ( _,
                  [
                    _;
                    {
                      Term.operand_raw =
                        Term.VRigid (_, [ _; Term.EProj (1, second) ]);
                    };
                  ] );
          };
          { Term.operand_raw = Term.VRigid (source, [ Term.EProj (0, first) ]) };
        ] )
    when source >= 0 && source < owner
         && core.Term.operand_capture = None
         && (not (Eval.rewriting_active core))
         && pair_first core constructor second = Some first -> (
      let rec walk depth suffix = function
        | Term.VCon
            ( nested,
              [
                right;
                {
                  Term.operand_raw =
                    Term.VRigid (slot, Term.EProj (0, p) :: rest);
                };
              ] )
          when nested = constructor && slot = source && p = first && depth < 8
               && tail_path core second depth rest ->
            Term.tick core;
            walk (depth + 1)
              (Term.Proj (suffix, 1, second))
              right.Term.operand_raw
        | Term.VRigid (slot, rest)
          when owner = slot && depth >= 3 && tail_path core second depth rest ->
            Term.App (fn, suffix)
        | _ -> ordinary ()
      in
      Term.charge core (level - source);
      let index = level - 1 - source in
      match (List.nth env index).Term.operand_raw with
      | Term.VRigid (x, []) when x = source && List.nth bound index ->
          walk 0 variable value
      | _ -> ordinary ())
  | _ -> ordinary ()

(* The index of a witness may be an earlier projection already passed
   to the meta. Its other argument must be a fresh bound variable.
   Only drop the witness if the exact free suffix follows it. *)
let projected_argument core ~level ~bound owner first second index = function
  | Term.VCon
      ( _,
        [
          { Term.operand_raw = Term.VRigid (x, []) };
          { Term.operand_raw = Term.VRigid (source, Term.EProj (0, p) :: rest) };
        ] )
    when source = owner && p = first && x > owner && x < level
         && tail_path core second index rest ->
      Term.charge core (level - x);
      List.nth bound (level - 1 - x)
  | _ -> false

let projected_witness core ~level ~bound owner first second index depth =
  function
  | [ { Term.operand_raw = Term.VRigid (slot, suffix) }; left ] ->
      slot = owner
      && tail_path core second depth suffix
      && projected_argument core ~level ~bound owner first second index
           left.Term.operand_raw
  | _ -> false

(* Splitting [View t u] in [(a , t , u , rest)] can fix both
   indices to the same constructor applied to fresh variables, with
   an optional shared outer index. Only pass the original projection
   of [rest]. The caller handles [a] separately. *)
let view_tail core ~level ~bound variable owner constructor tail =
  let bound_slot x =
    x >= 0 && x < level
    &&
    (Term.charge core (level - x);
     List.nth bound (level - 1 - x))
  in
  let index (cell : Term.operand) =
    match cell.operand_raw with
    | Term.VCon (id, { Term.operand_raw = Term.VRigid (x, []) } :: rest)
      when x > owner && bound_slot x -> (
        match rest with
        | [] -> Some (id, x, None)
        | [ { Term.operand_raw = Term.VRigid (k, []) } ]
          when k < owner && bound_slot k ->
            Some (id, x, Some k)
        | _ -> None)
    | _ -> None
  in
  match tail with
  | Term.VCon (nested, [ right; left ])
    when nested = constructor
         && core.Term.operand_capture = None
         && not (Eval.rewriting_active core) -> (
      match right.Term.operand_raw with
      | Term.VCon
          ( pair,
            [
              {
                Term.operand_raw =
                  Term.VRigid (slot, Term.EProj (1, second) :: rest);
              };
              next;
            ] )
        when pair = constructor && slot = owner
             && eta_pair core constructor second
             && tail_path core second 2 rest -> (
          match (index left, index next) with
          | Some (id, x, a), Some (other, y, b)
            when id = other && x <> y && a = b ->
              let tail term = Term.Proj (term, 1, second) in
              Some (second, tail (tail (tail variable)))
          | _ -> None)
      | _ -> None)
  | _ -> None

(* An indexed split can fix the first head and a later witness
   with constructors over the other bound variables. Keep the free
   projections between them and the exact suffix after the witness.
   Abandon the entire decomposition on an unfamiliar component. *)
let indexed_tail core ~level ~bound fn variable owner constructor args tail =
  let ordinary () = Term.App (fn, variable) in
  let rigid (arg : Term.operand) =
    Term.tick core;
    match arg.operand_raw with
    (* An equality split can have replaced an index by a closed tag. *)
    | Term.VCon (_, []) -> true
    | Term.VRigid (x, []) when x >= 0 && x < level && x <> owner ->
        Term.charge core (level - x);
        List.nth bound (level - 1 - x)
    | _ -> false
  in
  let nested_indices () =
    List.for_all
      (fun (arg : Term.operand) ->
        Term.tick core;
        match arg.operand_raw with
        | Term.VCon (_, (_ :: _ as fields)) -> List.for_all rigid fields
        | _ -> false)
      args
  in
  (* Count the leading indices up to the first free field. Each
     index must have a corresponding constructor after the free run. *)
  let rec indices depth = function
    | Term.VCon (id, [ right; left ]) when depth < 8 && id = constructor -> (
        Term.tick core;
        match left.Term.operand_raw with
        | Term.VRigid
            (slot, Term.EProj (0, first) :: Term.EProj (1, second) :: _)
          when slot = owner && pair_first core constructor second = Some first
          ->
            Some (depth, first, second)
        | Term.VCon _ -> indices (depth + 1) right.Term.operand_raw
        | _ -> None)
    | _ -> None
  in
  if core.Term.operand_capture <> None || Eval.rewriting_active core then
    ordinary ()
  else
    match indices 1 tail with
    | Some (count, first, second) when List.for_all rigid args ->
        let rec walk depth remaining acc prefix = function
          | Term.VCon (id, [ right; left ]) when id = constructor && depth < 8
            -> (
              Term.tick core;
              let next = Term.Proj (prefix, 1, second) in
              match left.Term.operand_raw with
              | Term.VRigid (slot, Term.EProj (0, p) :: rest)
                when remaining = count && slot = owner && p = first
                     && tail_path core second depth rest ->
                  walk (depth + 1) remaining
                    (Term.App (acc, Term.Proj (prefix, 0, first)))
                    next right.Term.operand_raw
              | Term.VCon (_, (_ :: _ as fields)) when List.for_all rigid fields
                -> (
                  let remaining =
                    if depth < count then remaining else remaining - 1
                  in
                  if remaining > 0 then
                    walk (depth + 1) remaining acc next right.Term.operand_raw
                  else
                    match right.Term.operand_raw with
                    | Term.VRigid (slot, rest)
                      when slot = owner
                           && tail_path core second (depth + 1) rest ->
                        Term.App (acc, next)
                    | Term.VCon (nested, fields)
                      when depth + 2 <= 8
                           && nested = constructor && depth > count
                           && projected_witness core ~level ~bound owner first
                                second count (depth + 2) fields ->
                        Term.App (acc, Term.Proj (next, 1, second))
                    | _ -> ordinary ())
              | _ -> ordinary ())
          | _ -> ordinary ()
        in
        walk 1 count fn (Term.Proj (variable, 1, second)) tail
    | Some (1, first, second) when nested_indices () ->
        (* Splitting a view of two endpoints can fix both witnesses
          while leaving the endpoints and the intervening fields free. *)
        let rec free depth acc prefix = function
          | Term.VCon (id, [ right; left ]) when id = constructor && depth <= 6
            -> (
              Term.tick core;
              let next = Term.Proj (prefix, 1, second) in
              match (left.Term.operand_raw, right.Term.operand_raw) with
              | Term.VRigid (slot, Term.EProj (0, p) :: rest), tail
                when slot = owner && p = first
                     && tail_path core second depth rest ->
                  free (depth + 1)
                    (Term.App (acc, Term.Proj (prefix, 0, first)))
                    next tail
              | witness, Term.VCon (nested, fields)
                when depth > 2 && nested = constructor
                     && projected_argument core ~level ~bound owner first second
                          1 witness
                     && projected_witness core ~level ~bound owner first second
                          2 (depth + 2) fields ->
                  Term.App (acc, Term.Proj (next, 1, second))
              | _ -> ordinary ())
          | _ -> ordinary ()
        in
        free 1 fn (Term.Proj (variable, 1, second)) tail
    | _ -> (
        match view_tail core ~level ~bound variable owner constructor tail with
        | Some (_, suffix) when nested_indices () -> Term.App (fn, suffix)
        | _ -> ordinary ())

(* A refinement can leave [p.fst] and either head or tail of [p.snd]
   independent. Pass the surviving heads and any free tail after a copied index.
   Existing metas retain their original argument list. *)
let apply core ~level ~env ~bound fn variable owner constructor first fields =
  let head = Term.App (fn, Term.Proj (variable, 0, first)) in
  match fields with
  | [
   {
     Term.operand_raw =
       Term.VCon
         ( nested,
           [
             {
               Term.operand_raw =
                 Term.VRigid
                   (slot, [ Term.EProj (1, tail); Term.EProj (1, second) ]);
             };
             { Term.operand_raw = Term.VLam _ };
           ] );
   };
   _;
  ]
    when slot = owner
         && core.Term.operand_capture = None
         && (not (Eval.rewriting_active core))
         && pair_first core constructor second = Some first
         && eta_pair core nested tail ->
      Term.App (head, Term.Proj (Term.Proj (variable, 1, second), 1, tail))
  | [
   {
     Term.operand_raw =
       Term.VCon
         ( nested,
           [
             { Term.operand_raw = Term.VCon (third, args) };
             {
               Term.operand_raw =
                 Term.VRigid
                   (slot, [ Term.EProj (0, next); Term.EProj (1, second) ]);
             };
           ] );
   };
   _;
  ]
    when slot = owner && nested = constructor && next = first
         && core.Term.operand_capture = None
         && (not (Eval.rewriting_active core))
         && pair_first core constructor second = Some first -> (
      let heads =
        Term.App (head, Term.Proj (Term.Proj (variable, 1, second), 0, first))
      in
      match args with
      (* A copied field of an earlier bound parameter is already available
         through that parameter. Keep only the original free suffix. *)
      | [
          ({ Term.operand_raw = Term.VRigid _ } as right);
          { Term.operand_raw = Term.VRigid (source, [ Term.EProj _ ]) };
        ]
      | [ right; { Term.operand_raw = Term.VRigid (source, []) } ]
        when third = constructor -> (
          let tail =
            parameter_tail core ~level ~env ~bound variable owner constructor 3
              source right.Term.operand_raw
          in
          match tail with Null -> heads | This tail -> Term.App (heads, tail))
      | [
       {
         Term.operand_raw =
           Term.VCon
             (fourth, [ right; { Term.operand_raw = Term.VRigid (source, []) } ]);
       };
       {
         Term.operand_raw =
           Term.VRigid
             ( slot,
               [
                 Term.EProj (0, left);
                 Term.EProj (1, middle);
                 Term.EProj (1, root);
               ] );
       };
      ]
        when third = constructor && fourth = constructor && owner = slot
             && left = first && middle = second && root = second -> (
          (* After matching the fourth head, the next index can be
             inferred through the remaining tail. Keep its three
             independent predecessors in order. *)
          match
            parameter_tail core ~level ~env ~bound variable owner constructor 4
              source right.Term.operand_raw
          with
          | Null -> heads
          | This tail ->
              let prefix =
                Term.Proj (Term.Proj (variable, 1, second), 1, second)
              in
              Term.App (Term.App (heads, Term.Proj (prefix, 0, first)), tail))
      | _ ->
          (* A witness for the first free index can follow a sequence of
             independent heads. Keep those heads and the remaining tail. *)
          let rec walk depth acc prefix id fields =
            Term.tick core;
            match fields with
            | [
             { Term.operand_raw = Term.VCon (id', args') };
             {
               Term.operand_raw = Term.VRigid (slot, Term.EProj (0, p) :: rest);
             };
            ]
              when id = constructor && depth < 7 && owner = slot && first = p
                   && tail_path core second depth rest ->
                walk (depth + 1)
                  (Term.App (acc, Term.Proj (prefix, 0, first)))
                  (Term.Proj (prefix, 1, second))
                  id' args'
            | _
              when id = constructor
                   && projected_witness core ~level ~bound owner first second 0
                        (depth + 1) fields ->
                Term.App (acc, Term.Proj (prefix, 1, second))
            | _ -> heads
          in
          let prefix = Term.Proj (Term.Proj (variable, 1, second), 1, second) in
          walk 2 heads prefix third args)
  (* After [refl] fixes [t] in [(a , t , rest)], solving the
     next equality can still require a projection of [rest]. *)
  | [
   {
     Term.operand_raw =
       Term.VCon
         ( nested,
           [
             {
               Term.operand_raw =
                 Term.VRigid (_, Term.EProj (1, second) :: _) as tail;
             };
             { Term.operand_raw = Term.VRigid (source, []) };
           ] );
   };
   _;
  ]
    when nested = constructor && pair_first core constructor second = Some first
    -> (
      match
        parameter_tail core ~level ~env ~bound variable owner constructor 2
          source tail
      with
      | This suffix -> Term.App (head, suffix)
      | Null -> head)
  | [ right; _ ] -> (
      match
        view_tail core ~level ~bound variable owner constructor
          right.Term.operand_raw
      with
      | Some (second, suffix)
        when pair_first core constructor second = Some first ->
          Term.App (head, suffix)
      | _ -> head)
  | _ -> head
