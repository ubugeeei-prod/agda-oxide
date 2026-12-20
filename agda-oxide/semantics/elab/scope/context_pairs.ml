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

(* A copied parameter and further constructor splits fix consecutive
   pair heads. Preserve the canonical free tail in the typed spine. *)
let parameter_tail core ~level ~env ~bound variable owner constructor depth
    source right : Term.term or_null =
  let rec follow depth = function
    | Term.VCon (nested, [ tail; { Term.operand_raw = Term.VCon _ } ])
      when depth < 4 && nested = constructor ->
        follow (depth + 1) tail.Term.operand_raw
    | Term.VRigid (slot, Term.EProj (1, second) :: rest)
      when slot = owner && source >= 0 && source < owner
           && core.Term.operand_capture = None
           && (not (Eval.rewriting_active core))
           && eta_pair core constructor second
           && List.nth bound (level - 1 - source) -> (
        let rec select term count = function
          | [] when count = 0 -> (This term : Term.term or_null)
          | Term.EProj (1, field) :: rest when count > 0 && field = second ->
              select (Term.Proj (term, 1, field)) (count - 1) rest
          | _ -> Null
        in
        match (List.nth env (level - 1 - source)).Term.operand_raw with
        | Term.VRigid (slot, []) when slot = source ->
            select (Term.Proj (variable, 1, second)) (depth - 1) rest
        | _ -> Null)
    | _ -> Null
  in
  follow depth right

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
      | _ -> heads)
  | _ -> head
