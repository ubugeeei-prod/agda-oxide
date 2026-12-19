(* The body of an inferred family can live in Set (i ⊔ j ⊔ m) when
   its result must live in Set m. An earlier equation may already bound
   the same maximum by i ⊔ j. Only combine that equation with evidence
   from checking a solution. Keep ordinary level comparisons unchanged. *)
let infer core level inferred expected =
  let split = function
    | Term.VLevel (0, [ (a, 0); (b, 0); (c, 0) ]) -> (
        match (a, b, c) with
        | (Term.VFlex _ as m), Term.VRigid (x, []), Term.VRigid (y, [])
        | Term.VRigid (x, []), (Term.VFlex _ as m), Term.VRigid (y, [])
        | Term.VRigid (x, []), Term.VRigid (y, []), (Term.VFlex _ as m) ->
            Some (m, x, y)
        | _ -> None)
    | _ -> None
  in
  match (split (Eval.force core inferred), Eval.force core expected) with
  | Some (m, x, y), (Term.VFlex (id, args) as target) when x <> y ->
      let rec slots limit a b = function
        | [] -> a && b
        | Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: rest
          when i >= 0 && i < limit ->
            Term.tick core;
            slots i (a || x = i) (b || y = i) rest
        | _ -> false
      in
      let same = function
        | Term.VFlex (n, spine) when id = n ->
            List.equal
              (fun a b ->
                Term.tick core;
                match (a, b) with
                | ( Term.EApp { Term.operand_raw = Term.VRigid (i, []) },
                    Term.EApp { Term.operand_raw = Term.VRigid (j, []) } ) ->
                    i = j
                | _ -> false)
              args spine
        | _ -> false
      in
      let pair a b = (a = x && b = y) || (a = y && b = x) in
      let upper total = function
        | Term.VLevel (0, [ (Term.VRigid (a, []), 0); (Term.VRigid (b, []), 0) ])
          when pair a b -> (
            match split total with
            | Some (n, i, j) -> pair i j && same n
            | _ -> false)
        | _ -> false
      in
      let rec search fuel = function
        | [] -> false
        | _ when fuel = 0 -> false
        | (q : Term.postponed) :: rest ->
            Term.tick core;
            ((not q.guarded) && (upper q.left q.right || upper q.right q.left))
            || search (fuel - 1) rest
      in
      if slots level false false args && same m && search 32 core.postponed then
        ignore
          (Unify.try_equate core level target
             (Term.VLevel
                (0, [ (Term.VRigid (x, []), 0); (Term.VRigid (y, []), 0) ])))
  | _ -> ()
