(* Whether two spines apply the same variables. *)
let same_variables core xs ys =
  List.equal
    (fun x y ->
      Term.tick core;
      match (x, y) with
      | ( Term.EApp { Term.operand_raw = Term.VRigid (i, []) },
          Term.EApp { Term.operand_raw = Term.VRigid (j, []) } ) ->
          i = j
      | _ -> false)
    xs ys

(* Whether the metavariable is open and at least as recent as [first]. *)
let available core first id =
  Term.meta_birth core id >= first
  && not (Term.meta_solved core id || Term.meta_frozen core id)

let verify core (equation : Term.postponed) =
  Unify.resume core equation (fun () ->
      if
        not (Unify.convertible core equation.level equation.left equation.right)
      then raise Term.Mismatch)

(* Solve levels under the binders of [equation]. Each assignment gives a
   metavariable, its application and the level to equate that with. Keep
   them only if every metavariable is solved, [check] accepts the witnesses
   and the equation then holds. *)
let commit core (equation : Term.postponed) assignments ~check =
  Unify.trial ~commit:true core (fun () ->
      Unify.resume core equation (fun () ->
          List.iter
            (fun (_, hole, level) ->
              Unify.equate core equation.level hole level)
            assignments);
      if
        not
          (List.for_all
             (fun (meta, _, _) -> Term.meta_solved core meta)
             assignments)
      then raise Term.Mismatch;
      check ();
      verify core equation)
  = Unify.Fits
