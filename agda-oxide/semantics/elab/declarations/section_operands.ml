(* The written arguments of a module application. *)

(* A closed operator, such as [ n ], occupies one argument even when
   other arguments follow. An inert head keeps the module name out of
   operator resolution. Reject a reading that takes it as an operand. *)
let read e ctx (atoms : Parse.expr list) =
  match atoms with
  | [] -> []
  | [ atom ] -> [ Mixfix.Leaf atom ]
  | first :: _ -> (
      List.iter (fun _ -> Term.tick e.Session.core) atoms;
      let head =
        { Parse.first = first.first; last = first.first; form = Underscore }
      in
      let tails = Operators.qualified_tails e atoms in
      let atoms = head :: atoms in
      (* A standalone name may also be an infix part. Only complete
         readings that keep the head are alternatives here. *)
      let select chosen = function
        | Mixfix.Apply (Mixfix.Leaf found, arguments) when found == head -> (
            match chosen with
            | None -> Some arguments
            | Some _ -> Session.fail e first.first "ambiguous module arguments")
        | _ -> chosen
      in
      try
        let tokens =
          List.map (Operators.classify ~tails ~sections:true e ctx) atoms
          |> Array.of_list
        in
        let chosen =
          match Mixfix.resolve tokens with
          | Ok tree -> select None tree
          | Error _ -> None
        in
        match
          List.fold_left select chosen
            (Operators.readings ~tails ~sections:true e ctx atoms)
        with
        | Some arguments -> arguments
        | None -> Session.fail e first.first "could not parse module arguments"
      with Mixfix.Resource_exhausted ->
        raise (Term.Resource_exhausted Term.Steps))
