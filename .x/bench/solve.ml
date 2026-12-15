(* A fresh ?m applied to every variable in its context is equated with an
   opaque type over those variables. The type and argument snapshots are built
   before timing; every operation validates the complete installed solution. *)
let pattern ?(permuted = false) width =
  let binder = Term.explicit "A" in
  let set = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
  let rec telescope count body =
    if count = 0 then body
    else telescope (count - 1) (Term.Pi (binder, set, body))
  in
  let rec lambdas count body =
    if count = 0 then body else lambdas (count - 1) (Term.Lam (binder, body))
  in
  let type_ = telescope width set in
  let arguments =
    List.init width (fun variable -> Term.VRigid (variable, []))
  in
  let arguments = if permuted then List.rev arguments else arguments in
  let spine =
    List.rev_map
      (fun argument -> Term.EApp { Term.operand_raw = argument })
      arguments
  in
  let body =
    List.init width Fun.id
    |> List.fold_left
         (fun head variable -> Term.App (head, Term.Var (width - variable - 1)))
         (Term.Def 5)
  in
  let expected =
    match lambdas width body with Term.Lam (_, body) -> body | _ -> body
  in
  let operation () =
    let core = Term.create ~max_metas:1 () in
    let opaque =
      Term.add_global core ~name:"opaque" ~type_
        ~type_value:(Eval.eval core [] type_) Term.Axiom
    in
    if opaque <> 5 then failwith "solver benchmark global identities changed";
    let meta = Term.fresh_meta core in
    Unify.equate core width
      (Term.VFlex (meta, spine))
      (Term.VDef (opaque, spine));
    match core.Term.metas.(meta).Term.solution with
    | Some (Term.VLam (_, closure))
      when Term.equal_terms closure.Term.body expected ->
        1
    | _ -> failwith "the pattern solver installed an incorrect solution"
  in
  Workloads.workload
    (Printf.sprintf
       (if permuted then "agda_solve_reverse_%d" else "agda_solve_%d")
       width)
    (fun iterations -> Stages.sum_operations (fun _ -> operation ()) iterations)
    (Array.make Workloads.variants 1)

let source () =
  let width = 32 in
  let output = Buffer.create 4096 in
  Buffer.add_string output
    "{-# OPTIONS --safe --without-K #-}\n\
     module implicit32 where\n\
     id : {A : Set} → A → A\n\
     id x = x\n\n\
     wide : ";
  for index = 0 to width - 1 do
    Printf.bprintf output "(A%d : Set) → " index
  done;
  Buffer.add_string output "A0 → A0\nwide ";
  for index = 0 to width - 1 do
    Printf.bprintf output "A%d " index
  done;
  Buffer.add_string output "x = id x\n";
  Buffer.contents output

let workloads () =
  let source = Source.of_string (source ()) in
  List.map (fun width -> pattern width) [ 8; 32; 128; 512 ]
  @ List.map (fun width -> pattern ~permuted:true width) [ 8; 32; 128; 512 ]
  @ [
      Workloads.workload "agda_implicit_32"
        (fun iterations ->
          Stages.sum_operations
            (fun _ -> Workloads.checked_declarations (Check.run source))
            iterations)
        (Array.make Workloads.variants 2);
    ]
