let apply = List.fold_left (fun term argument -> Term.App (term, argument))
let repeat count value = List.init count (fun _ -> value)

let workload st scenario =
  let set = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
  let add name definition =
    let id =
      Term.add_global st ~name ~type_:set ~type_value:Term.set_zero definition
    in
    Term.Def id
  in
  let function_ = add "f" Term.Axiom in
  let x = Term.var 0 in
  match scenario with
  | "plain" ->
      let argument = apply function_ (repeat 16 x) in
      let shown = " (f" ^ String.concat "" (repeat 16 " x") ^ ")" in
      ( apply function_ (repeat 12 argument),
        "f" ^ String.concat "" (repeat 12 shown) )
  | "mixfix" ->
      let plus = add "_+_" Term.Axiom in
      let argument = apply plus [ set; x; x ] in
      ( apply function_ (repeat 24 argument),
        "f" ^ String.concat "" (repeat 24 " (x + x)") )
  | "path" ->
      let path_app = add "primPApp" (Term.Primitive Term.Path_apply) in
      let argument = apply path_app [ set; set; set; set; function_; x; x ] in
      ( apply function_ (repeat 24 argument),
        "f" ^ String.concat "" (repeat 24 " (f x x)") )
  | "leaf" -> (set, "Set")
  | _ -> invalid_arg "fixture: plain, mixfix, path, or leaf"

let () =
  let scenario = Sys.argv.(1) in
  let iterations = int_of_string Sys.argv.(2) in
  if iterations < 1 then invalid_arg "iterations must be positive";
  let st = Term.create () in
  let term, expected = workload st scenario in
  let render () = Print.print st [ "x" ] term in
  if not (String.equal expected (render ())) then failwith "rendering changed";
  for _ = 1 to 1_000 do
    ignore (Sys.opaque_identity (render ()))
  done;
  Gc.full_major ();
  let allocation = Gc.allocated_bytes () in
  let time = Sys.time () in
  let last = ref "" in
  for _ = 1 to iterations do
    last := Sys.opaque_identity (render ())
  done;
  let cpu_ns = (Sys.time () -. time) *. 1e9 in
  let allocated = Gc.allocated_bytes () -. allocation in
  if not (String.equal expected !last) then failwith "rendering changed";
  Printf.printf "%s,%d,%.0f,%.0f,%d\n" scenario iterations cpu_ns allocated
    (String.length !last)
