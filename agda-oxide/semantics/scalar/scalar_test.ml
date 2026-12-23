let describe, raises, fail = Test.(describe, raises, fail)

let () =
  describe "scalar" @@ fun it ->
  let check source =
    match
      Check.run ~path:"demo.agda"
        (Source.of_string ("module demo where\n" ^ source))
    with
    | Ok checked -> checked
    | Error error -> fail error.message
  in
  let entry checked target =
    let rec find id =
      if id = Check.Hir.global_count checked then fail ("missing " ^ target)
      else if String.equal (Check.Hir.global_name checked id) target then id
      else find (id + 1)
    in
    find Check.Hir.first_definition
  in
  let refuses reason action =
    raises
      ~expected:(Printf.sprintf "Scalar.Refused (Unsupported %S)" reason)
      ~matches:(function
        | Scalar.Refused (Scalar.Unsupported message) ->
            String.equal message reason
        | _ -> false)
      action
  in
  it "should refuse globals outside the checked HIR" (fun () ->
      let checked = check "" in
      List.iter
        (fun id ->
          refuses "global outside the checked HIR" (fun () ->
              match Scalar.definition checked id with _ -> ()))
        [ Check.Hir.first_definition - 1; Check.Hir.global_count checked ]);
  it "should refuse references that do not precede their owner" (fun () ->
      Scalar.earlier ~owner:3 2;
      List.iter
        (fun id ->
          refuses "reference must precede its caller" (fun () ->
              Scalar.earlier ~owner:3 id))
        [ 3; 4 ]);
  Layouts_test.register ~check ~entry ~refuses it;
  Natural_program_test.register ~check ~entry ~refuses it
