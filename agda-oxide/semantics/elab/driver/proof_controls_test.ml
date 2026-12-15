let describe, failf, contains = Test.(describe, failf, contains)

let () =
  describe "proof controls" @@ fun it ->
  let read path = In_channel.with_open_bin path In_channel.input_all in
  let check path text inspect =
    let syntax = Parse.parse (Lex.scan (Source.of_string text)) in
    let siblings =
      Proof_control.siblings path
      |> List.map (fun file ->
             let basename = Filename.basename file in
             let name = Filename.remove_extension basename in
             ( name,
               Check.Loaded
                 (basename, Source.of_string (read file), Check.No_library) ))
    in
    let load name =
      List.assoc_opt name siblings |> Option.value ~default:Check.Missing
    in
    List.iter
      (fun (name, eval_mode) ->
        inspect name
          (Check.from_syntax ~load ~eval_mode ~safe:true
             ~path:(Filename.basename path) syntax))
      Term.
        [
          ("reference", Reference);
          ("cached", Cached);
          ("native", Native);
          ("projection", Projection);
        ]
  in
  it "should check the unchanged specifications with every evaluator" (fun () ->
      List.iter
        (fun path ->
          check path (read path) (fun mode -> function
            | Ok _ -> ()
            | Error d -> failf "%s %s:%d: %s" mode path d.line d.message))
        Proof_control.files);
  List.iter
    (fun (case : Proof_control.t) ->
      it case.title (fun () ->
          let path = case.file in
          let text, line =
            match Proof_control.apply case (read path) with
            | Ok result -> result
            | Error message -> failf "%s: %s" path message
          in
          check path text (fun mode -> function
            | Ok _ -> failf "%s %s accepted %s" mode path case.title
            | Error { kind = Check.Typing; file = None; line = at; message; _ }
              when at = line && contains message case.reason ->
                ()
            | Error d ->
                failf "%s expected %s:%d: %s, got line %d: %s" mode path line
                  case.reason d.line d.message)))
    Proof_control.cases
