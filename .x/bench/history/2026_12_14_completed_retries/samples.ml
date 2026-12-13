let () =
  let input = In_channel.with_open_text Sys.argv.(1) In_channel.input_lines in
  let section = ref "" and fields = ref "" and charge = ref "" in
  let quoted = ref false in
  let flush () =
    if !section <> "" then
      Printf.printf "%s,%s,%s,%b\n" !section !fields !charge !quoted
  in
  print_endline
    "phase,fuel,origin,solved,metas,pending,family,native,caller,quote_shared";
  List.iter
    (fun line ->
      match String.split_on_char ' ' line with
      | "sample" :: fuel :: facts ->
          flush ();
          fields := String.concat "," (fuel :: facts);
          section :=
            if int_of_string fuel <= 426551680 then "later" else "early";
          quoted := false;
          charge := ""
      | "Called" :: "from" :: name :: _ ->
          if !charge = "" then charge := name;
          if name = "Eval.quote_shared" then quoted := true
      | _ -> ())
    input;
  flush ()
