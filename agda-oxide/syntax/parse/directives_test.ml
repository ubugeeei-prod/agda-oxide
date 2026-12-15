let describe, equal_string, require, failf =
  Test.(describe, equal_string, require, failf)

let () =
  describe "directives" @@ fun it ->
  (* Spell the parsed directive with lists of one kind joined, then count the
     tokens it left for the caller. *)
  let directive text =
    let cursor = Cursor.cursor_of (Lex.scan (Source.of_string text)) in
    let directive = Directives.directive cursor in
    let spelling = Lex.text cursor.tokens in
    let item (item : Concrete.item) =
      (if item.module_ then "module " else "") ^ spelling item.name
    in
    let rename (rename : Concrete.rename) =
      item rename.from ^ " to " ^ spelling rename.to_
    in
    let clause keyword spell = function
      | [] -> []
      | items ->
          [ keyword ^ " (" ^ String.concat "; " (List.map spell items) ^ ")" ]
    in
    String.concat " "
      (List.concat
         [
           (match directive.using with
           | Some [] -> [ "using ()" ]
           | Some items -> clause "using" item items
           | None -> []);
           clause "hiding" item directive.hiding;
           clause "renaming" rename directive.renaming;
           List.map spelling directive.public_keywords;
           [ Printf.sprintf "rest %d" (cursor.count - cursor.position) ];
         ])
  in
  it "should read no directive as opening everything" (fun () ->
      equal_string ~expected:"rest 0" (directive "");
      (* What is not a directive is left for the caller. *)
      equal_string ~expected:"rest 2" (directive "where x"));
  it "should keep the names of each directive in order" (fun () ->
      equal_string
        ~expected:
          "using (x; module M) hiding (y) renaming (z to w) public rest 0"
        (directive "using (x; module M) hiding (y) renaming (z to w) public"));
  it "should read an empty using as opening nothing" (fun () ->
      equal_string ~expected:"using () rest 0" (directive "using ()");
      equal_string ~expected:"rest 0" (directive "hiding ()"));
  it "should join the directives of one kind in order" (fun () ->
      equal_string ~expected:"using (a; c) hiding (b; d) rest 0"
        (directive "using (a) hiding (b) using (c) hiding (d)");
      equal_string
        ~expected:"renaming (a to b; module M to N) public public rest 0"
        (directive "renaming (a to b; module M to N) public public"));
  it "should retain the associativity and fractional precedence of a rename"
    (fun () ->
      let cursor =
        Cursor.cursor_of
          (Lex.scan (Source.of_string "renaming (f to infixr -0.5 _⋆_)"))
      in
      match (Directives.directive cursor).renaming with
      | [ { fixity = Some { associativity = Right; level; token }; _ } ] ->
          Test.assert_eq ~expected:(-0.5) level;
          equal_string ~expected:"infixr" (Lex.text cursor.tokens token)
      | _ -> failf "lost the fixity override");
  it "should refuse malformed directives" (fun () ->
      let rejects text fragment =
        match directive text with
        | _ -> failf "accepted %S" text
        | exception Concrete.Error { message; _ } ->
            require
              (String.length fragment <= String.length message
              && String.sub message 0 (String.length fragment) = fragment)
              (Printf.sprintf "expected %S, got %S" fragment message)
      in
      rejects "using x" "expected";
      rejects "using (x y)" "expected";
      rejects "renaming (x)" "expected";
      rejects "renaming (x to infixl nope y)" "invalid fixity level";
      rejects "renaming (x to infix)" "expected a fixity level")
