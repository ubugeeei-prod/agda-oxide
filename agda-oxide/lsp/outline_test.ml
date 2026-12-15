let describe, equal_int, raises = Test.(describe, equal_int, raises)
let fail, assert_eq = Test.(fail, assert_eq)

let () =
  describe "outline" @@ fun it ->
  let field value name = Option.get (Json.member value name) in
  let int_field value name = Option.get (Json.integer (field value name)) in
  let outline text =
    let workspace = Workspace.create () in
    let document =
      Workspace.open_document workspace ~uri:"file:///a.agda" ~version:1
        (Source.of_string text)
    in
    match Outline.symbols document with
    | Json.Array symbols ->
        List.map
          (fun symbol ->
            let name =
              match field symbol "name" with
              | Json.String name -> name
              | _ -> fail "a symbol name is not a string"
            in
            (name, int_field symbol "kind"))
          symbols
    | _ -> fail "the outline is not an array"
  in
  let show symbols =
    let symbol (name, kind) = Printf.sprintf "%s:%d" name kind in
    "[" ^ String.concat "; " (List.map symbol symbols) ^ "]"
  in
  let equal expected actual = assert_eq ~show ~expected actual in
  it "should list signatures as functions" (fun () ->
      equal
        [ ("id", 12); ("a", 12); ("b", 12) ]
        (outline
           "id : (A : Set) → A → A\nid A x = x\na b : Set₁\na = Set\nb = Set\n"));
  it "should list datatypes with their constructors" (fun () ->
      equal
        [
          ("ℕ", 10);
          ("zero", 9);
          ("suc", 9);
          ("Colour", 10);
          ("red", 9);
          ("green", 9);
        ]
        (outline
           "data ℕ : Set where\n\
           \  zero : ℕ\n\
           \  suc : ℕ → ℕ\n\
            data Colour : Set where\n\
           \  red green : Colour\n"));
  it "should list records with their constructor and fields" (fun () ->
      equal
        [ ("Pair", 10); ("_,_", 9); ("fst", 8); ("snd", 8) ]
        (outline
           "record Pair (A B : Set) : Set where\n\
           \  constructor _,_\n\
           \  field\n\
           \    fst : A\n\
           \    snd : B\n"));
  it "should list instance constructors in declaration order" (fun () ->
      equal
        [
          ("Unit", 10);
          ("unit", 9);
          ("Flag", 10);
          ("marked", 9);
          ("clear", 9);
          ("Nested", 10);
          ("nested", 9);
        ]
        (outline
           "record Unit : Set where\n\
           \  instance constructor unit\n\
            data Flag : Set where\n\
           \  instance\n\
           \    marked : Flag\n\
           \  clear : Flag\n\
            data Nested : Set where\n\
           \  instance\n\
           \    instance\n\
           \      nested : Nested\n"));
  it "should enter modules and blocks in source order" (fun () ->
      equal
        [
          ("a", 12);
          ("M", 2);
          ("x", 12);
          ("N", 2);
          ("y", 12);
          ("p", 12);
          ("z", 12);
        ]
        (outline
           "a : Set₁\n\
            a = Set\n\
            module M where\n\
           \  x : Set₁\n\
           \  x = Set\n\
           \  module N where\n\
           \    y : Set₁\n\
           \    y = Set\n\
            private\n\
           \  p : Set₁\n\
           \  p = Set\n\
            z : Set₁\n\
            z = Set\n"));
  it "should point symbols at the declared name" (fun () ->
      let workspace = Workspace.create () in
      let uri = "file:///a.agda" in
      let document =
        Workspace.open_document workspace ~uri ~version:1
          (Source.of_string "x : Set₁\nx = Set\n")
      in
      match Outline.symbols document with
      | Json.Array (first :: _) ->
          let location = field first "location" in
          assert_eq ~show:Json.render ~expected:(Json.string uri)
            (field location "uri");
          let range = field location "range" in
          equal_int ~expected:0 (int_field (field range "start") "line");
          equal_int ~expected:0 (int_field (field range "start") "character");
          equal_int ~expected:1 (int_field (field range "end") "character")
      | _ -> fail "expected a symbol");
  it "should give unparsable sources no outline" (fun () ->
      equal [] (outline "data where where\n");
      equal [] (outline ""));
  it "should bound the number of symbols" (fun () ->
      let many count =
        String.concat ""
          (List.init count (fun index -> Printf.sprintf "x%d : Set₁\n" index))
      in
      equal_int ~expected:1024 (List.length (outline (many 1024)));
      raises ~expected:"a resource error"
        ~matches:(function
          | Wire.Request_error (-32001, _) -> true | _ -> false)
        (fun () -> ignore (outline (many 1025))));
  it "should visit forward declarations and anonymous modules" (fun () ->
      equal
        [ ("D", 10); ("R", 10); ("D", 10); ("c", 9); ("R", 10); ("v", 12) ]
        (outline
           "data D : Set\n\
            record R : Set\n\
            data D where\n\
           \  c : D\n\
            record R where\n\
           \  eta-equality\n\
            module _ (A : Set) where\n\
           \  v : Set₁\n\
           \  v = Set\n"));
  it "should list postulates and mutual blocks as functions" (fun () ->
      equal
        [ ("A", 12); ("B", 12); ("f", 12) ]
        (outline "postulate\n  A B : Set\nmutual\n  f : Set₁\n  f = Set\n"));
  it "should bound the bytes of symbol names" (fun () ->
      let name index = Printf.sprintf "%s%d" (String.make 1100 'x') index in
      let source count =
        String.concat ""
          (List.init count (fun index -> name index ^ " : Set₁\n"))
      in
      equal_int ~expected:940 (List.length (outline (source 940)));
      raises ~expected:"a resource error"
        ~matches:(function
          | Wire.Request_error (-32001, _) -> true | _ -> false)
        (fun () -> ignore (outline (source 1000))));
  it "should bound import lookups and the total target bytes" (fun () ->
      let links count target =
        let text = String.concat "" (List.init count (fun _ -> "import M\n")) in
        let document =
          Workspace.open_document (Workspace.create ()) ~uri:"file:///x.agda"
            ~version:1 (Source.of_string text)
        in
        Outline.document_links document ~target:(fun ~start:_ ~length:_ ->
            target)
      in
      let target bytes = Some ("file:///" ^ String.make (bytes - 8) 'x') in
      (match links 1024 (target 1024) with
      | Json.Array values -> equal_int ~expected:1024 (List.length values)
      | _ -> fail "expected import links");
      let exhausted count uri =
        raises ~expected:"a resource error"
          ~matches:(function
            | Wire.Request_error (-32001, _) -> true | _ -> false)
          (fun () -> ignore (links count uri))
      in
      exhausted 1025 None;
      exhausted 1024 (target 1025));
  it "should share one traversal budget across selection positions" (fun () ->
      let select count =
        let source =
          "x = "
          ^ String.init (count * 2) (fun i -> if i mod 2 = 0 then 'x' else ' ')
        in
        let document =
          Workspace.open_document (Workspace.create ()) ~uri:"file:///x.agda"
            ~version:1 (Source.of_string source)
        in
        let positions =
          Json.array [ Wire.point 0 4; Wire.point 0 ((2 * count) + 2) ]
        in
        Outline.selection_ranges document positions
      in
      (* One declaration, its left side and a raw application before its atoms. *)
      (match select (262_144 - 3) with
      | Json.Array [ _; _ ] -> ()
      | _ -> fail "expected both selections");
      raises ~expected:"a resource error"
        ~matches:(function
          | Wire.Request_error (-32001, _) -> true | _ -> false)
        (fun () -> ignore (select (262_144 - 2))));
  it "should report lexical exhaustion as a resource error" (fun () ->
      raises ~expected:"a resource error"
        ~matches:(function
          | Wire.Request_error (-32001, _) -> true | _ -> false)
        (fun () ->
          ignore (outline (String.concat "" (List.init 300 (fun _ -> "{- "))))))
