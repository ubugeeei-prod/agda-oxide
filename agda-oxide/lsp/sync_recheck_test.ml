let describe, require = Test.(describe, require)

(* A randomized differential test of re-checking open imports. Five open
   modules import each other through their in-memory texts. After every
   edit, each document's last published diagnostics must equal those of a
   fresh session opening the current texts without restoring checked
   imports, the republished documents must import the edited one directly
   or transitively (before or after the edit), and every other document
   whose fresh diagnostics changed must be among them. *)
let () =
  describe "sync re-check differential" @@ fun it ->
  let object_ = Json.object_ in
  let uri name = "file:///p/" ^ name ^ ".agda" in
  let names = [| "A"; "B"; "C"; "D"; "E" |] in
  (* Each module's variants and the modules each variant imports. *)
  let variants =
    [|
      [|
        ("module A where\nT : Set₁\nT = Set\n", []);
        ("module A where\nT : Set₁\nT = Set₁\n", []);
        ("module A where\nW : Set₁\nW = Set\n", []);
      |];
      [|
        ("module B where\nopen import A\nS : Set₁\nS = T\n", [ 0 ]);
        ("module B where\nopen import A\nS : Set₁\nS = Set₁\n", [ 0 ]);
        ("module B where\nS : Set₁\nS = Set\n", []);
      |];
      [|
        ("module C where\nopen import B\nR : Set₁\nR = S\n", [ 1 ]);
        ("module C where\nopen import B\nR : Set\nR = S\n", [ 1 ]);
        ("module C where\nR : Set₁\nR = Set\n", []);
      |];
      [|
        ("module D where\nX : Set₁\nX = Set\n", []);
        ("module D where\nX : Set\nX = Set\n", []);
        ("module D where\nY : Set₁\nY = Set\n", []);
      |];
      [|
        ( "module E where\n\
           open import A\n\
           open import D\n\
           Q : Set₁\n\
           Q = T\n\
           P : Set₁\n\
           P = X\n",
          [ 0; 3 ] );
        ("module E where\nopen import D\nP : Set₁\nP = X\n", [ 3 ]);
        ("module E where\nQ : Set₁\nQ = Set\n", []);
      |];
    |]
  in
  let disk =
    Some
      {
        Sync.includes = [];
        read = (fun _ ~limit:_ -> Ok None);
        libraries = None;
      }
  in
  let opening name version text =
    Sync.parse_open
      (Wire.require_object
         (object_
            [
              ( "textDocument",
                object_
                  [
                    ("uri", Json.string (uri name));
                    ("languageId", Json.string "agda");
                    ("version", Json.int version);
                    ("text", Json.string text);
                  ] );
            ]))
  in
  let changing name version text =
    Wire.require_object
      (object_
         [
           ( "textDocument",
             object_
               [
                 ("uri", Json.string (uri name)); ("version", Json.int version);
               ] );
           ( "contentChanges",
             Json.array [ object_ [ ("text", Json.string text) ] ] );
         ])
  in
  let field value name = Option.get (Json.member value name) in
  let record table messages =
    List.map
      (fun message ->
        let params = field message "params" in
        let target =
          match field params "uri" with Json.String uri -> uri | _ -> ""
        in
        Hashtbl.replace table target (field params "diagnostics");
        target)
      messages
  in
  (* The modules that import [target], directly or transitively. *)
  let importers chosen target =
    let rec reaches seen index =
      List.exists
        (fun next ->
          next = target
          || ((not (List.mem next seen)) && reaches (next :: seen) next))
        (snd variants.(index).(chosen.(index)))
    in
    List.filter (fun index -> reaches [ index ] index) [ 0; 1; 2; 3; 4 ]
  in
  (* The reference elaborates every import again; the session under test
     restores the checked imports it can. *)
  let fresh chosen =
    let import_limits =
      { Check.default_editor_limits with max_prefixes = 0; max_checkpoints = 0 }
    in
    let sync = Sync.create (Workspace.create ~import_limits ()) in
    let table = Hashtbl.create 8 in
    List.iter
      (fun index ->
        ignore
          (record table
             (Sync.did_open sync disk
                (opening names.(index) 1
                   (fst variants.(index).(chosen.(index)))))))
      [ 0; 3; 1; 2; 4 ];
    table
  in
  it "should republish exactly the importers and agree with a fresh check"
    (fun () ->
      let random = Random.State.make [| 0x2e; 11 |] in
      let refreshed = ref 0 in
      for _case = 1 to 40 do
        let sync = Sync.create (Workspace.create ()) in
        let published = Hashtbl.create 8 in
        let chosen = Array.init 5 (fun _ -> Random.State.int random 3) in
        let versions = Array.make 5 1 in
        (* Open in a random order, so a module may be checked before the
           modules it imports are open. *)
        let order = Array.init 5 Fun.id in
        for index = 4 downto 1 do
          let other = Random.State.int random (index + 1) in
          let swap = order.(index) in
          order.(index) <- order.(other);
          order.(other) <- swap
        done;
        Array.iter
          (fun index ->
            ignore
              (record published
                 (Sync.did_open sync disk
                    (opening names.(index) 1
                       (fst variants.(index).(chosen.(index)))))))
          order;
        for _edit = 1 to 12 do
          let index = Random.State.int random 5 in
          let before = Array.copy chosen in
          let next = (chosen.(index) + 1 + Random.State.int random 2) mod 3 in
          chosen.(index) <- next;
          versions.(index) <- versions.(index) + 1;
          let expected = fresh chosen in
          let previous = Hashtbl.copy published in
          let targets =
            record published
              (Sync.did_change sync disk
                 (changing names.(index) versions.(index)
                    (fst variants.(index).(next))))
          in
          let label =
            Printf.sprintf "editing %s from %s to %s" names.(index)
              (String.concat ""
                 (Array.to_list (Array.map string_of_int before)))
              (String.concat ""
                 (Array.to_list (Array.map string_of_int chosen)))
          in
          let allowed =
            uri names.(index)
            :: List.map
                 (fun i -> uri names.(i))
                 (importers before index @ importers chosen index)
          in
          List.iter
            (fun target ->
              if not (List.mem target allowed) then
                Test.failf "%s republished the unrelated %s" label target)
            targets;
          refreshed := !refreshed + List.length targets - 1;
          Array.iteri
            (fun other name ->
              let key = uri name in
              let current = Hashtbl.find published key in
              let wanted = Hashtbl.find expected key in
              if current <> wanted then
                Test.failf "%s left %s with %s instead of %s" label name
                  (Json.render current) (Json.render wanted);
              if
                other <> index
                && Hashtbl.find previous key <> wanted
                && not (List.mem key targets)
              then Test.failf "%s did not republish %s" label name)
            names
        done
      done;
      require (!refreshed > 100) "too few dependents were republished")
