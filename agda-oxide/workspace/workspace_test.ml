let describe, require, equal_int = Test.(describe, require, equal_int)
let equal_string, same, raises = Test.(equal_string, same, raises)
let invalid_argument, assert_eq = Test.(invalid_argument, assert_eq)

let () =
  describe "workspace" @@ fun it ->
  let valid = "id : (A : Set) → A → A\nid A x = x\n" in
  let goal = "id : (A : Set) → A → A\nid A x = ?\n" in
  let open_ workspace uri text =
    Workspace.open_document workspace ~uri ~version:1 (Source.of_string text)
  in
  it "should share tokens between queries and reuse results after no-op changes"
    (fun () ->
      let workspace = Workspace.create () in
      let document = open_ workspace "file:///identity.agda" valid in
      let checked = Result.get_ok (Workspace.check document) in
      let tokens = Result.get_ok (Workspace.tokens document) in
      same tokens (Parse.tokens (Check.syntax checked));
      ignore (Result.get_ok (Workspace.fmt document));
      ignore (Result.get_ok (Workspace.lint document));
      let before = Workspace.statistics document in
      equal_int ~expected:1 before.scans;
      equal_int ~expected:1 before.parses;
      Workspace.change workspace document ~version:2
        (Source.of_string (String.concat "" [ valid; "" ]));
      same checked (Result.get_ok (Workspace.check document));
      equal_int ~expected:2 (Workspace.version document);
      equal_int ~expected:1 (Workspace.statistics document).checks);
  it "should keep unrelated documents from invalidating one another" (fun () ->
      let workspace = Workspace.create () in
      let first = open_ workspace "file:///first.agda" valid in
      let second = open_ workspace "file:///second.agda" valid in
      let checked = Result.get_ok (Workspace.check first) in
      Workspace.change workspace second ~version:2 (Source.of_string goal);
      same checked (Result.get_ok (Workspace.check first));
      equal_int ~expected:1 (Workspace.statistics first).scans;
      equal_int ~expected:1 (Workspace.statistics first).checks);
  it "should fold each document's numerals by its own builtins" (fun () ->
      (* Two documents bind NATURAL differently. A numeral folded by the other
         document's binding would make [pred 3] zero. *)
      let document ~own =
        (if own then
           "data N : Set where\n\
           \  suc : N → N\n\
           \  zero : N\n\
            {-# BUILTIN NATURAL N #-}\n"
         else "open import Agda.Builtin.Nat renaming (Nat to N)\n")
        ^ "open import Agda.Builtin.Equality\n\
           pred : N → N\n\
           pred zero = zero\n\
           pred (suc n) = n\n\
           three : pred 3 ≡ 2\n\
           three = refl\n"
      in
      let workspace = Workspace.create () in
      let own = open_ workspace "file:///own.agda" (document ~own:true) in
      let builtin =
        open_ workspace "file:///builtin.agda" (document ~own:false)
      in
      let definitions document =
        match Workspace.check document with
        | Ok checked -> Check.declarations checked
        | Error diagnostic -> Test.fail diagnostic.message
      in
      equal_int ~expected:5 (definitions own);
      equal_int ~expected:2 (definitions builtin);
      Workspace.change workspace own ~version:2
        (Source.of_string (document ~own:true ^ "\n"));
      Workspace.change workspace builtin ~version:2
        (Source.of_string (document ~own:false ^ "\n"));
      equal_int ~expected:2 (definitions builtin);
      equal_int ~expected:5 (definitions own));
  it "should never return an old success after an invalid change" (fun () ->
      let workspace = Workspace.create () in
      let document = open_ workspace "file:///identity.agda" valid in
      ignore (Result.get_ok (Workspace.check document));
      Workspace.change workspace document ~version:2 (Source.of_string goal);
      require
        (Result.is_error (Workspace.check document))
        "returned stale success";
      let proof = Result.get_ok (Workspace.prove document) in
      equal_int ~expected:1 (List.length proof.solutions);
      let syntax = Result.get_ok (Workspace.syntax document) in
      same syntax (Check.syntax proof.checked);
      Workspace.change workspace document ~version:3 (Source.of_string "\xff");
      require
        (Result.is_error (Workspace.check document))
        "invalid bytes checked";
      require
        (Result.is_error (Workspace.fmt document))
        "invalid bytes formatted";
      Workspace.change workspace document ~version:4 (Source.of_string valid);
      equal_int ~expected:1
        (Check.declarations (Result.get_ok (Workspace.check document))));
  it "should preserve snapshots after rejected versions and sizes" (fun () ->
      let workspace =
        Workspace.create ~max_source_bytes:(String.length valid) ()
      in
      let document = open_ workspace "file:///identity.agda" valid in
      raises ~expected:"stale version"
        ~matches:(function Workspace.Stale_version -> true | _ -> false)
        (fun () ->
          Workspace.change workspace document ~version:1 (Source.of_string ""));
      raises ~expected:"source limit"
        ~matches:(function
          | Workspace.Resource_exhausted Workspace.Source_bytes -> true
          | _ -> false)
        (fun () ->
          Workspace.change workspace document ~version:2
            (Source.of_string (valid ^ " ")));
      equal_int ~expected:1 (Workspace.version document);
      equal_string ~expected:valid (Source.bytes (Workspace.source document)));
  it "should bound identities across close, reopen, and unknown queries"
    (fun () ->
      let workspace = Workspace.create ~max_documents:1 ~max_uris:1 () in
      for index = 1 to 100 do
        require
          (Workspace.find workspace
             ~uri:("file:///missing" ^ string_of_int index)
          = None)
          "unknown lookup created a document"
      done;
      let document = open_ workspace "file:///identity.agda" valid in
      Workspace.close workspace document;
      raises ~expected:"closed handle"
        ~matches:(function Workspace.Closed_document -> true | _ -> false)
        (fun () -> ignore (Workspace.check document));
      let reopened = open_ workspace "file:///identity.agda" goal in
      equal_int ~expected:1 (Workspace.version reopened);
      require
        (Result.is_error (Workspace.check reopened))
        "reopening reused stale success";
      Workspace.close workspace reopened;
      raises ~expected:"lifetime URI cap"
        ~matches:(function
          | Workspace.Resource_exhausted Workspace.Uri_identities -> true
          | _ -> false)
        (fun () -> ignore (open_ workspace "file:///other.agda" valid)));
  it "should check ownership, total bytes, and UTF-16 positions" (fun () ->
      let workspace =
        Workspace.create ~max_total_bytes:(String.length valid) ()
      in
      let document = open_ workspace "file:///identity.agda" valid in
      raises ~expected:"aggregate byte cap"
        ~matches:(function
          | Workspace.Resource_exhausted Workspace.Total_bytes -> true
          | _ -> false)
        (fun () -> ignore (open_ workspace "file:///other.agda" "x"));
      invalid_argument (fun () ->
          Workspace.close (Workspace.create ()) document);
      Workspace.change workspace document ~version:2 (Source.of_string "-- 😀\n");
      let point = Index.position (Workspace.positions document) ~offset:7 in
      equal_int ~expected:5 point.#character;
      equal_int ~expected:0 point.#line);
  it "should admit changes exactly up to the source byte limit" (fun () ->
      (* Conformance with `change-within`, `change-accounted`, and
         `close-accounted` in workspace.agda: a change is admitted exactly
         when it fits `source_byte_limit`, and closing a document returns
         its bytes to the others. *)
      let workspace =
        Workspace.create ~max_documents:2 ~max_source_bytes:60
          ~max_total_bytes:100 ()
      in
      let text bytes = Source.of_string (String.make bytes ' ') in
      let exhausted resource run =
        raises ~expected:"a resource error"
          ~matches:(function
            | Workspace.Resource_exhausted actual -> actual = resource
            | _ -> false)
          run
      in
      let first =
        Workspace.open_document workspace ~uri:"file:///a.agda" ~version:1
          (text 30)
      in
      let second =
        Workspace.open_document workspace ~uri:"file:///b.agda" ~version:1
          (text 50)
      in
      exhausted Workspace.Documents (fun () ->
          ignore
            (Workspace.open_document workspace ~uri:"file:///c.agda" ~version:1
               (text 0)));
      equal_int ~expected:50 (Workspace.source_byte_limit workspace first);
      exhausted Workspace.Total_bytes (fun () ->
          Workspace.change workspace first ~version:2 (text 51));
      Workspace.change workspace first ~version:2 (text 50);
      equal_int ~expected:50 (Workspace.source_byte_limit workspace second);
      Workspace.close workspace second;
      equal_int ~expected:60 (Workspace.source_byte_limit workspace first);
      exhausted Workspace.Source_bytes (fun () ->
          Workspace.change workspace first ~version:3 (text 61));
      Workspace.change workspace first ~version:3 (text 60);
      equal_int ~expected:60 (Source.length (Workspace.source first)));
  it "should reject each negative limit" (fun () ->
      List.iter
        (fun create -> invalid_argument (fun () -> ignore (create ())))
        [
          (fun () -> Workspace.create ~max_documents:(-1) ());
          (fun () -> Workspace.create ~max_uris:(-1) ());
          (fun () -> Workspace.create ~max_source_bytes:(-1) ());
          (fun () -> Workspace.create ~max_total_bytes:(-1) ());
          (fun () -> Workspace.create ~max_steps:(-1) ());
        ]);
  it "should validate URIs before any identity is interned" (fun () ->
      let workspace = Workspace.create ~max_uris:1 () in
      invalid_argument (fun () -> ignore (open_ workspace "" valid));
      invalid_argument (fun () -> ignore (Workspace.find workspace ~uri:"\xff"));
      let at_limit = "file:///" ^ String.make (8192 - 8) 'a' in
      raises ~expected:"URI byte limit"
        ~matches:(function
          | Workspace.Resource_exhausted Workspace.Uri_bytes -> true
          | _ -> false)
        (fun () -> ignore (Workspace.find workspace ~uri:(at_limit ^ "a")));
      let document = open_ workspace at_limit valid in
      equal_string ~expected:at_limit (Workspace.uri document));
  it "should report formatter exhaustion as a tooling resource diagnostic"
    (fun () ->
      let workspace = Workspace.create () in
      let lines = String.concat "" (List.init 100_001 (fun _ -> "x \n")) in
      let document = open_ workspace "file:///wide.agda" lines in
      List.iter
        (fun result ->
          match result with
          | Ok () -> Test.fail "formatter exhaustion succeeded"
          | Error (diagnostic : Check.diagnostic) ->
              assert_eq ~expected:Check.Resource diagnostic.kind;
              equal_string ~expected:"tooling resource budget exhausted"
                diagnostic.message)
        [
          Result.map ignore (Workspace.fmt document);
          Result.map ignore (Workspace.lint document);
        ])

(* The playground checks documents against the embedded library only. A
   workspace that restores its checked imports must give the results of one
   that elaborates them for every check. *)
let () =
  describe "workspace imports" @@ fun it ->
  let cold () =
    Workspace.create
      ~import_limits:
        {
          Check.default_editor_limits with
          max_prefixes = 0;
          max_checkpoints = 0;
        }
      ()
  in
  let header =
    "{-# OPTIONS --no-sized-types #-}\n\
     open import Agda.Builtin.Bool\n\
     open import Agda.Builtin.Nat\n\
     open import Agda.Builtin.Equality\n\
     open import Agda.Builtin.Reflection\n"
  in
  (* Each document binds NATURAL to its own copy of the naturals, which a
     binding left behind by another document's check would refuse. *)
  let own name =
    header ^ "data " ^ name ^ " : Set where\n  zero : " ^ name ^ "\n  suc : "
    ^ name ^ " → " ^ name ^ "\n{-# BUILTIN NATURAL " ^ name ^ " #-}\nthree : "
    ^ name ^ "\nthree = 3\n"
  in
  let texts =
    [
      header ^ "two : Nat\ntwo = suc (suc zero)\n";
      header ^ "two : Nat\ntwo = suc (suc zero)\nsame : two ≡ 2\nsame = refl\n";
      header ^ "two : Nat\ntwo = true\nthree : Nat\nthree = 3\n";
      own "M";
      own "N";
      "{-# OPTIONS --cubical-compatible #-}\n" ^ header ^ "x : Bool\nx = true\n";
      header ^ "x : Bool\nx = false\n";
    ]
  in
  let observe document =
    let errors =
      List.map
        (fun (error : Check.diagnostic) -> (error.start, error.message))
        (Workspace.errors document)
    in
    let declarations =
      Result.map Check.declarations (Workspace.check document)
      |> Result.map_error (fun (error : Check.diagnostic) -> error.message)
    in
    let highlights =
      Check.navigation_highlights (Workspace.resolutions document)
    in
    (errors, declarations, highlights)
  in
  it "should restore embedded imports with the results of a cold check"
    (fun () ->
      let warm = Workspace.create () and cold = cold () in
      let open_ workspace uri text =
        Workspace.open_document workspace ~uri ~version:1
          (Source.of_string text)
      in
      let warm_first = open_ warm "file:///first.agda" header
      and cold_first = open_ cold "file:///first.agda" header in
      let warm_second = open_ warm "file:///second.agda" header
      and cold_second = open_ cold "file:///second.agda" header in
      List.iteri
        (fun index text ->
          let version = index + 2 in
          List.iter
            (fun (warm_document, cold_document, text) ->
              Workspace.change warm warm_document ~version
                (Source.of_string text);
              Workspace.change cold cold_document ~version
                (Source.of_string text);
              assert_eq ~expected:(observe cold_document)
                (observe warm_document))
            [
              (warm_first, cold_first, text);
              (warm_second, cold_second, own "Second");
            ])
        texts;
      let statistics = Check.editor_statistics (Workspace.imports warm) in
      (* A check that resumes from a checkpoint restores its imports too. *)
      require
        (statistics.hits + statistics.resumed >= 10)
        "the checks restored too few imports";
      equal_int ~expected:2 statistics.prefixes;
      equal_int ~expected:0 statistics.invalidations;
      equal_int ~expected:0
        (Check.editor_statistics (Workspace.imports cold)).prefixes)
