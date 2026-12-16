let describe, require, equal_int, fail =
  Test.(describe, require, equal_int, fail)

let run () =
  describe "checked import cache" @@ fun it ->
  it "should restore only the defining module's constructor marks" (fun () ->
      let options =
        "{-# OPTIONS --safe --without-K --exact-split -Werror #-}\n"
      in
      let provider mark =
        let padding =
          List.init 256 (fun i ->
              Printf.sprintf "f%d : (A : Set) → A → A\nf%d A x = x\n" i i)
        in
        Source.of_string
          (options
         ^ {|module Owner where
record R : Set₁ where
  no-eta-equality
  constructor mk
  field value : Set
|}
         ^ mark ^ String.concat "" padding)
      in
      let relay mode =
        Source.of_string
          (options
         ^ "module Relay where\nopen import Owner public using (R; mk)\n" ^ mode
          )
      in
      let exercise from_cache =
        let marked = "{-# INLINE mk #-}\n" in
        let unmarked = "{-# NOINLINE mk #-}\n" in
        let owner = ref (provider "") and bridge = ref (relay marked) in
        let load = function
          | "Owner" -> Check.Loaded ("Owner.agda", !owner, Check.No_library)
          | "Relay" -> Check.Loaded ("Relay.agda", !bridge, Check.No_library)
          | _ -> Check.Missing
        in
        let validations = ref 0 and rewinds = ref 0 in
        let speculate () =
          incr validations;
          ( load,
            fun () ->
              incr rewinds;
              load )
        in
        let check local =
          let source =
            Source.of_string
              (options ^ "module Root where\nopen import Relay using (R; mk)\n"
             ^ local ^ "f : Set → R\nf x = mk x\n")
          in
          let syntax =
            Check.scan source |> Result.get_ok |> Check.parse |> Result.get_ok
          in
          match
            from_cache ~max_steps:100_000 ~path:"Root.agda" ~load ~speculate
              syntax
          with
          | Ok _ -> true
          | Error (error : Check.diagnostic) ->
              require
                (String.starts_with ~prefix:"[InlineNoExactSplit]" error.message)
                error.message;
              false
        in
        require (check "") "exported a local INLINE";
        require (check "") "an imported override changed the caller";
        require (not (check marked)) "lost the caller's own INLINE";
        require (check "") "an unsuccessful check leaked an override";
        require (!validations > 0) "the import was never reused";
        owner := provider marked;
        require (not (check "")) "missed a transitive constructor mark";
        require (!rewinds > 0) "stale owner was reused";
        bridge := relay unmarked;
        require
          (not (check ""))
          "an imported NOINLINE hid a required split warning";
        require (check unmarked) "lost a local NOINLINE";
        require (not (check "")) "a local NOINLINE changed the cached owner"
      in
      exercise (Check.from_syntax_cached (Check.import_cache ()));
      exercise (Check.from_syntax_serial (Check.serial_import_cache ())));
  it "should restore the declaring cubical mode and invalidate it on change"
    (fun () ->
      let common mode =
        let body =
          {|module Cell where
open import Agda.Builtin.Cubical.Path using (_≡_)
data C : Set where
  pt : C
  loop : pt ≡ pt
|}
        in
        let padding =
          List.init 256 (fun i ->
              Printf.sprintf "f%d : (A : Set) → A → A\nf%d A x = x\n" i i)
        in
        Source.of_string
          ("{-# OPTIONS --safe --" ^ mode ^ " --erasure #-}\n" ^ body
         ^ String.concat "" padding)
      in
      let exercise from_cache =
        let provider = ref (common "erased-cubical") in
        let load = function
          | "Cell" -> Check.Loaded ("Cell.agda", !provider, Check.No_library)
          | _ -> Check.Missing
        in
        let validations = ref 0 and rewinds = ref 0 in
        let speculate () =
          incr validations;
          ( load,
            fun () ->
              incr rewinds;
              load )
        in
        let check root =
          let source =
            Source.of_string
              (Printf.sprintf
                 {|{-# OPTIONS --safe --erased-cubical --erasure #-}
module %s where
open import Cell using (C; pt; loop)
f : C → C
f pt = pt
f (loop i) = loop i
|}
                 root)
          in
          let syntax =
            Check.scan source |> Result.get_ok |> Check.parse |> Result.get_ok
          in
          from_cache ~max_steps:100_000 ~path:(root ^ ".agda") ~load ~speculate
            syntax
        in
        List.iter
          (fun root -> require (Result.is_ok (check root)) "lost the live line")
          [ "First"; "Second"; "Restored" ];
        equal_int ~expected:1 !validations;
        equal_int ~expected:0 !rewinds;
        provider := common "cubical";
        require
          (Result.is_error (check "Changed"))
          "used a full cubical provider at run time";
        equal_int ~expected:1 !rewinds
      in
      exercise (Check.from_syntax_cached (Check.import_cache ()));
      exercise (Check.from_syntax_serial (Check.serial_import_cache ())));
  it "should reuse a leading import only while its dependency bytes match"
    (fun () ->
      let exercise from_cache =
        let dependency = ref "module Bridge where\npostulate T : Set\n" in
        let dependency_path = ref (Some "Bridge.agda") in
        let common =
          let identities =
            List.init 256 (fun i ->
                Printf.sprintf "f%d : (A : Set) → A → A\nf%d A x = x\n" i i)
          in
          Source.of_string
            ("module Common where\n\
              open import Bridge public\n\
              {-# WARNING_ON_IMPORT \"Use a newer module\" #-}\n\
              {-# WARNING_ON_USAGE T \"Use a newer type\" #-}\n"
            ^ String.concat "" identities)
        in
        let load = function
          | "Common" -> Check.Loaded ("Common.agda", common, Check.No_library)
          | "Bridge" -> (
              match !dependency_path with
              | Some path ->
                  Check.Loaded
                    (path, Source.of_string !dependency, Check.No_library)
              | None -> Check.Missing)
          | _ -> Check.Missing
        in
        let validations = ref 0 and rewinds = ref 0 in
        let speculate () =
          incr validations;
          ( load,
            fun () ->
              incr rewinds;
              load )
        in
        let compare ?(body = "x") ~max_steps name =
          let text =
            Printf.sprintf
              "module %s where\nopen import Common\nid : T → T\nid x = %s\n"
              name body
          in
          let syntax =
            Result.get_ok
              (Result.bind (Check.scan (Source.of_string text)) Check.parse)
          in
          let path = name ^ ".agda" in
          let summarize =
            Result.map (fun result ->
                ( Check.declarations result,
                  Check.remaining_steps result,
                  List.map
                    (fun (warning : Check.diagnostic) -> warning.message)
                    (Check.warnings result) ))
          in
          let fresh =
            Check.from_syntax ~max_steps ~path ~load syntax |> summarize
          in
          let cached =
            from_cache ~max_steps ~path ~load ~speculate syntax |> summarize
          in
          Test.assert_eq ~expected:fresh cached;
          cached
        in
        let accept name =
          let _, _, warnings =
            Result.get_ok (compare ~max_steps:100_000 name)
          in
          Test.assert_eq
            ~expected:
              [
                "[UserWarning] Use a newer module";
                "[UserWarning] Use a newer type";
                "[UserWarning] Use a newer type";
              ]
            warnings
        in
        accept "First";
        accept "Second";
        equal_int ~expected:0 !validations;
        accept "Third";
        equal_int ~expected:1 !validations;
        equal_int ~expected:0 !rewinds;
        require
          (Result.is_error (compare ~max_steps:0 "Limited"))
          "a warmed import bypassed the step budget";
        require
          (Result.is_error (compare ~max_steps:100_000 "Bridge"))
          "a warmed import hid an import cycle";
        equal_int ~expected:1 !validations;
        dependency := "module Bridge where\npostulate Other : Set\n";
        require
          (Result.is_error (compare ~max_steps:100_000 "Changed"))
          "a changed transitive dependency used the original definitions";
        equal_int ~expected:2 !validations;
        equal_int ~expected:1 !rewinds;
        dependency := "module Bridge where\npostulate T : Set\n";
        accept "Restored";
        equal_int ~expected:3 !validations;
        require
          (Result.is_error
             (compare ~body:"unknown" ~max_steps:100_000 "Invalid"))
          "a restored import hid an invalid declaration in the root";
        equal_int ~expected:2 !rewinds;
        dependency_path := Some "alternate/Bridge.agda";
        accept "Moved";
        equal_int ~expected:3 !rewinds;
        dependency_path := None;
        require
          (Result.is_error (compare ~max_steps:100_000 "Missing"))
          "a cached import used a dependency that is no longer available";
        equal_int ~expected:4 !rewinds
      in
      exercise (Check.from_syntax_cached (Check.import_cache ()));
      exercise (Check.from_syntax_serial (Check.serial_import_cache ())));
  it "should reuse a leading import after OPTIONS or before the parameters"
    (fun () ->
      let common =
        List.init 256 (fun i ->
            Printf.sprintf "f%d : (A : Set) → A → A\nf%d A x = x\n" i i)
        |> String.concat ""
        |> ( ^ ) "module Common where\n"
        |> Source.of_string
      in
      let load = function
        | "Common" -> Check.Loaded ("Common.agda", common, Check.No_library)
        | _ -> Check.Missing
      in
      let exercise from_cache =
        let validations = ref 0 and rewinds = ref 0 in
        let speculate () =
          incr validations;
          ( load,
            fun () ->
              incr rewinds;
              load )
        in
        let compare ?(preamble = "") ?(parameters = "")
            ?(body = "open import Common\ng : (A : Set) → A → A\ng = f0\n") name
            =
          let text =
            preamble ^ "module " ^ name ^ parameters ^ " where\n" ^ body
          in
          let syntax =
            Check.scan (Source.of_string text)
            |> Result.get_ok |> Check.parse |> Result.get_ok
          in
          let path = name ^ ".agda" in
          let summarize = function
            | Ok result -> Ok (Check.declarations result)
            | Error (failure : Check.diagnostic) -> Error failure.message
          in
          let fresh =
            Check.from_syntax ~max_steps:100_000 ~path ~load syntax |> summarize
          in
          let cached =
            from_cache ~max_steps:100_000 ~path ~load ~speculate syntax
            |> summarize
          in
          Test.assert_eq ~expected:fresh cached;
          cached
        in
        let preamble = "{-# OPTIONS --no-sized-types #-}\n" in
        List.iter
          (fun name -> Test.assert_eq ~expected:(Ok 1) (compare ~preamble name))
          [ "First"; "Second"; "Third" ];
        equal_int ~expected:1 !validations;
        require
          (Result.is_error
             (compare ~preamble:"{-# OPTIONS --safe #-}\n" "Safe"))
          "a shared import hid the root's coinfective option";
        equal_int ~expected:2 !validations;
        equal_int ~expected:1 !rewinds;
        Test.assert_eq ~expected:(Ok 1)
          (compare
             ~preamble:(preamble ^ "open import Common\n")
             ~parameters:" (B : Set)" ~body:"g : B → B\ng = f0 B\n"
             "Parameterized");
        equal_int ~expected:3 !validations;
        Test.assert_eq ~expected:(Ok 1)
          (compare ~parameters:" (B : Set)" "Inside");
        ignore (compare ~preamble:"{-# NO_POSITIVITY_CHECK #-}\n" "Pragma");
        equal_int ~expected:3 !validations;
        equal_int ~expected:1 !rewinds
      in
      exercise (Check.from_syntax_cached (Check.import_cache ()));
      exercise (Check.from_syntax_serial (Check.serial_import_cache ())));
  it "should isolate display edges between roots sharing an import" (fun () ->
      let common =
        List.init 256 (fun i ->
            Printf.sprintf "id%d : Set → Set\nid%d x = x\n" i i)
        |> String.concat ""
        |> ( ^ ) "module Common where\n"
        |> Source.of_string
      in
      let load = function
        | "Common" -> Check.Loaded ("Common.agda", common, Check.No_library)
        | _ -> Check.Missing
      in
      let preamble =
        {|{-# OPTIONS -Werror #-}
module Root where
open import Common using (id0)
f : Set → Set → Set
f A B = id0 A
g : Set → Set → Set
g A B = B
module g where
  sys : Set → Set
  sys A = A
|}
      in
      let forward = "{-# DISPLAY f _ (g.sys x) = g x #-}\n" in
      let back = "{-# DISPLAY g _ x = f x #-}\n" in
      let exercise from_cache =
        let validations = ref 0 in
        let speculate () =
          incr validations;
          (load, fun () -> load)
        in
        let accepts forms =
          let syntax =
            Check.scan (Source.of_string (preamble ^ forms))
            |> Result.get_ok |> Check.parse |> Result.get_ok
          in
          from_cache ~max_steps:100_000 ~path:"Root.agda" ~load ~speculate
            syntax
          |> Result.is_ok
        in
        require (accepts forward) "forward display";
        require (accepts back) "independent reverse display";
        require (accepts forward) "restoration leaked the reverse display";
        require (not (accepts (forward ^ back))) "accepted a display cycle";
        require (accepts back) "a rejected root leaked a display edge";
        require (!validations > 0) "the import was never reused"
      in
      exercise (Check.from_syntax_cached (Check.import_cache ()));
      exercise (Check.from_syntax_serial (Check.serial_import_cache ())));
  it "should make room for repeated imports among one-time serial demands"
    (fun () ->
      let cache = Check.serial_import_cache () in
      let definitions =
        List.init 256 (fun i ->
            Printf.sprintf "f%d : (A : Set) → A → A\nf%d A x = x\n" i i)
        |> String.concat ""
      in
      let load name =
        let source = Printf.sprintf "module %s where\n%s" name definitions in
        Check.Loaded (name ^ ".agda", Source.of_string source, Check.No_library)
      in
      let validated = ref [] in
      let speculate () =
        ( (fun name ->
            validated := name :: !validated;
            load name),
          fun () -> load )
      in
      let check name =
        let text = "module Root where\nopen import " ^ name ^ "\n" in
        let tokens = Source.of_string text |> Check.scan |> Result.get_ok in
        let syntax = Check.parse tokens |> Result.get_ok in
        Check.from_syntax_serial cache ~max_steps:100_000 ~path:"Root.agda"
          ~load ~speculate syntax
        |> Result.get_ok |> ignore
      in
      check "Saved";
      check "Saved";
      List.init 7 (Printf.sprintf "Cold%d") |> List.iter check;
      check "Shared";
      check "Shared";
      check "Shared";
      check "Saved";
      check "Cold6";
      check "Cold6";
      check "Cold0";
      check "Cold0";
      Test.assert_eq ~show:(String.concat " ")
        ~expected:[ "Cold6"; "Saved"; "Shared" ]
        !validated;
      check "Cold0";
      Test.assert_eq ~show:(String.concat " ")
        ~expected:[ "Cold0"; "Cold6"; "Saved"; "Shared" ]
        !validated;
      List.iter check [ "Cold2"; "Cold3"; "Cold4"; "Cold5" ];
      check "TooLate";
      check "TooLate";
      check "TooLate";
      Test.assert_eq ~show:(String.concat " ")
        ~expected:[ "Cold0"; "Cold6"; "Saved"; "Shared" ]
        !validated);
  it "should make room in a parallel batch for an import that repeats"
    (fun () ->
      let cache = Check.import_cache () in
      let definitions =
        List.init 256 (fun i ->
            Printf.sprintf "f%d : (A : Set) → A → A\nf%d A x = x\n" i i)
        |> String.concat ""
      in
      let load name =
        let source = Printf.sprintf "module %s where\n%s" name definitions in
        Check.Loaded (name ^ ".agda", Source.of_string source, Check.No_library)
      in
      let validated = ref [] in
      let speculate () =
        ( (fun name ->
            validated := name :: !validated;
            load name),
          fun () -> load )
      in
      let check name =
        let text = "module Root where\nopen import " ^ name ^ "\n" in
        let syntax =
          Source.of_string text |> Check.scan |> Result.get_ok |> Check.parse
          |> Result.get_ok
        in
        Check.from_syntax_cached cache ~max_steps:100_000 ~path:"Root.agda"
          ~load ~speculate syntax
        |> Result.get_ok |> ignore
      in
      check "Saved";
      check "Saved";
      List.init 7 (Printf.sprintf "Cold%d") |> List.iter check;
      List.iter check [ "Shared"; "Shared"; "Shared"; "Saved" ];
      Test.assert_eq ~show:(String.concat " ") ~expected:[ "Saved"; "Shared" ]
        !validated;
      List.init 8 (Printf.sprintf "Late%d") |> List.iter check;
      List.iter check [ "Late7"; "Late7" ];
      Test.assert_eq ~show:(String.concat " ")
        ~expected:[ "Late7"; "Saved"; "Shared" ]
        !validated;
      List.init 5 (Printf.sprintf "Kept%d")
      |> List.iter (fun name -> List.iter check [ name; name ]);
      List.iter check [ "Bypassed"; "Bypassed"; "Bypassed"; "Kept0" ];
      Test.assert_eq ~show:(String.concat " ")
        ~expected:[ "Kept0"; "Late7"; "Saved"; "Shared" ]
        !validated);
  it "should restore a solved Word64 literal from a checked import" (fun () ->
      let common =
        let declarations =
          List.init 256 (fun i ->
              Printf.sprintf "f%d : (A : Set) → A → A\nf%d A x = x\n" i i)
        in
        Source.of_string
          ({|module Common where
open import Agda.Builtin.Word public
open import Agda.Builtin.Equality public
same : primWord64FromNat 4294967296 ≡ _
same = refl
|}
          ^ String.concat "" declarations)
      in
      let load = function
        | "Common" -> Check.Loaded ("Common.agda", common, Check.No_library)
        | _ -> Check.Missing
      in
      let exercise from_cache =
        let validations = ref 0 in
        let speculate () =
          incr validations;
          (load, fun () -> fail "restoring a word forced a fresh check")
        in
        List.iter
          (fun root ->
            let source =
              Source.of_string
                ("module " ^ root ^ " where\n"
               ^ {|open import Common
use : primWord64FromNat 4294967296 ≡ primWord64FromNat 4294967296
use = same
|}
                )
            in
            let syntax =
              Check.scan source |> Result.get_ok |> Check.parse |> Result.get_ok
            in
            let checked =
              from_cache ~max_steps:100_000 ~path:(root ^ ".agda") ~load
                ~speculate syntax
              |> Result.get_ok
            in
            equal_int ~expected:1 (Check.declarations checked))
          [ "First"; "Second"; "Third" ];
        equal_int ~expected:1 !validations
      in
      exercise (Check.from_syntax_cached (Check.import_cache ()));
      exercise (Check.from_syntax_serial (Check.serial_import_cache ())));
  it "should check imports that exceed the cache capacity without saving them"
    (fun () ->
      let support =
        List.init 256 (Printf.sprintf "import Support%d\n") |> String.concat ""
      in
      let load name =
        let header = "module " ^ name ^ " where\n" in
        let definition = "U : Set₁\nU = Set\n" in
        let text =
          if name = "Large" then
            "--" ^ String.make (1024 * 1024) 'x' ^ "\n" ^ header ^ definition
          else if name = "Many" then header ^ support ^ definition
          else if String.starts_with ~prefix:"Support" name then header
          else header ^ definition
        in
        Check.Loaded (name ^ ".agda", Source.of_string text, Check.No_library)
      in
      let speculate () = fail "a refused cache entry was restored" in
      let check from_cache name root =
        let syntax =
          Source.of_string
            ("module " ^ root ^ " where\nopen import " ^ name
           ^ "\nV : Set₁\nV = U\n")
          |> Check.scan |> Result.get_ok |> Check.parse |> Result.get_ok
        in
        let result =
          from_cache ~max_steps:100_000 ~path:(root ^ ".agda") ~load ~speculate
            syntax
        in
        equal_int ~expected:1 (Check.declarations (Result.get_ok result))
      in
      let exercise from_cache =
        List.iter
          (fun name ->
            List.iter (check from_cache name) [ "First"; "Second"; "Third" ])
          [ "Large"; "Many" ];
        for index = 0 to 8 do
          check from_cache ("Imported" ^ string_of_int index) "Root"
        done
      in
      exercise (Check.from_syntax_cached (Check.import_cache ()));
      exercise (Check.from_syntax_serial (Check.serial_import_cache ())))
