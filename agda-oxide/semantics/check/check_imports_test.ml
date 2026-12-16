let describe, require, equal_int, equal_string, fail =
  Test.(describe, require, equal_int, equal_string, fail)

let run () =
  describe "checker imports" @@ fun it ->
  let check = Check_support_test.check in
  it "should preserve a refused import instead of trying the embedded module"
    (fun () ->
      let source = Source.of_string "open import Agda.Builtin.Nat" in
      List.iter
        (fun refusal ->
          let load _ = Check.Refused refusal in
          match Check.run ~load source with
          | Error diagnostic ->
              require
                (diagnostic.kind = Check.Import_error refusal)
                "the import refusal lost its cause";
              require (diagnostic.source = None)
                "a refused read acquired a source snapshot"
          | Ok _ -> fail "the embedded module masked the refused read")
        [ Check.Import_read "unreadable import"; Check.Import_limit "Nat.agda" ]);
  it "should ensure that imports resolve through the loader, then the library"
    (fun () ->
      let load = function
        | "Local" ->
            Check.Loaded
              ( "Local.agda",
                Source.of_string "module Local where\nU : Set₁\nU = Set\n",
                Check.No_library )
        | "Broken" ->
            Check.Loaded
              ( "Broken.agda",
                Source.of_string "module Broken where\nb : Set\nb = Set\n",
                Check.No_library )
        | _ -> Check.Missing
      in
      let run text = Check.run ~load (Source.of_string text) in
      require
        (Result.is_ok
           (run
              "open import Local\n\
               open import Agda.Builtin.Nat\n\
               V : U\n\
               V = Nat\n"))
        "a loaded module and a builtin module did not resolve";
      (match run "open import Broken\n" with
      | Error diagnostic ->
          require
            (diagnostic.file = Some "Broken.agda")
            "the failing file was lost";
          (match diagnostic.source with
          | Some source ->
              equal_string ~expected:"module Broken where\nb : Set\nb = Set\n"
                (Source.bytes source)
          | None -> fail "the imported diagnostic lost its source owner");
          equal_int ~expected:3 diagnostic.line
      | Ok _ -> fail "an ill-typed import was accepted");
      match check "open import Local\n" with
      | Error diagnostic ->
          equal_string ~expected:"module not found: Local" diagnostic.message
      | Ok _ -> fail "a module resolved without a loader");
  it "should report the imported module's warning at each direct import"
    (fun () ->
      let leaf =
        {|{-# OPTIONS -WnoUserWarning #-}
module Leaf where
{-# WARNING_ON_IMPORT "old warning" #-}
{-# WARNING_ON_IMPORT "Use \"fresh\" instead.\nSee the guide." #-}
|}
      in
      let load = function
        | "Leaf" ->
            Check.Loaded ("Leaf.agda", Source.of_string leaf, Check.No_library)
        | "Applied" ->
            Check.Loaded
              ( "Applied.agda",
                Source.of_string
                  "module Applied (A : Set) where\n\
                   postulate value : A\n\
                   {-# WARNING_ON_IMPORT \"Use another module\" #-}\n",
                Check.No_library )
        | _ -> Check.Missing
      in
      let message = "[UserWarning] Use \"fresh\" instead.\nSee the guide." in
      let warnings ~path text =
        Check.run ~path ~load (Source.of_string text)
        |> Result.map (fun result ->
               List.map
                 (fun (warning : Check.diagnostic) ->
                   (warning.line, warning.column, warning.message))
                 (Check.warnings result))
      in
      Test.assert_eq ~expected:(Ok []) (warnings ~path:"Leaf.agda" leaf);
      Test.assert_eq
        ~expected:(Ok [ (2, 1, message); (3, 8, message) ])
        (warnings ~path:"Root.agda"
           "module Root where\nopen import Leaf\nimport Leaf as Old\n");
      Test.assert_eq ~expected:(Ok [])
        (warnings ~path:"Root.agda"
           "{-# OPTIONS -WnoUserWarning #-}\nmodule Root where\nimport Leaf\n");
      Test.assert_eq
        ~expected:(Ok [ (3, 19, "[UserWarning] Use another module") ])
        (warnings ~path:"Root.agda"
           "module Root where\n\
            postulate A : Set\n\
            open {- remark -} import Applied A\n"));
  it "should obey the importing module's user-warning error mode" (fun () ->
      let load = function
        | "Leaf" ->
            Check.Loaded
              ( "Leaf.agda",
                Source.of_string
                  "module Leaf where\n{-# WARNING_ON_IMPORT \"Use Fresh\" #-}\n",
                Check.No_library )
        | "Fresh" ->
            Check.Loaded
              ( "Fresh.agda",
                Source.of_string "module Fresh where\n",
                Check.No_library )
        | "WithUsageWarning" ->
            Check.Loaded
              ( "WithUsageWarning.agda",
                Source.of_string
                  "module WithUsageWarning where\n\
                   postulate T : Set\n\
                   {-# WARNING_ON_USAGE T \"Use another type\" #-}\n",
                Check.No_library )
        | "Relay" ->
            Check.Loaded
              ( "Relay.agda",
                Source.of_string
                  "module Relay where\nopen import WithUsageWarning public\n",
                Check.No_library )
        | _ -> Check.Missing
      in
      let check ?(suffix = "") name =
        Check.run ~path:"Root.agda" ~load
          (Source.of_string
             ("{-# OPTIONS -W ignore -WUserWarning -Werror #-}\n\
               module Root where\n\
               open import " ^ name ^ suffix ^ "\n"))
      in
      require (Result.is_ok (check "Fresh")) "an ordinary import warned";
      (match check "Leaf" with
      | Error diagnostic ->
          equal_string ~expected:"[UserWarning] Use Fresh" diagnostic.message;
          equal_int ~expected:3 diagnostic.line;
          equal_int ~expected:1 diagnostic.column
      | Ok _ -> fail "the import warning was accepted in error mode");
      require (Result.is_ok (check "Relay")) "a re-export counted as a use";
      require
        (Result.is_ok
           (check ~suffix:" public using () renaming (T to U)" "Relay"))
        "renaming a re-export counted as a use";
      match
        check ~suffix:" public using () renaming (T to U)\nf : U → U\nf x = x"
          "Relay"
      with
      | Error diagnostic ->
          equal_string
            ~expected:
              "unsupported: --warning=error, as agx does not decide the \
               warning UserWarning here"
            diagnostic.message
      | Ok _ -> fail "the import brought a usage warning that agx cannot decide");
  it "should rule out unused imported names without losing aliases or operators"
    (fun () ->
      let load name =
        let source =
          match name with
          | "leaf" ->
              Some
                {|
postulate fresh stale : Set
{-# WARNING_ON_USAGE stale "Use fresh" #-}
|}
          | "relay" -> Some {|
open import leaf public
|}
          | "renamed" ->
              Some
                {|
open import leaf public using (fresh) renaming (stale to legacy)
|}
          | "ops" ->
              Some
                {|
postulate _∘_ : Set → Set → Set
{-# WARNING_ON_USAGE _∘_ "Use another operator" #-}
|}
          | "nest" ->
              Some
                {|
module Inner where
  postulate legacy : Set
  {-# WARNING_ON_USAGE legacy "Use fresh" #-}
|}
          | "alt" ->
              Some
                {|
postulate stale : Set → Set
syntax stale x = alternate x
{-# WARNING_ON_USAGE stale "Use fresh" #-}
|}
          | _ -> None
        in
        match source with
        | None -> Check.Missing
        | Some body ->
            Check.Loaded
              ( name ^ ".agda",
                Source.of_string ("module " ^ name ^ " where\n" ^ body),
                Check.No_library )
      in
      let check body =
        let source =
          "{-# OPTIONS -Werror #-}\nmodule Root where\n" ^ body ^ "\n"
        in
        Check.run ~path:"Root.agda" ~load (Source.of_string source)
      in
      List.iter
        (fun body ->
          match check body with
          | Ok _ -> ()
          | Error diagnostic -> fail diagnostic.message)
        [
          "open import leaf using (fresh)\nf : fresh → fresh\nf x = x";
          "import leaf\nf = leaf.fresh";
          "open import relay\nf = fresh";
        ];
      List.iter
        (fun body ->
          match check body with
          | Error diagnostic ->
              equal_string
                ~expected:
                  "unsupported: --warning=error, as agx does not decide the \
                   warning UserWarning here"
                diagnostic.message
          | Ok _ -> fail "a warned name escaped through an import")
        [
          "open import relay\nf = stale";
          "open import leaf using (fresh)\nf = leaf.stale";
          "open import leaf using (fresh) renaming (stale to legacy)\n\
           f = legacy";
          "open import renamed\nf = legacy";
          "open import nest\nf = Inner.legacy";
          "open import ops\npostulate T : Set\nf = T ∘ T";
          "open import alt\npostulate T : Set\nf = alternate T";
        ]);
  it "should reserve the alias check for the final pair of import arguments"
    (fun () ->
      let load = function
        | "M" ->
            Check.Loaded
              ( "M.agda",
                Source.of_string "module M (A : Set) where\nout = A\n",
                Check.No_library )
        | _ -> Check.Missing
      in
      let check body =
        let source =
          "{-# OPTIONS -Werror #-}\nmodule Root where\n" ^ body ^ "\n"
        in
        Check.run ~path:"Root.agda" ~load (Source.of_string source)
      in
      List.iter
        (fun body ->
          match check body with
          | Ok _ -> ()
          | Error diagnostic -> fail diagnostic.message)
        [
          "postulate A : Set\nf : A → A\nf as = as";
          "postulate as : Set\nopen import M as\noutcome = out";
          "open import Agda.Builtin.Bool as _\npostulate x : Bool";
          "import Agda.Builtin.Bool as B\npostulate x : B.Bool";
        ];
      List.iter
        (fun target ->
          match check ("open import Agda.Builtin.Bool as " ^ target) with
          | Error diagnostic ->
              equal_string ~expected:"expected a module alias"
                diagnostic.message
          | Ok _ -> fail "a malformed alias reached warning checking")
        [ "B.C"; "(B)"; "\"B\"" ];
      List.iter
        (fun prefix ->
          match
            check
              (prefix
             ^ "import Agda.Builtin.Bool as _\nx = Agda.Builtin.Bool.true")
          with
          | Error diagnostic ->
              equal_string ~expected:"not in scope: Agda.Builtin.Bool.true"
                diagnostic.message
          | Ok _ -> fail "an anonymous alias introduced a qualified module")
        [ ""; "open " ]);
  it "should reject a malformed warning-on-import pragma" (fun () ->
      match check "{-# WARNING_ON_IMPORT Deprecated #-}\n" with
      | Error diagnostic ->
          equal_string ~expected:"WARNING_ON_IMPORT expects one string literal"
            diagnostic.message
      | Ok _ -> fail "an unquoted warning message was accepted");
  it "should reject a warning message with a bad escape" (fun () ->
      (* Agda 2.8.0: "Lexical error in string or character literal: bad
         escape code". *)
      match
        check "f : Set₁\nf = Set\n{-# WARNING_ON_USAGE f \"bad \\q\" #-}\n"
      with
      | Error diagnostic ->
          equal_string ~expected:"WARNING_ON_USAGE: unrecognized escape"
            diagnostic.message
      | Ok _ -> fail "a malformed warning message was accepted");
  it "should charge for repeated import warning text" (fun () ->
      let leaf =
        Source.of_string
          ("module Leaf where\n{-# WARNING_ON_IMPORT \"" ^ String.make 512 'x'
         ^ "\" #-}\n")
      in
      let load = function
        | "Leaf" -> Check.Loaded ("Leaf.agda", leaf, Check.No_library)
        | _ -> Check.Missing
      in
      let check options =
        Check.run ~max_steps:800 ~path:"Root.agda" ~load
          (Source.of_string
             (options ^ "module Root where\nimport Leaf\nimport Leaf\n"))
      in
      (match check "" with
      | Error { kind = Check.Resource; _ } -> ()
      | Error diagnostic -> fail diagnostic.message
      | Ok _ -> fail "repeated warning messages exceeded the checking budget");
      require
        (Result.is_ok (check "{-# OPTIONS -WnoUserWarning #-}\n"))
        "a suppressed warning spent its reporting budget");
  it "should attach usage warnings to the resolved definition" (fun () ->
      let leaf =
        {|module Leaf where
postulate T : Set
postulate old : T → T
before = old
{-# WARNING_ON_USAGE old "Use fresh instead" #-}
after = old
|}
      in
      let load = function
        | "Leaf" ->
            Check.Loaded ("Leaf.agda", Source.of_string leaf, Check.No_library)
        | _ -> Check.Missing
      in
      let warnings ~path source =
        match Check.run ~path ~load (Source.of_string source) with
        | Error diagnostic -> fail diagnostic.message
        | Ok checked ->
            List.map
              (fun (warning : Check.diagnostic) ->
                Printf.sprintf "%d:%d %s" warning.line warning.column
                  warning.message)
              (Check.warnings checked)
      in
      let message = "[UserWarning] Use fresh instead" in
      equal_string ~expected:("6:9 " ^ message)
        (String.concat "\n" (warnings ~path:"Leaf.agda" leaf));
      equal_string
        ~expected:("3:13 " ^ message ^ "\n4:12 " ^ message)
        (String.concat "\n"
           (warnings ~path:"Root.agda"
              {|module Root where
open import Leaf renaming (old to renamed)
qualified = Leaf.old
renamed₁ = renamed
shadowed : (old : T → T) → T → T
shadowed old = old
|})));
  it "should scan the importing source once for several warned names" (fun () ->
      let leaf names =
        "module Leaf where\npostulate T : Set\n"
        ^ String.concat ""
            (List.map
               (fun name ->
                 Printf.sprintf
                   "postulate %s : T\n\
                    {-# WARNING_ON_USAGE %s \"Avoid %s\" #-}\n"
                   name name name)
               names)
      in
      let run names root =
        let load = function
          | "Leaf" ->
              Check.Loaded
                ("Leaf.agda", Source.of_string (leaf names), Check.No_library)
          | _ -> Check.Missing
        in
        match Check.run ~path:"Root.agda" ~load (Source.of_string root) with
        | Error diagnostic -> fail diagnostic.message
        | Ok checked ->
            ( 100_000_000 - Check.remaining_steps checked,
              List.map
                (fun (warning : Check.diagnostic) -> warning.message)
                (Check.warnings checked) )
      in
      let padding = "-- " ^ String.make 4096 'x' ^ "\n" in
      let root uses =
        "module Root where\nopen import Leaf\n" ^ padding ^ uses
      in
      let one, none = run [ "old" ] (root "") in
      let two, also_none = run [ "old"; "older" ] (root "") in
      equal_int ~expected:0 (List.length none + List.length also_none);
      (* A second scan of the padding alone would cost 512 steps. *)
      require (two - one < 256) "each warned name rescanned the source";
      let _, used = run [ "old"; "older" ] (root "use : T\nuse = older\n") in
      equal_string ~expected:"[UserWarning] Avoid older"
        (String.concat "\n" used));
  it "should report usage warnings for constructor terms and projections"
    (fun () ->
      match
        Check.run ~path:"Uses.agda"
          (Source.of_string
             {|module Uses where
data D : Set where
  old : D
{-# WARNING_ON_USAGE old "Use another constructor" #-}
make : D
make = old
copy : D → D
copy old = old

record R : Set where
  field oldField : D
open R
{-# WARNING_ON_USAGE R.oldField "Use another field" #-}
take : R → D
take r = r .oldField
|})
      with
      | Error diagnostic -> fail diagnostic.message
      | Ok checked ->
          let warnings =
            List.map
              (fun (warning : Check.diagnostic) ->
                (warning.line, warning.column, warning.message))
              (Check.warnings checked)
          in
          Test.assert_eq
            ~expected:
              [
                (6, 8, "[UserWarning] Use another constructor");
                (8, 12, "[UserWarning] Use another constructor");
                (15, 13, "[UserWarning] Use another field");
              ]
            warnings);
  it "should report both warnings when a synonym selects a constructor"
    (fun () ->
      let source =
        {|module Uses where
module Wanted where
  data T : Set where old : T
module Other where
  data U : Set where old : U
  {-# WARNING_ON_USAGE old "Wrong candidate" #-}
open Wanted
open Other
before : T
before = old
{-# WARNING_ON_USAGE Wanted.old "Constructor" #-}
pattern alias = old
{-# WARNING_ON_USAGE alias "Synonym" #-}
use : T
use = alias
identity : T → T
identity alias = old
|}
      in
      let source = Source.of_string source in
      let diagnostics = function
        | Error diagnostic -> fail diagnostic.Check.message
        | Ok checked ->
            Check.warnings checked
            |> List.map (fun (warning : Check.diagnostic) ->
                   Printf.sprintf "%02d:%02d %s" warning.line warning.column
                     warning.message)
            |> List.sort String.compare |> String.concat "\n"
      in
      equal_string
        ~expected:
          "10:10 [UserWarning] Constructor\n\
           15:07 [UserWarning] Constructor\n\
           15:07 [UserWarning] Synonym\n\
           17:10 [UserWarning] Constructor\n\
           17:10 [UserWarning] Synonym\n\
           17:18 [UserWarning] Constructor"
        (diagnostics (Check.run ~path:"Uses.agda" source));
      let load = function
        | "Uses" -> Check.Loaded ("Uses.agda", source, Check.No_library)
        | _ -> Check.Missing
      in
      let importer =
        Source.of_string
          "module Root where\n\
           open import Uses\n\
           call : Wanted.T → Wanted.T\n\
           call alias = alias\n"
      in
      equal_string
        ~expected:
          "04:06 [UserWarning] Constructor\n\
           04:06 [UserWarning] Synonym\n\
           04:14 [UserWarning] Constructor\n\
           04:14 [UserWarning] Synonym"
        (diagnostics (Check.run ~path:"Root.agda" ~load importer)))
