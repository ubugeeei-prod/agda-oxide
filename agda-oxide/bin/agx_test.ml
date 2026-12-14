let describe, require, equal_int = Test.(describe, require, equal_int)
let equal_string, fail, assert_eq = Test.(equal_string, fail, assert_eq)

(* Stage 2 of decision 1354: every --nat command, which uses the erased
   front end by default, also runs with the HIR front end. Where both front
   ends accept a program, a run must print the same output and errors with
   the same status, and a build or dump must end with the same status and
   bytes. Set AGX_FRONT_END_REPORT to list the programs only one front end
   accepts. *)
module Front_ends = struct
  let case = ref ""

  type outcome = { case : string; hir : string option; erased : string option }
  (** [None] for an accepted program, or the refusal. *)

  let programs = Hashtbl.create 64
  let artifacts = ref []

  let first_line text =
    match String.split_on_char '\n' (String.trim text) with
    | line :: _ -> line
    | [] -> ""

  let record key hir erased =
    if not (Hashtbl.mem programs key) then
      Hashtbl.replace programs key { case = !case; hir; erased }

  (* Insert the option before --nat, and give a build its own output. *)
  let hir_arguments arguments =
    let rec rewrite = function
      | "--nat" :: rest -> "--front-end" :: "hir" :: "--nat" :: rewrite rest
      | "-o" :: path :: rest -> "-o" :: (path ^ ".hir") :: rewrite rest
      | argument :: rest -> argument :: rewrite rest
      | [] -> []
    in
    match arguments with
    | ("run" | "build" | "dump") :: _
      when List.mem "--nat" arguments && not (List.mem "--front-end" arguments)
      ->
        Some (rewrite arguments)
    | _ -> None

  let runtime_errors =
    [
      "natural intermediate exceeds";
      "natural recursion budget exhausted";
      "natural arena exhausted";
    ]

  let follow ~run ?input code arguments (erased : Exec.result) =
    match hir_arguments arguments with
    | Some hir_arguments when code <> 2 ->
        let hir : Exec.result = run hir_arguments in
        let rec output = function
          | "-o" :: path :: _ -> Some (path ^ ".hir")
          | _ :: rest -> output rest
          | [] -> None
        in
        (match output arguments with
        | Some path when Sys.file_exists path -> Sys.remove path
        | _ -> ());
        let running = List.hd arguments = "run" in
        (* A program is accepted when it runs, even if an input fails. *)
        let accepted (result : Exec.result) =
          result.status = Exec.Exited 0
          || running
             && List.exists (Test.contains result.stderr) runtime_errors
        in
        let hir_accepted = accepted hir in
        let refused = Test.contains erased.stderr "erased front end: " in
        let key = Option.value input ~default:(String.concat " " arguments) in
        record key
          (if hir_accepted then None else Some (first_line hir.stderr))
          (if accepted erased then None else Some (first_line erased.stderr));
        if hir_accepted && not refused then (
          Test.require
            (erased.status = hir.status)
            (Printf.sprintf "the erased front end exits differently: %s%s"
               erased.stdout erased.stderr);
          if running then (
            Test.equal_string ~expected:hir.stdout erased.stdout;
            Test.equal_string ~expected:hir.stderr erased.stderr)
          else if hir.status = Exec.Exited 0 && not (List.mem "-o" arguments)
          then
            (* An object or a CLIF dump, by bytes (decision 1354, stage 4). *)
            artifacts :=
              ( String.concat " " (List.filteri (fun i _ -> i < 2) arguments),
                key,
                String.equal hir.stdout erased.stdout,
                String.length hir.stdout,
                String.length erased.stdout )
              :: !artifacts)
    | _ -> ()

  let report () =
    let all = Hashtbl.fold (fun key o acc -> (key, o) :: acc) programs [] in
    let count p = List.length (List.filter p all) in
    Printf.printf
      "front ends: %d programs; HIR accepts %d; erased accepts %d; both %d\n"
      (List.length all)
      (count (fun (_, o) -> o.hir = None))
      (count (fun (_, o) -> o.erased = None))
      (count (fun (_, o) -> o.hir = None && o.erased = None));
    let list title only =
      let rows = List.filter (fun (_, o) -> only o) all in
      Printf.printf "%s (%d):\n" title (List.length rows);
      List.iter
        (fun (key, o) ->
          let why = Option.value ~default:"accepted" in
          Printf.printf "- %s: %s\n  %s\n" o.case
            (why (if o.hir = None then o.erased else o.hir))
            (String.concat " / "
               (List.filter (( <> ) "") (String.split_on_char '\n' key))))
        (List.sort compare rows)
    in
    list "HIR only" (fun o -> o.hir = None && o.erased <> None);
    list "erased only" (fun o -> o.erased = None && o.hir <> None);
    let unique = List.sort_uniq compare !artifacts in
    Printf.printf "artifacts: %d compared; %d identical\n" (List.length unique)
      (List.length (List.filter (fun (_, _, same, _, _) -> same) unique));
    List.iter
      (fun (command, key, same, hir, erased) ->
        if not same then
          Printf.printf "- %s: HIR %d bytes, erased %d bytes\n  %s\n" command
            hir erased
            (String.concat " / "
               (List.filter (( <> ) "") (String.split_on_char '\n' key))))
      unique

  let () = if Sys.getenv_opt "AGX_FRONT_END_REPORT" <> None then at_exit report
end

let () =
  describe "ag2o" @@ fun it ->
  let it name body =
    it name (fun () ->
        Front_ends.case := name;
        body ())
  in
  let absolute path =
    if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path
    else path
  in
  let executable, fixtures =
    match Array.to_list Sys.argv with
    | [ _; program; identity; naturals; recursion ] ->
        (absolute program, List.map absolute [ identity; naturals; recursion ])
    | _ -> fail "agx_test expects the executable and three fixtures"
  in
  let run_with_exit ?environment ?input code arguments =
    let result = Exec.run ?environment ?input (executable :: arguments) in
    require
      (result.status = Exec.Exited code)
      (Printf.sprintf "expected exit %d: %s%s" code result.stdout result.stderr);
    Front_ends.follow
      ~run:(fun arguments ->
        Exec.run ?environment ?input (executable :: arguments))
      ?input code arguments result;
    result
  in
  let containing text fragment =
    require
      (Test.contains text fragment)
      (Printf.sprintf "missing %S in %S" fragment text)
  in
  let snapshot name actual =
    let file = ".snap/" ^ name ^ ".snap" in
    Snap.check ~file ~path:("agda-oxide/bin/" ^ file) actual
  in
  let write path text =
    Out_channel.with_open_bin path (fun channel -> output_string channel text)
  in
  let without_path =
    Unix.environment () |> Array.to_list
    |> List.filter (fun value -> not (String.starts_with ~prefix:"PATH=" value))
    |> fun retained -> Array.of_list ("PATH=/nonexistent" :: retained)
  in
  it "should separate verbosity-selected reflection traces from warnings"
    (fun () ->
      let source flags text =
        Printf.sprintf
          {|{-# OPTIONS -WnoUserWarning %s #-}
module sample where
import Agda.Builtin.Reflection as R
import Agda.Builtin.List as L
import Agda.Builtin.Nat as N

test : N.Nat
test = unquote λ h →
  R.bindTC (R.debugPrint "one.part" 2 (L._∷_ (R.strErr "%s") L.[])) λ _ →
  R.bindTC (R.debugPrint "one.parts" 1 (L._∷_ (R.strErr "other") L.[])) λ _ →
  R.unify h (R.lit (R.nat 1))
|}
          flags text
      in
      let check flags text expected =
        let result =
          run_with_exit ~input:(source flags text) 0 [ "check"; "-" ]
        in
        equal_string ~expected result.stderr;
        equal_string ~expected:"checked <stdin> (1 definitions)\n" result.stdout
      in
      let json =
        run_with_exit ~input:(source "-v2" "visible") 0
          [ "check"; "--diagnostics"; "json"; "-" ]
      in
      equal_string ~expected:"" json.stderr;
      check "" "hidden" "other\n";
      check "-v0 -v one.part:2" "first" "first\n";
      check "-v one:2" "first" "first\nother\n";
      check "-v2" "line\\nbreak" "line?break\nother\n";
      check "-v2" (String.make 4097 'x') "[debug message truncated]\nother\n");
  it "should preserve check output across family evaluation modes" (fun () ->
      let source =
        "module sample where\n\
         open import Agda.Builtin.Bool\n\
         F : Bool → Set\n\
         F false = Bool\n\
         F true = Bool\n"
        ^ String.concat ""
            (List.init 16 (fun i ->
                 Printf.sprintf "v%d : F true\nv%d = false\n" i i))
      in
      let check mode =
        run_with_exit ~input:source 0 [ "check"; "--eval-mode"; mode; "-" ]
      in
      let baseline = check "reference" in
      List.iter
        (fun mode ->
          let result = check mode in
          equal_string ~expected:baseline.stdout result.stdout;
          equal_string ~expected:baseline.stderr result.stderr)
        [ "cached"; "native"; "projection" ]);
  it "should dispatch a Boolean-indexed main only after checking both arms"
    (fun () ->
      let body =
        "module test where\n\
         open import Agda.Builtin.Bool\n\
         open import Agda.Builtin.Nat\n\
         F : Bool → Set\n\
         F false = Nat\n\
         F true = Bool\n\
         main : (b : Bool) → F b\n\
         main false = 42\n"
      in
      let run input arg code =
        run_with_exit ~input code [ "run"; "--arg"; arg; "-" ]
      in
      let source = body ^ "main true = false\n" in
      equal_string ~expected:"42\n" (run source "false" 0).stdout;
      equal_string ~expected:"false\n" (run source "true" 0).stdout;
      equal_string ~expected:""
        (run (body ^ "main true = 42\n") "false" 1).stdout);
  it "should execute a NON_TERMINATING function with a checked body" (fun () ->
      let input =
        {|module test where
open import Agda.Builtin.Bool
{-# NON_TERMINATING #-}
flip : Bool → Bool
flip true = false
flip false = true
main : Bool → Bool
main b = flip b
|}
      in
      let run arg =
        (run_with_exit ~input 0 [ "run"; "--arg"; arg; "-" ]).stdout
      in
      equal_string ~expected:"true\n" (run "false");
      equal_string ~expected:"false\n" (run "true"));
  it "should execute both checked bodies from a marked signature" (fun () ->
      let input =
        {|module test where
open import Agda.Builtin.Bool
{-# NON_TERMINATING #-}
first second : Bool → Bool
first b = b
second true = false
second false = first true
main : Bool → Bool
main b = second b
|}
      in
      let run arg =
        (run_with_exit ~input 0 [ "run"; "--arg"; arg; "-" ]).stdout
      in
      equal_string ~expected:"true\n" (run "false");
      equal_string ~expected:"false\n" (run "true"));
  it "should withhold scalar output when Boolean constructors can rewrite"
    (fun () ->
      let header =
        {|{-# OPTIONS --rewriting #-}
module test where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
{-# BUILTIN REWRITE _≡_ #-}
f : Bool → Bool
f false = false
f true = true
choose : Bool → Nat
choose false = 0
choose true = 7
select : Bool → Nat → Nat → Nat
select false x y = x
select true x y = y
warm : select false 17 42 ≡ 17
warm = refl
F : Bool → Set
F false = Bool
F true = Nat
|}
      in
      let rules =
        {|postulate
  flip : false ≡ true
{-# REWRITE flip #-}
kernel-result : choose false ≡ 7
kernel-result = refl
projected : select false 17 42 ≡ 42
projected = refl
type-result : F false
type-result = 7
|}
      in
      let refuse main command =
        let input = header ^ main ^ rules in
        List.iter
          (fun mode ->
            ignore
              (run_with_exit ~input 0 [ "check"; "--eval-mode"; mode; "-" ]))
          [ "reference"; "cached"; "native"; "projection" ];
        let result = run_with_exit ~input 1 (command @ [ "-" ]) in
        equal_string ~expected:"" result.stdout;
        containing result.stderr
          "Boolean constructors have active rewrite rules"
      in
      let closed = "main : Bool\nmain = f false\n" in
      refuse closed [ "run" ];
      refuse closed [ "build"; "object" ];
      refuse "main : Bool → Nat\nmain false = 0\nmain true = 7\n"
        [ "run"; "--arg"; "false" ]);
  it "should compile a natural input batch and publish only a complete result"
    (fun () ->
      let input =
        {|module test where
import Agda.Builtin.Nat as N
square : N.Nat → N.Nat
square x = N._*_ x x
main : N.Nat → N.Nat
main n = N._-_ (square n) 2
|}
      in
      let run code args =
        run_with_exit ~input code (("run" :: args) @ [ "-" ])
      in
      equal_string ~expected:"0\n2\n47\n" (run 0 [ "--nat"; "0,2,7" ]).stdout;
      let result = run 1 [ "--nat"; "2,4294967296" ] in
      equal_string ~expected:"" result.stdout;
      containing result.stderr "natural intermediate exceeds";
      List.iter
        (fun text ->
          containing (run 2 [ "--nat"; text ]).stderr "--nat expects")
        [
          "";
          "-1";
          "0x2";
          "1,2,";
          "3,,4";
          "9223372036854775808";
          String.concat "," (List.init 4097 (fun _ -> "1"));
        ];
      containing (run 2 [ "--nat"; "1"; "--nat"; "2" ]).stderr "one --nat";
      containing (run 2 [ "--arg"; "true"; "--nat"; "1" ]).stderr
        "cannot be combined";
      containing (run 2 [ "--nat"; "1"; "--vector"; "2" ]).stderr
        "cannot be combined");
  it "should select the erased front end and name what it refuses" (fun () ->
      let header = "module sample where\nimport Agda.Builtin.Nat as N\n" in
      let run input code arguments =
        run_with_exit ~input:(header ^ input) code
          (("run" :: "--front-end" :: arguments) @ [ "-" ])
      in
      let loop =
        "count : N.Nat → N.Nat → N.Nat\n\
         count acc N.zero = acc\n\
         count acc (N.suc n) = count (N._+_ acc 2) n\n\
         main : N.Nat → N.Nat\n\
         main x = N.suc (count 0 x)\n"
      in
      equal_string ~expected:"1\n7\n8193\n"
        (run loop 0 [ "erased"; "--nat"; "0,3,4096" ]).stdout;
      containing (run loop 3 [ "erased"; "--nat"; "4097" ]).stderr
        "recursion budget exhausted";
      let length =
        "data List : Set where\n\
        \  [] : List\n\
        \  _∷_ : N.Nat → List → List\n\
         length : List → N.Nat\n\
         length [] = 0\n\
         length (_ ∷ xs) = N.suc (length xs)\n\
         main : N.Nat → N.Nat\n\
         main x = length (x ∷ [])\n"
      in
      containing (run length 1 [ "erased"; "--nat"; "1" ]).stderr
        "erased front end: sample.length recurses without a split";
      containing (run length 2 [ "other"; "--nat"; "1" ]).stderr "--front-end");
  it "should parse and print both natural batch boundaries" (fun () ->
      let input =
        "import Agda.Builtin.Nat as N\nmain : N.Nat → N.Nat\nmain x = x\n"
      in
      let run code values =
        run_with_exit ~input code [ "run"; "--nat"; values; "-" ]
      in
      equal_string ~expected:"0\n4611686018427387903\n"
        (run 0 "000,4611686018427387903").stdout;
      equal_string ~expected:"0\n" (run 0 (String.make 81920 '0')).stdout;
      List.iter
        (fun text -> containing (run 2 text).stderr "--nat expects")
        [ String.make 81921 '0'; "4611686018427387904"; ",2"; "1,+2"; "1,2 " ]);
  it "should select a natural case at runtime without publishing partial output"
    (fun () ->
      let header = "module test where\nimport Agda.Builtin.Nat as N\n" in
      let run input code values =
        run_with_exit ~input:(header ^ input) code
          [ "run"; "--nat"; values; "-" ]
      in
      let cases =
        "main : N.Nat → N.Nat\nmain N.zero = 7\nmain (N.suc n) = N._*_ n n\n"
      in
      equal_string ~expected:"7\n0\n1\n25\n7\n" (run cases 0 "0,1,2,6,0").stdout;
      let over = run cases 1 "0,4294967297" in
      equal_string ~expected:"" over.stdout;
      containing over.stderr "natural intermediate exceeds";
      let unknown =
        "postulate x : N.Nat\n\
         main : N.Nat → N.Nat\n\
         main N.zero = 7\n\
         main (N.suc _) = x\n"
      in
      let refused = run unknown 1 "0" in
      equal_string ~expected:"" refused.stdout;
      containing refused.stderr "cannot lower main");
  it "should run a checked successor-indexed vector projection" (fun () ->
      let input =
        {|module test where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
data Vec (A : Set) : Nat → Set where
  nil : Vec A zero
  cons : {n : Nat} → A → Vec A n → Vec A (suc n)
main : {n : Nat} → Bool → Vec Nat (suc n) → Nat
main false _ = zero
main true (cons x _) = x
|}
      in
      let run b xs code =
        run_with_exit ~input code [ "run"; "--arg"; b; "--vector"; xs; "-" ]
      in
      equal_string ~expected:"7\n" (run "true" "7,8,9" 0).stdout;
      equal_string ~expected:"0\n" (run "false" "4" 0).stdout;
      List.iter
        (fun xs -> containing (run "false" xs 2).stderr "--vector expects")
        [
          "";
          "1,";
          "1,-2";
          "0x8";
          "1," ^ Int64.to_string (Int64.succ (Int64.of_int max_int));
        ];
      containing (run_with_exit ~input 2 [ "run"; "--vector"; "1"; "-" ]).stderr
        "--vector requires --arg");
  it "should return the supplied vector length or head through checked helpers"
    (fun () ->
      let input =
        {|module test where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
data Vec (A : Set) : Nat → Set where
  nil : Vec A zero
  cons : {n : Nat} → A → Vec A n → Vec A (suc n)
length : {n : Nat} → Vec Nat n → Nat
length {n} _ = n
main : {n : Nat} → Bool → Vec Nat (suc n) → Nat
main false xs = length xs
main true (cons x _) = x
|}
      in
      let run b vector =
        (run_with_exit ~input 0 [ "run"; "--arg"; b; "--vector"; vector; "-" ])
          .stdout
      in
      equal_string ~expected:"3\n" (run "false" "0007,0,19");
      equal_string ~expected:"7\n" (run "true" "0007,0,19"));
  it "should print help and version and check fixtures without PATH" (fun () ->
      containing (run_with_exit 0 [ "--help" ]).stdout "Usage: ag2o";
      containing (run_with_exit 0 [ "--version" ]).stdout "ag2o (development)";
      List.iter2
        (fun fixture declarations ->
          containing
            (run_with_exit ~environment:without_path 0 [ "check"; fixture ])
              .stdout
            (Printf.sprintf "(%d definitions)" declarations))
        fixtures [ 2; 6; 10 ]);
  it "should apply rewriting before module options across import caches"
    (fun () ->
      Exec.with_directory (fun directory ->
          let file name = Filename.concat directory (name ^ ".agda") in
          let root = file "Root" and leaf = file "Leaf" in
          let rules =
            {|module Leaf where
data Bit : Set where
  old fresh : Bit
data _==_ (x : Bit) : Bit → Set where
  refl : x == x
{-# BUILTIN REWRITE _==_ #-}
postulate update : old == fresh
{-# REWRITE update #-}
|}
          in
          let source =
            {|module Root where
open import Leaf using (old; fresh; _==_; refl)
converted : old == fresh
converted = refl
|}
          in
          write leaf rules;
          write root source;
          let check args = [ "check"; "--diagnostics"; "compact" ] @ args in
          let rewriting args = check ("--rewriting" :: args) in
          containing (run_with_exit 1 (check [ root ])).stderr
            "[NeedOptionRewriting]";
          ignore (run_with_exit 0 (rewriting [ root ]));
          List.iter
            (fun jobs ->
              let args = [ "--jobs"; jobs; root; root; root ] in
              ignore (run_with_exit 0 (rewriting args));
              containing (run_with_exit 1 (rewriting ("--safe" :: args))).stderr
                "[SafeFlagPragma]")
            [ "1"; "2" ];
          write root ("{-# OPTIONS --no-rewriting #-}\n" ^ source);
          containing (run_with_exit 1 (rewriting [ root ])).stderr
            "[InfectiveImport]";
          write root source;
          write leaf ("{-# OPTIONS --safe #-}\n" ^ rules);
          containing (run_with_exit 1 (rewriting [ root ])).stderr
            "[SafeFlagPragma]";
          write leaf ("{-# OPTIONS --no-rewriting #-}\n" ^ rules);
          containing (run_with_exit 1 (rewriting [ root ])).stderr
            "[NeedOptionRewriting]"));
  it "should apply command-line safe mode to every checked module" (fun () ->
      Exec.with_directory (fun directory ->
          let file name = Filename.concat directory (name ^ ".agda") in
          let root = file "Root" and leaf = file "Leaf" in
          write root "module Root where\nopen import Leaf\n";
          write leaf "module Leaf where\ndata Unit : Set where\n  unit : Unit\n";
          let check jobs =
            [ "check"; "--safe"; "--jobs"; jobs; "--diagnostics"; "compact" ]
          in
          List.iter
            (fun jobs ->
              ignore (run_with_exit 0 (check jobs @ [ root; root; root ])))
            [ "1"; "2" ];
          write leaf "module Leaf where\npostulate\n  X : Set\n";
          ignore (run_with_exit 0 [ "check"; root ]);
          List.iter
            (fun jobs ->
              let result =
                run_with_exit 1 (check jobs @ [ root; root; root ])
              in
              containing result.stderr
                (leaf ^ ":2:1: typing: postulates are not allowed with --safe"))
            [ "1"; "2" ];
          write root
            "{-# OPTIONS --no-termination-check #-}\nmodule Root where\n";
          containing (run_with_exit 1 (check "1" @ [ root ])).stderr
            "[SafeFlagPragma]"));
  it "should widen the major heap for a check unless the runtime chooses it"
    (fun () ->
      (* This runtime reports each change of GC parameters under 0x2000. *)
      let runtime parameters =
        Exec.environment_with
          [ ("OCAMLRUNPARAM", Some parameters); ("CAMLRUNPARAM", None) ]
      in
      let identity = List.hd fixtures in
      let checked parameters =
        (run_with_exit ~environment:(runtime parameters) 0 [ "check"; identity ])
          .stderr
      in
      containing (checked "v=0x2000") "New space overhead: 320%";
      require
        (not (Test.contains (checked "v=0x2000,o=90") "New space overhead"))
        "an explicit space overhead was replaced");
  it "should check the same while major cycles watch the heap" (fun () ->
      (* With a small minor heap, major cycles finish during a modest check,
         so the alarm that may lower the space overhead runs. *)
      let environment =
        Exec.environment_with
          [ ("OCAMLRUNPARAM", Some "s=4k"); ("CAMLRUNPARAM", None) ]
      in
      Exec.with_directory (fun directory ->
          let path = Filename.concat directory "many.agda" in
          let count = 2000 in
          write path
            (String.concat ""
               ("module many where\n"
               :: List.init count (fun index ->
                      Printf.sprintf "d%d : Set₁\nd%d = Set\n" index index)));
          containing (run_with_exit ~environment 0 [ "check"; path ]).stdout
            (Printf.sprintf "(%d definitions)" count)));
  it "should report diagnostics and input limits through exit statuses"
    (fun () ->
      Exec.with_directory (fun directory ->
          let file name text =
            let path = Filename.concat directory name in
            write path text;
            path
          in
          let bad = file "bad.agda" "bad : Set\nbad = Set\n" in
          containing (run_with_exit 1 [ "check"; bad ]).stderr
            "typing: Set₁ !=< Set";
          let goal = file "goal.agda" "goal : Set\ngoal = ?\n" in
          containing (run_with_exit 1 [ "check"; goal ]).stderr "unsolved goal";
          let invalid = file "invalid.agda" "\255" in
          containing (run_with_exit 1 [ "check"; invalid ]).stderr
            "lexical: invalid UTF-8";
          let identity = List.hd fixtures in
          List.iter
            (fun arguments -> ignore (run_with_exit 2 arguments))
            [
              [ "check" ];
              [ "unknown" ];
              [ "check"; "--max-steps"; "-1"; identity ];
            ];
          ignore (run_with_exit 3 [ "check"; "--max-steps"; "0"; identity ]);
          ignore (run_with_exit 3 [ "check"; "--max-bytes"; "1"; identity ]);
          let exact = file "M.agda" "module M where" in
          ignore (run_with_exit 0 [ "check"; "--max-bytes"; "14"; exact ]);
          write exact "module M where ";
          ignore (run_with_exit 3 [ "check"; "--max-bytes"; "14"; exact ]);
          ignore
            (run_with_exit 4
               [ "check"; Filename.concat directory "missing.agda" ]));
      containing
        (run_with_exit ~input:"" 0 [ "check"; "--max-bytes"; "0"; "-" ]).stdout
        "(0 definitions)";
      containing
        (run_with_exit ~input:"U : Set₁\nU = Set\n" 0 [ "check"; "-" ]).stdout
        "(1 definitions)");
  it "should render the same type mismatch in rich and compact modes" (fun () ->
      let input = "data Nat : Set where\n  zero : Nat\n\nδ : Nat\nδ = Set\n" in
      let check mode =
        let result =
          run_with_exit ~input 1
            [ "check"; "--diagnostics"; mode; "--color"; "never"; "-" ]
        in
        equal_string ~expected:"" result.stdout;
        result.stderr
      in
      let rich = check "rich" in
      let compact = check "compact" in
      snapshot "check_diagnostics" ("Rich\n" ^ rich ^ "\nCompact\n" ^ compact));
  it "should honor projection notation in a source diagnostic" (fun () ->
      let check option =
        let input =
          "{-# OPTIONS " ^ option ^ " #-}\n"
          ^ {|record Pack : Set₁ where
  field
    Carrier : Set
    value : Carrier

open Pack

bad : Pack → Set
bad p = value p
|}
        in
        let result =
          run_with_exit ~input 1 [ "check"; "--color"; "never"; "-" ]
        in
        equal_string ~expected:"" result.stdout;
        result.stderr
      in
      let prefix = check "--no-postfix-projections" in
      let postfix = check "--postfix-projections" in
      snapshot "projection_diagnostics"
        ("Prefix\n" ^ prefix ^ "\nPostfix\n" ^ postfix));
  it "should preserve file and streamed input across the first buffer boundary"
    (fun () ->
      let suffix = "\nU : Set₁\nU = Set\n" in
      Exec.with_directory (fun directory ->
          let path = Filename.concat directory "buffered.agda" in
          List.iter
            (fun length ->
              let source =
                "--"
                ^ String.make (length - String.length suffix - 2) 'x'
                ^ suffix
              in
              write path source;
              let check limit path =
                [ "check"; "--max-bytes"; string_of_int limit; path ]
              in
              containing (run_with_exit ~input:source 0 [ "check"; "-" ]).stdout
                "(1 definitions)";
              containing
                (run_with_exit ~input:source 0 (check length "-")).stdout
                "(1 definitions)";
              containing (run_with_exit 0 (check length path)).stdout
                "(1 definitions)";
              ignore (run_with_exit ~input:source 3 (check (length - 1) "-"));
              ignore (run_with_exit 3 (check (length - 1) path)))
            [ 65535; 65536; 65537 ]));
  it "should describe dumps as human-readable inspection output" (fun () ->
      List.iter
        (fun arguments ->
          containing (run_with_exit 0 arguments).stdout "human-readable dump")
        [
          [ "dump"; "--help" ];
          [ "dump"; "hir"; "--help" ];
          [ "dump"; "clif"; "--help" ];
        ]);
  it "should dump the same IR from a file and from standard input" (fun () ->
      let identity = List.hd fixtures in
      let input = In_channel.with_open_bin identity In_channel.input_all in
      List.iter
        (fun (stage, heading, fragments) ->
          let file = run_with_exit 0 [ "dump"; stage; identity ] in
          let piped = run_with_exit ~input 0 [ "dump"; stage; "-" ] in
          require
            (String.starts_with ~prefix:heading file.stdout)
            "missing versioned IR header";
          List.iter (containing file.stdout) fragments;
          equal_string ~expected:file.stdout piped.stdout;
          equal_string ~expected:"" file.stderr;
          equal_string ~expected:"" piped.stderr)
        [
          ("lossless", "agx-ir lossless v1\n", [ "\nconcrete\n" ]);
          ( "hir",
            "agx-ir hir v2\n",
            [ "\nfn @identity.identity :"; " → "; "return %0" ] );
        ]);
  it "should dump checked Boolean and natural main definitions as official CLIF"
    (fun () ->
      let boolean =
        Exec.with_directory (fun directory ->
            let path = Filename.concat directory "Program.agda" in
            write path
              {|module Program where
open import Agda.Builtin.Bool

flip : Bool → Bool
flip false = true
flip true = false

main : Bool
main = flip false
|};
            run_with_exit ~environment:without_path 0 [ "dump"; "clif"; path ])
      in
      let natural =
        run_with_exit ~environment:without_path
          ~input:
            {|open import Agda.Builtin.Nat

main : Nat
main = (8 + 9) * 3 - 9
|}
          0 [ "dump"; "clif"; "-" ]
      in
      equal_string ~expected:"" boolean.stderr;
      equal_string ~expected:"" natural.stderr;
      containing boolean.stdout "brif";
      containing natural.stdout "imul";
      let host = Exec.run [ "uname"; "-sm" ] in
      require (host.status = Exec.Exited 0) host.stderr;
      let name =
        match String.trim host.stdout with
        | "Darwin arm64" | "Darwin aarch64" -> "clif_apple_aarch64"
        | "Darwin x86_64" | "Linux x86_64" | "Linux aarch64" | "Linux arm64" ->
            "clif_system_v"
        | host -> fail ("unsupported CLIF snapshot host " ^ host)
      in
      snapshot name
        ("Boolean\n" ^ boolean.stdout ^ "\nNatural\n" ^ natural.stdout));
  it "should select only the checked source module's top-level main" (fun () ->
      Exec.with_directory (fun directory ->
          let imported = Filename.concat directory "Support.agda" in
          let root = Filename.concat directory "Root.agda" in
          write imported
            "module Support where\n\
             open import Agda.Builtin.Nat\n\
             main : Nat\n\
             main = 42\n";
          write root "module Root where\nopen import Support\n";
          List.iter
            (fun command ->
              let missing =
                run_with_exit 1 (command @ [ "--diagnostics"; "compact"; root ])
              in
              equal_string ~expected:"" missing.stdout;
              containing missing.stderr "native: expected a top-level main")
            [ [ "dump"; "clif" ]; [ "run" ] ];
          write root
            {|module Root where
open import Agda.Builtin.Nat

module Hidden where
  main : Nat
  main = 99

main : Nat
main = 7
|};
          let local = run_with_exit 0 [ "dump"; "clif"; root ] in
          containing local.stdout "iconst.i64 7";
          equal_string ~expected:"7\n" (run_with_exit 0 [ "run"; root ]).stdout));
  it
    "should withhold native output for unchecked source and unsupported entries"
    (fun () ->
      let reject command source =
        let result =
          run_with_exit ~input:source 1
            (command @ [ "--diagnostics"; "compact"; "-" ])
        in
        equal_string ~expected:"" result.stdout;
        result.stderr
      in
      let reject_both source message =
        let dump = reject [ "dump"; "clif" ] source in
        let run = reject [ "run" ] source in
        containing dump message;
        equal_string ~expected:dump run
      in
      let base = "open import Agda.Builtin.Nat\nmain : Nat\nmain = 42\n" in
      reject_both (base ^ "bad : Nat\nbad = ?\n") "unsolved goal";
      reject_both "open import Agda.Builtin.Nat\npostulate main : Nat\n"
        "native: cannot lower main";
      reject_both "main : Set₁\nmain = Set\n" "native: cannot lower main";
      reject_both
        "open import Agda.Primitive using (Level; lzero)\n\
         main : Level\n\
         main = lzero\n"
        "entry must be a zero-argument Bool or Nat definition";
      reject_both
        "open import Agda.Builtin.Bool\n\
         postulate input : Bool\n\
         main : Bool\n\
         main = input\n"
        "expected a closed Boolean definition";
      let copy argument =
        {|open import Agda.Builtin.Nat using (Nat; zero; suc)

copy : Nat → Nat
copy zero = zero
copy (suc n) = suc (copy n)

main : Nat
main = copy |}
        ^ argument ^ "\n"
      in
      let input = copy "3" in
      containing (run_with_exit ~input 0 [ "dump"; "clif"; "-" ]).stdout
        "call fn";
      require
        (String.length
           (run_with_exit ~input 0 [ "build"; "object"; "-" ]).stdout
        > 0)
        "expected a native object for a decreasing call";
      equal_string ~expected:"3\n"
        (run_with_exit ~input 0 [ "run"; "-" ]).stdout;
      let limited =
        run_with_exit ~input:(copy "1024") 3 [ "dump"; "clif"; "-" ]
      in
      equal_string ~expected:"" limited.stdout;
      containing limited.stderr "native lowering visit budget exhausted";
      let overflow =
        Printf.sprintf
          "open import Agda.Builtin.Nat\nmain : Nat\nmain = %d + 1\n" max_int
      in
      reject_both overflow
        "natural intermediate exceeds the native representation");
  it
    "should print checked Boolean and natural run results with successful \
     status" (fun () ->
      let run source expected =
        let result =
          run_with_exit ~environment:without_path ~input:source 0 [ "run"; "-" ]
        in
        equal_string ~expected result.stdout;
        equal_string ~expected:"" result.stderr
      in
      let boolean = "open import Agda.Builtin.Bool\nmain : Bool\nmain = " in
      run (boolean ^ "true\n") "true\n";
      run (boolean ^ "false\n") "false\n";
      let natural = "open import Agda.Builtin.Nat\nmain : Nat\nmain = " in
      run (natural ^ "4 - 9\n") "0\n";
      run (natural ^ "(8 + 9) * 3 - 9\n") "42\n";
      run (natural ^ string_of_int max_int ^ "\n") (string_of_int max_int ^ "\n");
      containing (run_with_exit 0 [ "run"; "--help" ]).stdout "Usage: ag2o run");
  it "should run random checked programs to the value the checker evaluates"
    (fun () ->
      (* Each program carries [main ≡ value] by [refl] for a value computed
         here, so the checker's evaluator, the native run, and this
         reference must all agree. `lower_test.ml` enumerates the subset in
         process; this samples it through the command line. *)
      let random = Random.State.make [| 0xa9; 11 |] in
      let rec natural depth =
        match if depth = 0 then 0 else Random.State.int random 5 with
        | 0 ->
            let n = Random.State.int random 9 in
            (string_of_int n, n)
        | 1 ->
            let text, value = natural (depth - 1) in
            ("suc (" ^ text ^ ")", value + 1)
        | choice ->
            let a, x = natural (depth - 1) and b, y = natural (depth - 1) in
            let op, value =
              match choice with
              | 2 -> ("+", x + y)
              | 3 -> ("-", max 0 (x - y))
              | _ -> ("*", x * y)
            in
            (Printf.sprintf "(%s) %s (%s)" a op b, value)
      in
      let rec boolean depth =
        match if depth = 0 then 0 else Random.State.int random 3 with
        | 0 ->
            let value = Random.State.bool random in
            (string_of_bool value, value)
        | 1 ->
            let text, value = boolean (depth - 1) in
            ("not (" ^ text ^ ")", not value)
        | _ ->
            let a, x = boolean (depth - 1) and b, y = boolean (depth - 1) in
            (Printf.sprintf "implies (%s) (%s)" a b, (not x) || y)
      in
      let header =
        "open import Agda.Builtin.Bool\n\
         open import Agda.Builtin.Nat\n\
         open import Agda.Builtin.Equality\n\
         not : Bool → Bool\n\
         not false = true\n\
         not true = false\n\
         implies : Bool → Bool → Bool\n\
         implies false y = true\n\
         implies true y = y\n\
         alias : Nat\n\
         alias = 3 * 4\n"
      in
      let program typ (text, value) =
        let source =
          Printf.sprintf "%smain : %s\nmain = %s\nw : main ≡ %s\nw = refl\n"
            header typ text value
        in
        let result = run_with_exit ~input:source 0 [ "run"; "-" ] in
        equal_string ~expected:(value ^ "\n") result.stdout
      in
      for _ = 1 to 24 do
        let text, value = natural 3 in
        program "Nat" (text, string_of_int value);
        let text, value = natural 2 in
        program "Nat" ("alias + (" ^ text ^ ")", string_of_int (12 + value));
        let text, value = boolean 3 in
        program "Bool" (text, string_of_bool value)
      done);
  it "should build standalone programs that agree with run" (fun () ->
      Exec.with_directory (fun directory ->
          List.iter
            (fun (name, source) ->
              let output = Filename.concat directory name in
              let args = [ "build"; "-o"; output; "-" ] in
              let expected =
                (run_with_exit ~input:source 0 [ "run"; "-" ]).stdout
              in
              let built = run_with_exit ~input:source 0 args in
              equal_string ~expected:"" built.stdout;
              let run = Exec.run ~environment:without_path [ output ] in
              require (run.status = Exec.Exited 0) run.stderr;
              equal_string ~expected run.stdout;
              ignore (run_with_exit ~input:source 4 args);
              equal_string ~expected (Exec.run [ output ]).stdout)
            [
              ( "yes",
                "open import Agda.Builtin.Bool\nmain : Bool\nmain = true\n" );
              ( "no",
                "open import Agda.Builtin.Bool\nmain : Bool\nmain = false\n" );
              ( "answer",
                "open import Agda.Builtin.Nat\nmain : Nat\nmain = 6 * 7\n" );
            ];
          let output = Filename.concat directory "failed" in
          let args = [ "build"; "-o"; output; "-" ] in
          ignore (run_with_exit ~input:"main : Set₁\nmain = Set\n" 1 args);
          require
            (not (Sys.file_exists output))
            "unsupported output was published";
          let good = "open import Agda.Builtin.Nat\nmain : Nat\nmain = 42\n" in
          ignore (run_with_exit ~environment:without_path ~input:good 4 args);
          require (not (Sys.file_exists output)) "failed link was published";
          equal_int ~expected:3 (Array.length (Sys.readdir directory))));
  it "should publish exactly one executable when two builds share a destination"
    (fun () ->
      Exec.with_directory (fun directory ->
          let output = Filename.concat directory "program" in
          let build value =
            let input =
              Printf.sprintf
                "open import Agda.Builtin.Nat\nmain : Nat\nmain = %d\n" value
            in
            let result =
              Exec.run ~input [ executable; "build"; "-o"; output; "-" ]
            in
            (value, result.status, result.stderr)
          in
          let first = ref None in
          let build_first () =
            first := Some (try Ok (build 7) with error -> Error error)
          in
          let worker = Thread.create build_first () in
          let second =
            Fun.protect
              ~finally:(fun () -> Thread.join worker)
              (fun () -> build 42)
          in
          let value =
            match (!first, second) with
            | Some (Ok (value, Exec.Exited 0, _)), (_, Exec.Exited 4, _)
            | Some (Ok (_, Exec.Exited 4, _)), (value, Exec.Exited 0, _) ->
                value
            | Some (Ok (_, _, first_error)), (_, _, second_error) ->
                fail
                  ("expected one publication error\n" ^ first_error
                 ^ second_error)
            | Some (Error error), _ -> raise error
            | None, _ -> fail "first build did not finish"
          in
          let run = Exec.run [ output ] in
          require (run.status = Exec.Exited 0) run.stderr;
          equal_string ~expected:(Printf.sprintf "%d\n" value) run.stdout;
          equal_int ~expected:1 (Array.length (Sys.readdir directory))));
  it "should enforce run input counts and source and typing budgets" (fun () ->
      let input = "open import Agda.Builtin.Nat\nmain : Nat\nmain = 42\n" in
      let bytes = String.length input in
      let bound limit = [ "run"; "--max-bytes"; string_of_int limit; "-" ] in
      equal_string ~expected:"42\n"
        (run_with_exit ~input 0 (bound bytes)).stdout;
      let over = run_with_exit ~input 3 (bound (bytes - 1)) in
      equal_string ~expected:"" over.stdout;
      containing over.stderr "source byte budget exhausted";
      let exhausted =
        run_with_exit ~input 3 [ "run"; "--max-steps"; "0"; "-" ]
      in
      equal_string ~expected:"" exhausted.stdout;
      containing exhausted.stderr "resource";
      ignore (run_with_exit 2 [ "run" ]);
      ignore (run_with_exit 2 [ "run"; "-"; "-" ]);
      Exec.with_directory (fun directory ->
          ignore
            (run_with_exit 4
               [ "run"; Filename.concat directory "missing.agda" ])));
  it "should link one natural function and reuse it across input batches"
    (fun () ->
      let input =
        {|module test where
import Agda.Builtin.Nat as N
main : N.Nat → N.Nat
main N.zero = 7
main (N.suc n) = N._*_ n n
|}
      in
      Exec.with_directory (fun directory ->
          let program = Filename.concat directory "cases" in
          ignore
            (run_with_exit ~input 0 [ "build"; "--nat"; "-o"; program; "-" ]);
          let run code args =
            let result = Exec.run (program :: args) in
            require (result.status = Exec.Exited code) result.stderr;
            if code <> 0 then equal_string ~expected:"" result.stdout;
            result
          in
          List.iter
            (fun values ->
              let jit =
                run_with_exit ~input 0 [ "run"; "--nat"; values; "-" ]
              in
              equal_string ~expected:jit.stdout (run 0 [ values ]).stdout)
            [
              "0,1,2,6,0";
              "00002";
              String.concat "," (List.init 4096 string_of_int);
            ];
          containing (run 1 [ "2,4294967297" ]).stderr "natural intermediate";
          List.iter
            (fun values -> containing (run 2 values).stderr "expected")
            [
              [];
              [ "" ];
              [ "-1" ];
              [ "0x3" ];
              [ "1,"; "2" ];
              [ "1," ];
              [ "3,,4" ];
              [ "4611686018427387904" ];
              [ String.make 81921 '0' ];
              [ String.concat "," (List.init 4097 (fun _ -> "0")) ];
            ]));
  let check_object bytes driver_source =
    Exec.with_directory (fun directory ->
        let driver = Filename.concat directory "driver.c" in
        let artifact = Filename.concat directory "main.o" in
        let linked = Filename.concat directory "linked" in
        write artifact bytes;
        write driver driver_source;
        let link = Exec.run [ "cc"; driver; artifact; "-o"; linked ] in
        require (link.status = Exec.Exited 0) link.stderr;
        let result = Exec.run [ linked ] in
        require
          (result.status = Exec.Exited 0)
          ("unexpected result from the linked object: " ^ result.stderr))
  in
  it "should compile factorial with the recursive result under multiplication"
    (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

main : N.Nat → N.Nat
main N.zero = 1
main (N.suc k) = N._*_ (N.suc k) (main k)
|}
      in
      let run code args =
        run_with_exit ~input code [ "run"; "--nat"; args; "-" ]
      in
      let args = "0,1,2,5,10,20" in
      let expected = "1\n1\n2\n120\n3628800\n2432902008176640000\n" in
      equal_string ~expected (run 0 args).stdout;
      equal_string ~expected:"" (run 1 "5,21").stdout;
      Exec.with_directory (fun directory ->
          let program = Filename.concat directory "factorial" in
          ignore
            (run_with_exit ~input 0 [ "build"; "--nat"; "-o"; program; "-" ]);
          let result = Exec.run [ program; args ] in
          require (result.status = Exec.Exited 0) result.stderr;
          equal_string ~expected result.stdout;
          let overflow = Exec.run [ program; "5,21" ] in
          require (overflow.status = Exec.Exited 1) overflow.stderr;
          equal_string ~expected:"" overflow.stdout);
      let obj = run_with_exit ~input 0 [ "build"; "object"; "--nat"; "-" ] in
      check_object obj.stdout
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  int64_t expected = 1;
  for (int64_t i = 0; i <= 20; ++i) {
    if (i > 0) expected *= i;
    if (agx_entry_nat(i) != expected) return 1;
  }
  return agx_entry_nat(21) != -1 || agx_entry_nat(-1) != -1;
}
|});
  it "should compile Fibonacci through the last representable term" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

fib : N.Nat → N.Nat
fib N.zero = 0
fib (N.suc N.zero) = 1
fib (N.suc (N.suc n)) = N._+_ (fib (N.suc n)) (fib n)

main : N.Nat → N.Nat
main n = fib n
|}
      in
      let fib = Array.make 91 0 in
      fib.(1) <- 1;
      for n = 2 to 90 do
        fib.(n) <- fib.(n - 1) + fib.(n - 2)
      done;
      let args = String.concat "," (List.init 91 string_of_int) in
      let expected =
        String.concat "" (List.init 91 (fun i -> Printf.sprintf "%d\n" fib.(i)))
      in
      Exec.with_directory (fun directory ->
          let program = Filename.concat directory "fib" in
          ignore
            (run_with_exit ~input 0 [ "build"; "--nat"; "-o"; program; "-" ]);
          let check code args expected =
            let jit = run_with_exit ~input code [ "run"; "--nat"; args; "-" ] in
            let aot = Exec.run [ program; args ] in
            require (aot.status = Exec.Exited code) aot.stderr;
            equal_string ~expected jit.stdout;
            equal_string ~expected aot.stdout;
            if code = 1 then (
              containing jit.stderr "natural intermediate exceeds";
              containing aot.stderr "natural intermediate exceeds")
          in
          check 0 args expected;
          check 1 "90,91,0" "");
      let obj = run_with_exit ~input 0 [ "build"; "object"; "--nat"; "-" ] in
      check_object obj.stdout
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  if (agx_entry_nat(0) != 0) return 1;
  int64_t prev = 0, current = 1;
  for (int64_t n = 1; n <= 90; ++n) {
    if (agx_entry_nat(n) != current) return 1;
    int64_t next = prev + current;
    prev = current;
    current = next;
  }
  return current <= INT64_MAX / 2 || agx_entry_nat(91) != -1 ||
         agx_entry_nat(90) != prev;
}
|});
  it "should compile a power with a runtime base and exponent" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

pow : N.Nat → N.Nat → N.Nat
pow b N.zero = 1
pow b (N.suc k) = N._*_ b (pow b k)

main : N.Nat → N.Nat
main n = pow n n
|}
      in
      let run code args =
        run_with_exit ~input code [ "run"; "--nat"; args; "-" ]
      in
      let args = "0,1,2,3,15" in
      let expected = "1\n1\n4\n27\n437893890380859375\n" in
      equal_string ~expected (run 0 args).stdout;
      equal_string ~expected:"" (run 1 "2,16").stdout;
      let dump = run_with_exit ~input 0 [ "dump"; "clif"; "--nat"; "-" ] in
      containing dump.stdout "umulhi";
      Exec.with_directory (fun directory ->
          let program = Filename.concat directory "power" in
          ignore
            (run_with_exit ~input 0 [ "build"; "--nat"; "-o"; program; "-" ]);
          let result = Exec.run [ program; args ] in
          require (result.status = Exec.Exited 0) result.stderr;
          equal_string ~expected result.stdout;
          let failed = Exec.run [ program; "2,16" ] in
          require (failed.status = Exec.Exited 1) failed.stderr;
          equal_string ~expected:"" failed.stdout);
      let obj = run_with_exit ~input 0 [ "build"; "object"; "--nat"; "-" ] in
      check_object obj.stdout
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 15; ++n) {
    int64_t x = 1;
    for (int64_t k = 0; k < n; ++k) x *= n;
    if (agx_entry_nat(n) != x) return 1;
  }
  return agx_entry_nat(16) != -1 || agx_entry_nat(-1) != -1;
}
|});
  it "should compile an unsaturated power as a unary entry" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

pow : N.Nat → N.Nat → N.Nat
pow b N.zero = 1
pow b (N.suc k) = N._*_ b (pow b k)

main : N.Nat → N.Nat
main = pow 2
|}
      in
      Exec.with_directory (fun directory ->
          let program = Filename.concat directory "powers" in
          ignore
            (run_with_exit ~input 0 [ "build"; "--nat"; "-o"; program; "-" ]);
          let check code args expected =
            let jit = run_with_exit ~input code [ "run"; "--nat"; args; "-" ] in
            let aot = Exec.run [ program; args ] in
            require (aot.status = Exec.Exited code) aot.stderr;
            equal_string ~expected jit.stdout;
            equal_string ~expected aot.stdout
          in
          check 0 "0,1,10,61" "1\n2\n1024\n2305843009213693952\n";
          check 1 "1,62" ""));
  it "should link a bounded tail loop and report exhaustion before output"
    (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

sum : N.Nat → N.Nat → N.Nat
sum a N.zero = a
sum a (N.suc n) = sum (N._+_ a (N.suc n)) n

main : N.Nat → N.Nat
main n = sum 0 n
|}
      in
      let jit code args =
        run_with_exit ~input code [ "run"; "--nat"; args; "-" ]
      in
      let args = "0,1,10,4096,5" and too_many = "10,4097" in
      let expected = "0\n1\n55\n8390656\n15\n" in
      equal_string ~expected (jit 0 args).stdout;
      let exhausted = jit 3 too_many in
      equal_string ~expected:"" exhausted.stdout;
      containing exhausted.stderr "recursion budget exhausted";
      let clif = run_with_exit ~input 0 [ "dump"; "clif"; "--nat"; "-" ] in
      containing clif.stdout "brif";
      Exec.with_directory (fun directory ->
          let program = Filename.concat directory "sum" in
          ignore
            (run_with_exit ~input 0 [ "build"; "--nat"; "-o"; program; "-" ]);
          let result = Exec.run [ program; args ] in
          require (result.status = Exec.Exited 0) result.stderr;
          equal_string ~expected result.stdout;
          let limited = Exec.run [ program; too_many ] in
          require (limited.status = Exec.Exited 3) limited.stderr;
          equal_string ~expected:"" limited.stdout;
          containing limited.stderr "recursion budget exhausted");
      let obj = run_with_exit ~input 0 [ "build"; "object"; "--nat"; "-" ] in
      check_object obj.stdout
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t i = 0; i <= 4096; ++i)
    if (agx_entry_nat(i) != i * (i + 1) / 2) return 1;
  return agx_entry_nat(4097) != -2 || agx_entry_nat(-1) != -1 ||
         agx_entry_nat(INT64_MAX) != -1 || agx_entry_nat(INT64_MAX / 2) != -1;
}
|});
  let check_series_batches input batches =
    Exec.with_directory (fun directory ->
        let program = Filename.concat directory "sum" in
        ignore (run_with_exit ~input 0 [ "build"; "--nat"; "-o"; program; "-" ]);
        let check code args expected =
          let jit = run_with_exit ~input code [ "run"; "--nat"; args; "-" ] in
          let aot = Exec.run [ program; args ] in
          require (aot.status = Exec.Exited code) aot.stderr;
          equal_string ~expected jit.stdout;
          equal_string ~expected aot.stdout;
          if code = 1 then (
            containing jit.stderr "natural intermediate exceeds";
            containing aot.stderr "natural intermediate exceeds");
          if code = 3 then (
            containing jit.stderr "recursion budget exhausted";
            containing aot.stderr "recursion budget exhausted")
        in
        batches check);
    let obj = run_with_exit ~input 0 [ "build"; "object"; "--nat"; "-" ] in
    check_object obj.stdout
  in
  let check_progression ~first ~stride ~c_stride input =
    let args = String.concat "," (List.init 4096 string_of_int) in
    let sum n = (n + 1) * ((2 * first) + (n * stride n)) / 2 in
    let expected =
      String.concat "" (List.init 4096 (fun n -> Printf.sprintf "%d\n" (sum n)))
    in
    check_series_batches input
      (fun check ->
        check 0 args expected;
        check 0 "4096,0,4096"
          (Printf.sprintf "%d\n%d\n%d\n" (sum 4096) first (sum 4096));
        check 1 ("1," ^ string_of_int max_int) "";
        check 3 "4096,4097" "")
      (Printf.sprintf
         {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  int64_t base = 0, offsets = 0, expected = 0;
  for (int64_t n = 0; n <= 4096; ++n) {
    base += %d;
    offsets += n;
    expected = base + offsets * (%s);
    if (agx_entry_nat(n) != expected) return 1;
  }
  return agx_entry_nat(4097) != -2 || agx_entry_nat(4096) != expected ||
         agx_entry_nat(INT64_MAX / 2) != -1;
}
|}
         first c_stride)
  in
  let check_series ~first ~stride step =
    let input =
      Printf.sprintf
        {|module sample where
import Agda.Builtin.Nat as N

sum : N.Nat → N.Nat → N.Nat
sum a N.zero = a
sum a (N.suc k) = N._+_ a (sum (%s) k)

main : N.Nat → N.Nat
main n = sum %d n
|}
        step first
    in
    check_progression ~first ~stride:(Fun.const stride)
      ~c_stride:(string_of_int stride) input
  in
  it "should restore a changing parameter after each recursive call" (fun () ->
      check_series ~first:3 ~stride:1 "N.suc a");
  it "should restore a stride of three in JIT and both AOT outputs" (fun () ->
      check_series ~first:2 ~stride:3 "N._+_ a 3");
  let runtime_series step delta =
    Printf.sprintf
      {|module sample where
import Agda.Builtin.Nat as N

series : N.Nat → N.Nat → N.Nat → N.Nat
series a d N.zero = a
series a d (N.suc k) = N._+_ a (series (%s) d k)

main : N.Nat → N.Nat
main n = series 2 %s n
|}
      step delta
  in
  it "should restore a runtime stride added on the right" (fun () ->
      check_progression ~first:2 ~stride:Fun.id ~c_stride:"n"
        (runtime_series "N._+_ a d" "n"));
  it "should restore a runtime stride added on the left, including zero"
    (fun () ->
      check_progression ~first:2
        ~stride:(fun n -> max 0 (n - 3))
        ~c_stride:"n > 3 ? n - 3 : 0"
        (runtime_series "N._+_ d a" "(N._-_ n 3)"));
  let descending_series step depth =
    Printf.sprintf
      {|module sample where
import Agda.Builtin.Nat as N

series : N.Nat → N.Nat → N.Nat → N.Nat
series a d N.zero = a
series a d (N.suc k) = %s (series (N._-_ a d) d k)

main : N.Nat → N.Nat
main n = series 17 n %s
|}
      step depth
  in
  it "should recover each term before the parameter saturates at zero"
    (fun () ->
      let input = descending_series "N._+_ a" "n" in
      let expected n =
        let last = if n = 0 then 0 else min n (17 / n) in
        Printf.sprintf "%d\n" ((last + 1) * (34 - (n * last)) / 2)
      in
      check_series_batches input
        (fun check ->
          check 0
            (String.concat "," (List.init 4096 string_of_int))
            (String.concat "" (List.init 4096 expected));
          check 0 "4096,2,4096" "17\n45\n17\n";
          check 3 "0,4097" "";
          check 3 ("0," ^ string_of_int max_int) "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 4096; ++n) {
    int64_t a = 17, sum = 0;
    for (int64_t i = 0; i <= n; ++i) {
      sum += a;
      a = a > n ? a - n : 0;
    }
    if (agx_entry_nat(n) != sum) return 1;
  }
  return agx_entry_nat(4097) != -2 || agx_entry_nat(INT64_MAX / 2) != -2 ||
         agx_entry_nat(4096) != 17;
}
|});
  it "should saturate even when the total decrement exceeds 64 bits" (fun () ->
      let input = descending_series "N.suc" "16" in
      (* The products at edge and edge + 1 have low words 0 and 16. *)
      let edge = 1 lsl 60 in
      let values = [ 0; 1; 2; edge - 1; edge; edge + 1; max_int ] in
      check_series_batches input
        (fun check ->
          check 0
            (String.concat "," (List.map string_of_int values))
            "33\n17\n16\n16\n16\n16\n16\n")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  const int64_t edge = INT64_C(1) << 60;
  return agx_entry_nat(0) != 33 || agx_entry_nat(1) != 17 ||
         agx_entry_nat(edge - 1) != 16 || agx_entry_nat(edge) != 16 ||
         agx_entry_nat(edge + 1) != 16 || agx_entry_nat(INT64_MAX / 2) != 16;
}
|});
  let two_seeds zero argument =
    Printf.sprintf
      {|module sample where
import Agda.Builtin.Nat as N

f : N.Nat → N.Nat
f N.zero = %s
f (N.suc N.zero) = 7
f (N.suc (N.suc k)) = N._+_ k (f %s)

main : N.Nat → N.Nat
main n = f n
|}
      zero argument
  in
  let check_terms check first count term =
    let indices = List.init count (fun i -> first + i) in
    check 0
      (String.concat "," (List.map string_of_int indices))
      (String.concat ""
         (List.map (fun n -> Printf.sprintf "%d\n" (term n)) indices))
  in
  it "should charge one step per pair and select the seed by parity" (fun () ->
      let input = two_seeds "3" "k" in
      let term n =
        let m = n / 2 in
        if n mod 2 = 0 then 3 + (m * (m - 1)) else 7 + (m * m)
      in
      check_series_batches input
        (fun check ->
          check_terms check 0 4096 term;
          check_terms check 4096 4096 term;
          check_terms check 8192 2 term;
          check 3 "8193,8194" "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  int64_t terms[2] = {3, 7};
  for (int64_t n = 0; n <= 8193; ++n) {
    if (n >= 2) terms[n % 2] += n - 2;
    if (agx_entry_nat(n) != terms[n % 2]) return 1;
  }
  return agx_entry_nat(8194) != -2 || agx_entry_nat(8195) != -2 ||
         agx_entry_nat(8193) != terms[1];
}
|});
  it "should skip the overflowing zero seed for every positive index" (fun () ->
      let input = two_seeds "N.suc 4611686018427387903" "(N.suc k)" in
      let term n = 7 + ((n - 1) * (n - 2) / 2) in
      check_series_batches input
        (fun check ->
          check_terms check 1 4096 term;
          check_terms check 4097 1 term;
          check 1 "1,0" "";
          check 3 "4097,4098" "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  if (agx_entry_nat(0) != -1) return 1;
  int64_t term = 7;
  for (int64_t n = 1; n <= 4097; ++n) {
    if (n >= 2) term += n - 2;
    if (agx_entry_nat(n) != term) return 1;
  }
  return agx_entry_nat(4098) != -2 || agx_entry_nat(4097) != term;
}
|});
  it "should divide by literals and check only the selected sum" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

main : N.Nat → N.Nat
main n = N._+_ (N.mod-helper 0 9 n 9) (N.div-helper 4611686018427387800 9 n 9)
|}
      in
      let k = 4611686018427387800 in
      check_series_batches input
        (fun check ->
          check 0 "0,9,10,1000"
            (Printf.sprintf "%d\n%d\n%d\n%d\n" k (k + 9) (k + 1) (k + 100));
          check 1 "1000,999" "";
          check 1 (string_of_int max_int) "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  const int64_t k = INT64_C(4611686018427387800), limit = INT64_MAX / 2;
  for (int64_t n = 0; n <= 100000; ++n) {
    int64_t sum = n / 10 + n % 10;
    int64_t expected = sum > limit - k ? -1 : k + sum;
    if (agx_entry_nat(n) != expected) return 1;
  }
  return agx_entry_nat(limit) != -1 || agx_entry_nat(limit + 1) != -1;
}
|});
  it "should divide by a runtime divisor without a trap site" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

main : N.Nat → N.Nat
main n = N._+_ (N._*_ (N.div-helper 0 n 1000000 n) 1000000) (N.mod-helper 0 n 1000000 n)
|}
      in
      check_series_batches input
        (fun check ->
          check 0 "0,1,6,999999,4611686018427387903"
            "1000000000000\n500000000000\n142857000001\n1000000\n1000000\n")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 100000; ++n) {
    int64_t d = n + 1, expected = 1000000 / d * 1000000 + 1000000 % d;
    if (agx_entry_nat(n) != expected) return 1;
  }
  return agx_entry_nat(INT64_MAX / 2) != 1000000 ||
         agx_entry_nat(INT64_MAX / 2 + 1) != -1;
}
|});
  it "should call division wrappers with an irrelevant instance" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

data ⊥ : Set where
record ⊤ : Set where
  constructor tt
data Bool : Set where
  false true : Bool
T : Bool → Set
T true = ⊤
T false = ⊥
positive : N.Nat → Bool
positive N.zero = false
positive (N.suc _) = true
record NonZero (n : N.Nat) : Set where
  field nonZero : T (positive n)
instance
  nonZero : {n : N.Nat} → NonZero (N.suc n)
  nonZero = record { nonZero = tt }
_/_ : (dividend divisor : N.Nat) → .{{_ : NonZero divisor}} → N.Nat
m / N.suc n = N.div-helper 0 n m n

main : N.Nat → N.Nat
main n = 1000000 / N.suc n
|}
      in
      check_series_batches input
        (fun check -> check 0 "0,1,9,999999" "1000000\n500000\n100000\n1\n")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 100000; ++n)
    if (agx_entry_nat(n) != 1000000 / (n + 1)) return 1;
  /* The successor of the largest natural is out of range. */
  return agx_entry_nat(INT64_MAX / 2 - 1) != 0 ||
         agx_entry_nat(INT64_MAX / 2) != -1;
}
|});
  it "should recurse through irrelevant arguments" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

record ⊤ : Set where
  constructor tt

sum : .⊤ → N.Nat → N.Nat → N.Nat
sum _ a N.zero = a
sum p a (N.suc n) = sum tt (N._+_ a (N.suc n)) n

main : N.Nat → N.Nat
main n = sum tt 0 n
|}
      in
      check_series_batches input
        (fun check ->
          check 0 "0,1,10,4096" "0\n1\n55\n8390656\n";
          check 3 "4097" "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 4096; ++n)
    if (agx_entry_nat(n) != n * (n + 1) / 2) return 1;
  return agx_entry_nat(4097) != -2;
}
|});
  it "should select with Booleans inside a natural function" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N
open import Agda.Builtin.Bool using (Bool; true; false)

pick : Bool → N.Nat → N.Nat → N.Nat
pick true a b = a
pick false a b = b

main : N.Nat → N.Nat
main n = pick (N._<_ n 10) (N._*_ n n) (pick (N._==_ n 77) 0 (N._+_ n 1))
|}
      in
      check_series_batches input
        (fun check ->
          check 0 "0,3,9,10,77,2147483647" "0\n9\n81\n11\n0\n2147483648\n";
          (* Both arguments of pick are computed, so n * n overflows. *)
          check 1 "2147483648" "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 100000; ++n)
    if (agx_entry_nat(n) != (n < 10 ? n * n : n == 77 ? 0 : n + 1)) return 1;
  return agx_entry_nat(INT64_C(2147483648)) != -1;
}
|});
  it "should print and link a Nat → Bool entry" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N
open import Agda.Builtin.Bool using (Bool; true; false)

even : N.Nat → Bool
even N.zero = true
even (N.suc N.zero) = false
even (N.suc (N.suc n)) = even n

main : N.Nat → Bool
main n = even n
|}
      in
      check_series_batches input
        (fun check ->
          check 0 "0,1,10,8191,8192" "true\nfalse\ntrue\nfalse\ntrue\n";
          check 3 "8194" "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 8193; ++n)
    if (agx_entry_nat(n) != (n % 2 == 0)) return 1;
  return agx_entry_nat(8194) != -2 || agx_entry_nat(INT64_MAX / 2 + 1) != -1;
}
|});
  it "should lower small records in JIT and AOT" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

record Pair : Set where
  constructor _,_
  field
    fst : N.Nat
    snd : N.Nat
open Pair public

divmod : N.Nat → Pair
divmod n = N.div-helper 0 9 n 9 , N.mod-helper 0 9 n 9

swap : Pair → Pair
swap (a , b) = b , a

order : N.Nat → Pair
order N.zero = 0 , 0
order (N.suc k) = swap (divmod (N.suc k))

main : N.Nat → N.Nat
main n = N._+_ (fst (order n)) (N._*_ (snd (order n)) 1000)
|}
      in
      check_series_batches input
        (fun check -> check 0 "0,7,42,12345" "0\n7\n4002\n1234005\n")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 1; n <= 100000; ++n)
    if (agx_entry_nat(n) != n % 10 + n / 10 * 1000) return 1;
  return agx_entry_nat(0) != 0;
}
|});
  it "should carry a record accumulator through a tail loop" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

record Pair : Set where
  constructor _,_
  field
    fst : N.Nat
    snd : N.Nat

fib : Pair → N.Nat → N.Nat
fib (a , b) N.zero = a
fib (a , b) (N.suc n) = fib (b , N._+_ a b) n

main : N.Nat → N.Nat
main n = fib (0 , 1) n
|}
      in
      check_series_batches input
        (fun check ->
          check 0 "0,1,10,89" "0\n1\n55\n1779979416004714189\n";
          check 1 "90" "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  int64_t a = 0, b = 1;
  for (int64_t n = 0; n <= 89; ++n) {
    if (agx_entry_nat(n) != a) return 1;
    int64_t c = a + b;
    a = b;
    b = c;
  }
  return agx_entry_nat(90) != -1;
}
|});
  it "should return a record from a tail loop" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

record Pair : Set where
  constructor _,_
  field
    fst : N.Nat
    snd : N.Nat
open Pair public

walk : Pair → N.Nat → Pair
walk (a , b) N.zero = b , a
walk (a , b) (N.suc n) = walk (N.suc a , b) n

main : N.Nat → N.Nat
main n = N._+_ (fst (walk (0 , 7) n)) (N._*_ (snd (walk (0 , 7) n)) 1000)
|}
      in
      check_series_batches input
        (fun check ->
          check 0 "0,1,10,2048" "7\n1007\n10007\n2048007\n";
          check 3 "2049" "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 2048; ++n)
    if (agx_entry_nat(n) != 7 + n * 1000) return 1;
  return agx_entry_nat(2049) != -2;
}
|});
  it "should lower Σ and products with substituted parameters" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

divmod : N.Nat → N.Nat × N.Nat
divmod n = N.div-helper 0 9 n 9 , N.mod-helper 0 9 n 9

main : N.Nat → N.Nat
main n = N._+_ (fst (divmod n)) (N._*_ (snd (divmod n)) 1000)
|}
      in
      check_series_batches input
        (fun check -> check 0 "0,7,42,12345" "0\n7000\n2004\n6234\n")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 100000; ++n)
    if (agx_entry_nat(n) != n / 10 + n % 10 * 1000) return 1;
  return 0;
}
|});
  it "should split on Booleans inside primitive recursion" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N
open import Agda.Builtin.Bool using (Bool; true; false)

f : Bool → N.Nat → N.Nat
f b N.zero = 0
f true (N.suc k) = N._+_ (N.suc k) (f true k)
f false (N.suc k) = N._*_ 2 (f false k)

g : Bool → N.Nat → N.Nat
g true N.zero = 7
g false N.zero = 9
g true (N.suc k) = N.suc (g true k)
g false (N.suc k) = N._+_ 3 (g false k)

main : N.Nat → N.Nat
main n = N._+_ (N._+_ (f true n) (f false n)) (N._*_ (g false n) 1000000)
|}
      in
      check_series_batches input
        (fun check ->
          check 0 "0,1,10,1365" "9000000\n12000001\n39000055\n4104932295\n";
          check 3 "1366" "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 1365; ++n)
    if (agx_entry_nat(n) != n * (n + 1) / 2 + (9 + 3 * n) * 1000000) return 1;
  return agx_entry_nat(1366) != -2;
}
|});
  it "should lower an enumeration in JIT and AOT" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

data Light : Set where
  red amber green : Light

next : Light → Light
next red = green
next green = amber
next amber = red

duration : Light → N.Nat
duration red = 30
duration amber = 5
duration green = 25

cycle : Light → N.Nat → N.Nat → N.Nat
cycle l acc N.zero = N._+_ acc (duration l)
cycle l acc (N.suc n) = cycle (next l) (N._+_ acc (duration l)) n

main : N.Nat → N.Nat
main n = cycle red 0 n
|}
      in
      check_series_batches input
        (fun check ->
          check 0 "0,1,2,3,10" "30\n55\n60\n90\n235\n";
          check 3 "4097" "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  const int64_t d[3] = {30, 25, 5};
  int64_t total = 0;
  for (int64_t n = 0; n <= 4096; ++n) {
    if (agx_entry_nat(n) != total + d[n % 3]) return 1;
    total += d[n % 3];
  }
  return agx_entry_nat(4097) != -2;
}
|});
  it "should allocate lists in an arena in JIT and AOT" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N
open import Agda.Builtin.List using (List; []; _∷_)

build : N.Nat → List N.Nat → List N.Nat
build N.zero acc = acc
build (N.suc k) acc = build k (k ∷ acc)

total : N.Nat → List N.Nat → N.Nat
total acc [] = acc
total acc (x ∷ xs) = total (N._+_ acc x) xs

main : N.Nat → N.Nat
main n = total 0 (build n [])
|}
      in
      check_series_batches input
        (fun check ->
          check 0 "0,1,5,100,2048" "0\n0\n10\n4950\n2096128\n";
          check 3 "2049" "")
        {|#include <stdint.h>
extern int64_t agx_entry_data(int64_t, uint8_t *);
static uint64_t arena[131072];
int main(void) {
  for (int64_t n = 0; n <= 2048; ++n)
    if (agx_entry_data(n, (uint8_t *)arena) != n * (n - 1) / 2) return 1;
  return agx_entry_data(2049, (uint8_t *)arena) != -2;
}
|};
      (* A small arena runs out with the resource status, in both. *)
      Exec.with_directory (fun directory ->
          let program = Filename.concat directory "small" in
          ignore
            (run_with_exit ~input 0
               [ "build"; "--nat"; "--arena-bytes"; "1024"; "-o"; program; "-" ]);
          let jit =
            run_with_exit ~input 3
              [ "run"; "--arena-bytes"; "1024"; "--nat"; "30,100"; "-" ]
          in
          containing jit.stderr "natural arena exhausted";
          let aot = Exec.run [ program; "30,100" ] in
          require (aot.status = Exec.Exited 3) aot.stderr;
          containing aot.stderr "natural arena exhausted";
          equal_string ~expected:"" aot.stdout;
          let fits = Exec.run [ program; "0,30" ] in
          equal_string ~expected:"0\n435\n" fits.stdout));
  it "should share fuel between a recurrence and each sum in its step"
    (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

sum : N.Nat → N.Nat
sum N.zero = 0
sum (N.suc k) = N._+_ (N.suc k) (sum k)

main : N.Nat → N.Nat
main N.zero = 0
main (N.suc n) = N._+_ (sum n) (N.suc (main n))
|}
      in
      Exec.with_directory (fun directory ->
          let program = Filename.concat directory "nested" in
          ignore
            (run_with_exit ~input 0 [ "build"; "--nat"; "-o"; program; "-" ]);
          let check code args expected =
            let jit = run_with_exit ~input code [ "run"; "--nat"; args; "-" ] in
            let aot = Exec.run [ program; args ] in
            require (aot.status = Exec.Exited code) aot.stderr;
            equal_string ~expected jit.stdout;
            equal_string ~expected aot.stdout;
            if code = 3 then (
              containing jit.stderr "recursion budget exhausted";
              containing aot.stderr "recursion budget exhausted")
          in
          (* The two loops need n(n+1)/2 steps, 4095 at 90 and 4186 at 91. *)
          check 0 "0,1,10,90,2,90" "0\n1\n175\n121575\n3\n121575\n";
          check 3 "90,91" "");
      let obj = run_with_exit ~input 0 [ "build"; "object"; "--nat"; "-" ] in
      check_object obj.stdout
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 90; ++n)
    if (agx_entry_nat(n) != n + (n - 1) * n * (n + 1) / 6) return 1;
  return agx_entry_nat(91) != -2 || agx_entry_nat(90) != 121575;
}
|});
  it "should preserve loop results and failures through scalar continuations"
    (fun () ->
      let check ?(exhausted = 4097) body successes overflow =
        let input =
          {|module sample where
import Agda.Builtin.Nat as N

sum : N.Nat → N.Nat → N.Nat
sum a N.zero = a
sum a (N.suc n) = sum (N._+_ a (N.suc n)) n

finish : N.Nat → N.Nat
finish x = N._+_ 4611686018427387900 x

series : N.Nat → N.Nat
series x = N._+_ x (sum 0 x)

fromSeven : N.Nat → N.Nat
fromSeven N.zero = 7
fromSeven (N.suc n) = N.suc (fromSeven n)

choose : N.Nat → N.Nat → N.Nat
choose n N.zero = sum 0 n
choose n (N.suc k) = finish (sum 0 (N._-_ 3 k))

seeded : N.Nat → N.Nat → N.Nat
seeded a N.zero = sum 0 a
seeded a (N.suc k) = N.suc (seeded a k)

pick : N.Nat → N.Nat → N.Nat
pick n N.zero = seeded 2 n
pick n (N.suc k) = seeded (N.suc k) 0

main : N.Nat → N.Nat
main n = |}
          ^ body ^ "\n"
        in
        Exec.with_directory (fun directory ->
            let program = Filename.concat directory "continuation" in
            ignore
              (run_with_exit ~input 0 [ "build"; "--nat"; "-o"; program; "-" ]);
            let batch code args expected =
              let jit =
                run_with_exit ~input code [ "run"; "--nat"; args; "-" ]
              in
              let aot = Exec.run [ program; args ] in
              require (aot.status = Exec.Exited code) aot.stderr;
              equal_string ~expected jit.stdout;
              equal_string ~expected aot.stdout
            in
            batch 0
              (String.concat ","
                 (List.map (fun (n, _) -> string_of_int n) successes))
              (String.concat ""
                 (List.map (fun (_, x) -> Printf.sprintf "%d\n" x) successes));
            batch 1 ("0," ^ string_of_int overflow) "";
            batch 3 ("0," ^ string_of_int exhausted) "");
        let obj = run_with_exit ~input 0 [ "build"; "object"; "--nat"; "-" ] in
        let checks =
          List.map
            (fun (n, x) ->
              Printf.sprintf "  if (agx_entry_nat(%d) != %d) return 1;\n" n x)
            ((exhausted, -2) :: (overflow, -1) :: successes)
        in
        check_object obj.stdout
          ("#include <stdint.h>\n\
            extern int64_t agx_entry_nat(int64_t);\n\
            int main(void) {\n" ^ String.concat "" checks ^ "  return 0;\n}\n")
      in
      check "N._+_ n (sum 0 n)"
        [ (0, 0); (1, 2); (4096, 8394752); (10, 65) ]
        max_int;
      (* Each input gets one budget shared by both calls. *)
      check ~exhausted:2049 "N._+_ (sum 0 n) (fromSeven n)"
        [ (0, 7); (2048, 2100231); (10, 72) ]
        max_int;
      (* With no fuel left the second base clause must still run. *)
      check "N._+_ (sum 0 n) (fromSeven (N._-_ 4096 n))"
        [ (0, 4103); (4096, 8390663) ]
        max_int;
      (* Only the selected sum can spend fuel or report overflow. *)
      check "choose n (N._-_ n 4097)"
        [ (0, 0); (4096, 8390656); (4099, max_int); (max_int, max_int - 3) ]
        4098;
      (* The selected seed spends two steps at 4094 and all 4096 at 8191. *)
      check ~exhausted:4095 "pick n (N._-_ n 4095)"
        [ (0, 3); (5, 8); (4094, 4097); (4096, 1); (4105, 55); (8191, 8390656) ]
        max_int;
      check "N.suc (series n)" [ (0, 1); (10, 66); (4096, 8394753) ] max_int;
      check "finish (sum 0 n)" [ (0, max_int - 3); (2, max_int) ] 3;
      check "N._*_ (sum 0 n) 0" [ (0, 0); (4096, 0) ] max_int);
  it "should discard overflow in an unselected nested natural case" (fun () ->
      let input =
        {|{-# OPTIONS --safe --without-K #-}
module nested where

import Agda.Builtin.Nat as N

branch : N.Nat → N.Nat → N.Nat
branch n N.zero = N._*_ n n
branch n (N.suc N.zero) = N.suc n
branch n (N.suc (N.suc k)) = N._-_ k 1

main : N.Nat → N.Nat
main n = branch n (N._-_ n 1000)
|}
      in
      let values = "0,1000,1001,1002,1003,1004,4611686018427387903" in
      let expected = "0\n1000000\n1002\n0\n0\n1\n4611686018427386900\n" in
      let jit = run_with_exit ~input 0 [ "run"; "--nat"; values; "-" ] in
      equal_string ~expected jit.stdout;
      Exec.with_directory (fun directory ->
          let program = Filename.concat directory "nested" in
          ignore
            (run_with_exit ~input 0 [ "build"; "--nat"; "-o"; program; "-" ]);
          let result = Exec.run [ program; values ] in
          require (result.status = Exec.Exited 0) result.stderr;
          equal_string ~expected result.stdout);
      let obj = run_with_exit ~input 0 [ "build"; "object"; "--nat"; "-" ] in
      check_object obj.stdout
        {|#include <stdint.h>
#include <assert.h>
extern int64_t agx_entry_nat(int64_t);

static int64_t expected(int64_t n) {
  if (n <= 1000) return n * n;
  if (n == 1001) return 1002;
  if (n == 1002) return 0;
  return n - 1003;
}

int main(void) {
  const int64_t limit = INT64_MAX / 2;
  assert(agx_entry_nat(INT64_MIN) == -1);
  assert(agx_entry_nat(-1) == -1);
  assert(agx_entry_nat(limit + 1) == -1);
  assert(agx_entry_nat(INT64_MAX) == -1);
  for (int64_t n = 0; n < 1000000; ++n) {
    assert(agx_entry_nat(n) == expected(n));
    assert(agx_entry_nat(limit - n) == expected(limit - n));
  }
  return 0;
}
|});
  it "should export a checked unary object with an independent ABI" (fun () ->
      let input =
        {|module test where
import Agda.Builtin.Nat as N
main : N.Nat → N.Nat
main N.zero = 42
main (N.suc n) = N._+_ n 2
|}
      in
      let build input code =
        run_with_exit ~environment:without_path ~input code
          [ "build"; "object"; "--nat"; "-" ]
      in
      let obj = build input 0 in
      equal_string ~expected:""
        (build "import Agda.Builtin.Nat as N\nmain : N.Nat\nmain = 2\n" 1)
          .stdout;
      check_object obj.stdout
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  int64_t limit = INT64_MAX / 2;
  return agx_entry_nat(0) != 42 || agx_entry_nat(1) != 2 ||
         agx_entry_nat(limit - 1) != limit || agx_entry_nat(limit) != -1 ||
         agx_entry_nat(-1) != -1 || agx_entry_nat(limit + 1) != -1;
}
|});
  it "should emit a checked host object with a callable entry" (fun () ->
      let input = "open import Agda.Builtin.Nat\nmain : Nat\nmain = 6 * 7\n" in
      let object_ =
        run_with_exit ~environment:without_path ~input 0
          [ "build"; "object"; "-" ]
      in
      equal_string ~expected:"" object_.stderr;
      check_object object_.stdout
        {|#include <stdint.h>
extern int64_t agx_entry(void);
int main(void) { return agx_entry() == 42 ? 0 : 1; }
|});
  it "should withhold object bytes on checking and resource failures" (fun () ->
      let build input code arguments =
        let result =
          run_with_exit ~input code ([ "build"; "object" ] @ arguments)
        in
        equal_string ~expected:"" result.stdout;
        result.stderr
      in
      containing
        (build "open import Agda.Builtin.Nat\nmain : Nat\nmain = ?\n" 1 [ "-" ])
        "unsolved goal";
      containing
        (build "main : Set₁\nmain = Set\n" 1 [ "-" ])
        "cannot lower main";
      containing
        (build "open import Agda.Builtin.Nat\nmain : Nat\nmain = 42\n" 3
           [ "--max-steps"; "0"; "-" ])
        "resource";
      ignore (run_with_exit 2 [ "build"; "object"; "-"; "-" ]));
  it "should dump the verified unary entry within the CLIF byte budget"
    (fun () ->
      let input =
        {|module test where
import Agda.Builtin.Nat as N
main : N.Nat → N.Nat
main N.zero = 7
main (N.suc n) = N._*_ n n
|}
      in
      let dump code args =
        run_with_exit ~input code ([ "dump"; "clif"; "--nat" ] @ args @ [ "-" ])
      in
      let text = (dump 0 []).stdout in
      containing text "(i64) -> i64";
      containing text "umulhi";
      let limit n = [ "--max-dump-bytes"; string_of_int n ] in
      let length = String.length text in
      equal_string ~expected:text (dump 0 (limit length)).stdout;
      let over = dump 3 (limit (length - 1)) in
      equal_string ~expected:"" over.stdout;
      containing over.stderr "CLIF dump byte budget exhausted";
      List.iter
        (fun stage ->
          ignore (run_with_exit ~input 2 [ "dump"; stage; "--nat"; "-" ]))
        [ "hir"; "lossless" ]);
  it "should publish CLIF only within the exact output limit" (fun () ->
      let input = "open import Agda.Builtin.Nat\nmain : Nat\nmain = 42\n" in
      let complete = (run_with_exit ~input 0 [ "dump"; "clif"; "-" ]).stdout in
      let bound bytes =
        [ "dump"; "clif"; "--max-dump-bytes"; string_of_int bytes; "-" ]
      in
      let bytes = String.length complete in
      let exact = run_with_exit ~input 0 (bound bytes) in
      equal_string ~expected:complete exact.stdout;
      let over = run_with_exit ~input 3 (bound (bytes - 1)) in
      equal_string ~expected:"" over.stdout;
      containing over.stderr "CLIF dump byte budget exhausted");
  it "should share the exact native visit limit across result types" (fun () ->
      List.iter
        (fun (kind, literal) ->
          let aliases = Buffer.create 8_192 in
          Printf.bprintf aliases
            "open import Agda.Builtin.%s\na0 : %s\na0 = %s\n" kind kind literal;
          for index = 1 to 255 do
            Printf.bprintf aliases "a%d : %s\na%d = a%d\n" index kind index
              (index - 1)
          done;
          let input index =
            Buffer.contents aliases
            ^ Printf.sprintf "main : %s\nmain = a%d\n" kind index
          in
          let exact = run_with_exit ~input:(input 254) 0 [ "run"; "-" ] in
          equal_string ~expected:(literal ^ "\n") exact.stdout;
          List.iter
            (fun command ->
              let limited =
                run_with_exit ~input:(input 255) 3 (command @ [ "-" ])
              in
              equal_string ~expected:"" limited.stdout;
              containing limited.stderr "native lowering visit budget exhausted")
            [ [ "dump"; "clif" ]; [ "run" ] ])
        [ ("Bool", "false"); ("Nat", "0") ]);
  it "should show recoverable syntax and withhold rejected checked HIR"
    (fun () ->
      let malformed =
        run_with_exit ~input:"\255" 1
          [ "dump"; "lossless"; "--diagnostics"; "compact"; "-" ]
      in
      containing malformed.stdout "agx-ir lossless v1";
      containing malformed.stdout "concrete unavailable";
      containing malformed.stderr "lexical: invalid UTF-8";
      let incomplete =
        run_with_exit ~input:"U :" 1 [ "dump"; "lossless"; "-" ]
      in
      containing incomplete.stdout "agx-ir lossless v1";
      containing incomplete.stdout "concrete unavailable";
      containing incomplete.stderr "syntax";
      let unchecked =
        run_with_exit ~input:"bad : Set\nbad = Set\n" 1 [ "dump"; "hir"; "-" ]
      in
      equal_string ~expected:"" unchecked.stdout;
      containing unchecked.stderr "typing");
  it "should report a dump limit with no partial output" (fun () ->
      let identity = List.hd fixtures in
      List.iter
        (fun stage ->
          let bounded =
            run_with_exit 3 [ "dump"; stage; "--max-dump-bytes"; "1"; identity ]
          in
          equal_string ~expected:"" bounded.stdout;
          containing bounded.stderr "resource";
          ignore
            (run_with_exit 2
               [ "dump"; stage; "--max-dump-bytes"; "1048577"; identity ]);
          ignore (run_with_exit 2 [ "dump"; stage; identity; identity ]))
        [ "lossless"; "hir" ];
      let typing =
        run_with_exit 3 [ "dump"; "hir"; "--max-steps"; "0"; identity ]
      in
      equal_string ~expected:"" typing.stdout;
      let recovery =
        run_with_exit ~input:"\255" 3
          [ "dump"; "lossless"; "--max-dump-bytes"; "1"; "-" ]
      in
      equal_string ~expected:"" recovery.stdout;
      containing recovery.stderr "resource");
  it "should format, check formatting, and lint files" (fun () ->
      Exec.with_directory (fun directory ->
          let source = Filename.concat directory "style.agda" in
          write source "U : Set₁  \nU = Set  ";
          containing (run_with_exit 2 [ "fmt"; source; source ]).stderr
            "fmt writes one file to stdout; use --check for multiple files";
          ignore (run_with_exit 1 [ "fmt"; "--check"; source ]);
          containing (run_with_exit 1 [ "lint"; source ]).stderr
            "trailing whitespace";
          let formatted = (run_with_exit 0 [ "fmt"; source ]).stdout in
          write source formatted;
          ignore (run_with_exit 0 [ "fmt"; "--check"; source ]);
          equal_string ~expected:""
            (run_with_exit 0 [ "fmt"; "--check"; source; source ]).stdout;
          ignore (run_with_exit 0 [ "lint"; source ]);
          containing (run_with_exit 0 [ "check"; source ]).stdout
            "(1 definitions)";
          write source "\255";
          ignore (run_with_exit 1 [ "fmt"; source ]);
          write source "goal : Set\ngoal = ?\n";
          containing (run_with_exit 1 [ "lint"; source ]).stderr
            "visible unsolved goal"));
  it "should format a layout-sensitive program from standard input" (fun () ->
      let input =
        String.concat "\n"
          [
            "data Nat : Set where  ";
            "  {- The  constructor -}";
            "  zero : Nat  ";
            "";
            "δ : Nat";
            "δ = zero  ";
          ]
      in
      let formatted = run_with_exit ~input 0 [ "fmt"; "-" ] in
      equal_string ~expected:"" formatted.stderr;
      let source = formatted.stdout in
      ignore (run_with_exit ~input:source 0 [ "check"; "-" ]);
      ignore (run_with_exit ~input:source 0 [ "fmt"; "--check"; "-" ]);
      snapshot "format" source);
  it "should report an exact lint deletion and the remaining goal" (fun () ->
      let input = "δ : Set₁  \nδ = ?\n" in
      let result =
        run_with_exit ~input 1
          [ "lint"; "--diagnostics"; "rich"; "--color"; "never"; "-" ]
      in
      equal_string ~expected:"" result.stdout;
      snapshot "lint" result.stderr);
  it "should render proofs that check again" (fun () ->
      Exec.with_directory (fun directory ->
          let source = Filename.concat directory "proof.agda" in
          let signature = "id : (A : Set) → A → A\nid = " in
          write source (signature ^ "?\n");
          let proof = (run_with_exit 0 [ "prove"; source ]).stdout in
          (match String.split_on_char '\n' proof with
          | header :: candidate :: _ ->
              require
                (String.starts_with ~prefix:"proof " header)
                "missing proof header";
              write source (signature ^ candidate ^ "\n")
          | _ -> fail "missing rendered proof");
          containing (run_with_exit 0 [ "check"; source ]).stdout
            "(1 definitions)";
          write source (signature ^ "?\n");
          ignore (run_with_exit 3 [ "prove"; "--max-search"; "0"; source ]);
          write source "goal : Set\ngoal = ?\n";
          ignore (run_with_exit 1 [ "prove"; source ])));
  it "should print the same report for any number of domains" (fun () ->
      Exec.with_directory (fun directory ->
          let file name text =
            let path = Filename.concat directory name in
            write path text;
            path
          in
          let good =
            List.init 24 (fun index ->
                file
                  (Printf.sprintf "good%02d.agda" index)
                  (String.concat ""
                     (List.init (index + 1) (fun level ->
                          Printf.sprintf "U%d : Set₁\nU%d = Set\n" level level))))
          in
          (* What is printed does not depend on the number of domains. *)
          let in_turn = run_with_exit 0 ([ "check"; "--jobs"; "1" ] @ good) in
          let together = run_with_exit 0 ([ "check"; "--jobs"; "8" ] @ good) in
          let default = run_with_exit 0 ("check" :: good) in
          equal_string ~expected:in_turn.stdout together.stdout;
          equal_string ~expected:in_turn.stdout default.stdout;
          equal_int ~expected:24
            (List.length
               (List.filter
                  (fun line -> line <> "")
                  (String.split_on_char '\n' together.stdout)));
          containing together.stdout "good23.agda (24 definitions)";
          (* The first failing file ends the output where it would in turn: the
         files before it are reported, the ones after it are not. *)
          let bad = file "bad.agda" "bad : Set\nbad = Set\n" in
          let worse = file "worse.agda" "worse : Set\nworse = ?\n" in
          let mixed =
            List.filteri (fun index _ -> index < 3) good
            @ [ bad ]
            @ List.filteri (fun index _ -> index >= 3 && index < 6) good
            @ [ worse ]
          in
          List.iter
            (fun jobs ->
              let result =
                run_with_exit 1 ([ "check"; "--jobs"; jobs ] @ mixed)
              in
              containing result.stdout "good02.agda";
              require
                (not (Test.contains result.stdout "good03.agda"))
                "a file after the failure was reported";
              containing result.stderr "bad.agda:2:7";
              containing result.stderr "typing: Set₁ !=< Set";
              require
                (not (Test.contains result.stderr "worse.agda"))
                "a later failure was reported")
            [ "1"; "4" ];
          (* A missing file is an I/O failure for that file only. *)
          let missing = Filename.concat directory "missing.agda" in
          let result =
            run_with_exit 4
              ([ "check"; "--jobs"; "4" ] @ [ List.hd good; missing; bad ])
          in
          containing result.stdout "good00.agda";
          containing result.stderr "missing.agda: io:";
          (* With several domains every file has the whole step budget. *)
          ignore
            (run_with_exit 3
               ([ "check"; "--jobs"; "4"; "--max-steps"; "0" ] @ good));
          List.iter
            (fun arguments -> ignore (run_with_exit 2 arguments))
            [
              [ "check"; "--jobs"; "0"; List.hd good ];
              [ "check"; "--jobs"; "-2"; List.hd good ];
              [ "lint"; "--jobs"; "2"; List.hd good ];
            ]);
      (* Standard input is read by the calling domain, so it is checked in turn
     with the files around it. *)
      let identity = List.hd fixtures in
      let result =
        run_with_exit ~input:"U : Set₁\nU = Set\n" 0
          [ "check"; "--jobs"; "4"; identity; "-"; identity ]
      in
      containing result.stdout "<stdin> (1 definitions)");
  it "should charge reused imports against the serial step allowance" (fun () ->
      Exec.with_directory (fun directory ->
          let file name source =
            let path = Filename.concat directory (name ^ ".agda") in
            write path ("module " ^ name ^ " where\n" ^ source);
            path
          in
          let identity index =
            Printf.sprintf "f%d : (A : Set) → A → A\nf%d A x = x\n" index index
          in
          (* Keep the import above the minimum work for a checked snapshot. *)
          ignore (file "Shared" (String.concat "" (List.init 384 identity)));
          let root name = file name "open import Shared\nU : Set₁\nU = Set\n" in
          let preceding = List.map root [ "First"; "Second"; "Third" ] in
          let roots = preceding @ [ root "Fourth" ] in
          let arguments steps inputs =
            let options = [ "--jobs"; "1"; "--diagnostics"; "compact" ] in
            [ "check"; "--max-steps"; string_of_int steps ] @ options @ inputs
          in
          let sufficient = 32_768 in
          ignore (run_with_exit 0 (arguments sufficient roots));
          let cold = [ List.hd roots ] in
          let rec least_steps exhausted sufficient =
            if sufficient - exhausted = 1 then sufficient
            else
              let steps = exhausted + ((sufficient - exhausted) / 2) in
              let result = Exec.run (executable :: arguments steps cold) in
              match result.status with
              | Exec.Exited 0 -> least_steps exhausted steps
              | Exec.Exited 3 -> least_steps steps sufficient
              | _ -> fail (result.stdout ^ result.stderr)
          in
          let per_root = least_steps 0 sufficient in
          (* The fourth file still pays for its already checked import. *)
          let limited = run_with_exit 3 (arguments (7 * per_root / 2) roots) in
          let summary path = "checked " ^ path ^ " (1 definitions)\n" in
          equal_string
            ~expected:(String.concat "" (List.map summary preceding))
            limited.stdout;
          containing limited.stderr "Fourth.agda:1:1: resource:"));
  it "should check ordinary and literate modules in one import chain" (fun () ->
      Exec.with_directory (fun directory ->
          let path name = Filename.concat directory name in
          write (path "Leaf.lagda.tex")
            "\\section{Leaf}\n\
             \\begin{code}\n\
             {-# OPTIONS --safe #-}\n\
             module _ where\n\
             U : Set₁\n\
             U = Set\n\
             \\end{code}\n";
          write (path "Root.lagda.md")
            "Introduction\n\
             ```agda\n\
             {-# OPTIONS --safe #-}\n\
             module Root where\n\
             open import Leaf\n\
             ```\n\
             The result uses the imported type.\n\
             ```agda\n\
             T : Set₁\n\
             T = U\n\
             ```\n";
          write (path "RootTex.lagda")
            "\\begin{code}\n\
             module RootTex where\n\
             open import Root\n\
             T′ : Set₁\n\
             T′ = T\n\
             \\end{code}\n";
          write (path "Plain.agda")
            "module Plain where\nopen import RootTex\nZ : Set₁\nZ = T′\n";
          let inputs =
            List.map path
              [
                "Plain.agda"; "RootTex.lagda"; "Root.lagda.md"; "Leaf.lagda.tex";
              ]
          in
          let expected =
            String.concat ""
              (List.map
                 (fun file -> "checked " ^ file ^ " (1 definitions)\n")
                 inputs)
          in
          List.iter
            (fun jobs ->
              equal_string ~expected
                (run_with_exit 0
                   ([ "check"; "--safe"; "--jobs"; jobs ] @ inputs))
                  .stdout)
            [ "1"; "2" ];
          write (path "Leaf.lagda.tex")
            "\\begin{code}\n\
             module Leaf where\n\
             postulate U : Set₁\n\
             \\end{code}\n";
          containing
            (run_with_exit 1 [ "check"; "--safe"; path "Plain.agda" ]).stderr
            "postulates are not allowed with --safe";
          write (path "Leaf.lagda.tex") "Only prose\n";
          containing (run_with_exit 1 [ "check"; path "Plain.agda" ]).stderr
            "invalid or missing literate Agda code block"));
  it "should charge alternate formats and reject conflicting imports" (fun () ->
      Exec.with_directory (fun directory ->
          let path name = Filename.concat directory name in
          let root = path "Main.agda" in
          let alternate = path "Leaf.lagda.md" in
          write root "module Main where\nimport Leaf\n";
          write (path "Leaf.agda") "module Leaf where\n";
          write alternate "```agda\nmodule Leaf where\n```\n";
          let conflict = run_with_exit 1 [ "check"; root ] in
          containing conflict.stderr "[AmbiguousTopLevelModuleName]";
          containing conflict.stderr "Leaf.agda";
          containing conflict.stderr "Leaf.lagda.md";
          write alternate (String.make 100 'x');
          let exhausted =
            run_with_exit 3 [ "check"; "--max-bytes"; "64"; root ]
          in
          containing exhausted.stderr
            "Leaf.lagda.md: resource: source byte budget exhausted"));
  it "should resolve imports from a parsed qualified module header" (fun () ->
      Exec.with_directory (fun directory ->
          let nested = Filename.concat directory "Nested" in
          Unix.mkdir nested 0o700;
          let root = Filename.concat nested "Root.agda" in
          write
            (Filename.concat directory "Dependency.agda")
            "module Dependency where\nU : Set₁\nU = Set\n";
          write root
            "module Nested.Root where\n\
             open import Dependency\n\
             V : Set₁\n\
             V = U\n";
          equal_string
            ~expected:(Printf.sprintf "checked %s (1 definitions)\n" root)
            (run_with_exit 0 [ "check"; root ]).stdout;
          containing (run_with_exit 0 [ "dump"; "hir"; root ]).stdout
            "agx-ir hir v2";
          equal_string
            ~expected:(Printf.sprintf "no goals %s\n" root)
            (run_with_exit 0 [ "prove"; root ]).stdout));
  it "should use the file name for anonymous top-level modules" (fun () ->
      Exec.with_directory (fun directory ->
          let path file = Filename.concat directory file in
          write (path "Leaf.agda")
            "module _ where\n\
             open import Agda.Builtin.Nat\n\
             value : Nat\n\
             value = 42\n";
          let root = path "Main.agda" in
          write root
            "module _ where\n\
             open import Agda.Builtin.Nat\n\
             open import Leaf\n\
             main : Nat\n\
             main = value\n";
          equal_string
            ~expected:(Printf.sprintf "checked %s (1 definitions)\n" root)
            (run_with_exit 0 [ "check"; root ]).stdout;
          equal_string ~expected:"42\n" (run_with_exit 0 [ "run"; root ]).stdout));
  it "should require a declared name for an imported qualified module"
    (fun () ->
      Exec.with_directory (fun directory ->
          let nested = Filename.concat directory "Nested" in
          Unix.mkdir nested 0o700;
          let leaf = Filename.concat nested "Leaf.agda" in
          let root = Filename.concat directory "Root.agda" in
          write root "module Root where\nopen import Nested.Leaf\n";
          List.iter
            (fun header ->
              write leaf (header ^ "postulate A : Set\n");
              let result = run_with_exit 1 [ "check"; root ] in
              containing result.stderr
                "has the inferred module name Leaf instead of Nested.Leaf")
            [ ""; "module _ where\n" ];
          write leaf "module Nested.Leaf where\npostulate A : Set\n";
          ignore (run_with_exit 0 [ "check"; root ])));
  it "should reject a file name that cannot be an inferred module name"
    (fun () ->
      Exec.with_directory (fun directory ->
          List.iter
            (fun name ->
              let path = Filename.concat directory (name ^ ".agda") in
              write path "module _ where\npostulate A : Set\n";
              containing (run_with_exit 1 [ "check"; path ]).stderr
                "the file name cannot be used as an inferred module name")
            [ "Foo.Bar"; "123"; "Bad Name"; "_" ]));
  it "should infer names from a basename with leading and trailing trivia"
    (fun () ->
      Exec.with_directory (fun directory ->
          let root = Filename.concat directory " Main .agda" in
          write root
            "module _ where\n\
             open import Agda.Builtin.Nat\n\
             main : Nat\n\
             main = 42\n";
          equal_string ~expected:"42\n" (run_with_exit 0 [ "run"; root ]).stdout));
  it "should report import read failures in input order on every domain"
    (fun () ->
      Exec.with_directory (fun directory ->
          let good = Filename.concat directory "Good.agda" in
          let root = Filename.concat directory "Root.agda" in
          let fallback = Filename.concat directory "fallback" in
          write good "module Good where\n";
          write root "module Root where\nopen import Broken\n";
          Unix.mkdir (Filename.concat directory "Broken.agda") 0o700;
          Unix.mkdir fallback 0o700;
          write (Filename.concat fallback "Broken.agda") "module Broken where\n";
          let paths = [ "--include"; fallback; good; root; good ] in
          let serial = run_with_exit 4 ([ "check"; "--jobs"; "1" ] @ paths) in
          let parallel = run_with_exit 4 ([ "check"; "--jobs"; "2" ] @ paths) in
          equal_string
            ~expected:(Printf.sprintf "checked %s (0 definitions)\n" good)
            parallel.stdout;
          equal_string ~expected:serial.stdout parallel.stdout;
          containing serial.stderr "ag2o: io:";
          equal_string ~expected:serial.stderr parallel.stderr;
          List.iter
            (fun command ->
              let result =
                run_with_exit 4 (command @ [ "--include"; fallback; root ])
              in
              equal_string ~expected:"" result.stdout;
              equal_string ~expected:serial.stderr result.stderr)
            [ [ "prove" ]; [ "dump"; "hir" ] ]));
  it "should serve framed LSP messages and reject invalid framing" (fun () ->
      let frame message =
        Printf.sprintf "Content-Length: %d\r\n\r\n%s" (String.length message)
          message
      in
      let input =
        List.map frame
          [
            "{";
            "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"capabilities\":{}}}";
            "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"shutdown\"}";
            "{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}";
          ]
        |> String.concat ""
      in
      let result = run_with_exit ~environment:without_path ~input 0 [ "lsp" ] in
      equal_string ~expected:"" result.stderr;
      containing result.stdout "\"positionEncoding\":\"utf-16\"";
      containing result.stdout "\"code\":-32700";
      let headers =
        String.split_on_char '\n' result.stdout
        |> List.filter (fun line -> Test.contains line "Content-Length:")
      in
      equal_int ~expected:3 (List.length headers);
      containing
        (run_with_exit ~input:"Content-Length: -1\r\n\r\n" 2 [ "lsp" ]).stderr
        "protocol: invalid Content-Length";
      let incomplete =
        run_with_exit ~input:"Content-Length: 2\r\n\r\n{" 2 [ "lsp" ]
      in
      equal_string ~expected:"" incomplete.stdout;
      equal_string ~expected:"ag2o: protocol: truncated message body\n"
        incomplete.stderr;
      ignore (run_with_exit ~input:"" 1 [ "lsp" ]));
  it "should republish diagnostics when a range edits an open transitive import"
    (fun () ->
      Exec.with_directory (fun directory ->
          let includes = Filename.concat directory "include files" in
          Unix.mkdir includes 0o700;
          let good =
            "module Base where\nopen import Agda.Builtin.Nat\nx : Nat\nx = 1\n"
          in
          let bad_body =
            "open import Agda.Builtin.Bool\nx : Bool\nx = true\n"
          in
          let bad = "module Base where\n" ^ bad_body in
          write (Filename.concat includes "Base.agda") good;
          write
            (Filename.concat includes "Middle.agda")
            "module Middle where\nopen import Base public\n";
          let root = "file://" ^ directory ^ "/Root.agda" in
          let other = "file://" ^ directory ^ "/Other.agda" in
          let base = "file://" ^ directory ^ "/include%20files/Base.agda" in
          let json pairs = Json.object_ pairs in
          let str = Json.string in
          let integer = Json.int in
          let frame body =
            let body = Json.render body in
            Json_rpc.frame_header (String.length body) ^ body
          in
          let notify method_ fields =
            frame (Json_rpc.notification ~method_ (json fields))
          in
          let document ?version uri fields =
            ( "textDocument",
              json
                (("uri", str uri)
                ::
                (match version with
                | None -> fields
                | Some n -> ("version", integer n) :: fields)) )
          in
          let open_ uri source =
            notify "textDocument/didOpen"
              [
                document ~version:1 uri
                  [ ("languageId", str "agda"); ("text", str source) ];
              ]
          in
          let change version fields =
            notify "textDocument/didChange"
              [
                document ~version base [];
                ("contentChanges", Json.array [ json fields ]);
              ]
          in
          let point line =
            json [ ("line", integer line); ("character", integer 0) ]
          in
          let raw body = Json_rpc.frame_header (String.length body) ^ body in
          let input =
            String.concat ""
              [
                raw
                  {|{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}|};
                open_ root
                  "module Root where\n\
                   open import Agda.Builtin.Nat\n\
                   open import Middle\n\
                   n : Nat\n\
                   n = x\n";
                open_ other "module Other where\nU : Set₁\nU = Set\n";
                open_ base good;
                change 2
                  [
                    ("range", json [ ("start", point 1); ("end", point 4) ]);
                    ("text", str bad_body);
                  ];
                change 1 [ ("text", str good) ];
                change 3 [ ("text", str bad) ];
                notify "textDocument/didClose" [ document base [] ];
                raw {|{"jsonrpc":"2.0","id":2,"method":"shutdown"}|};
                raw {|{"jsonrpc":"2.0","method":"exit"}|};
              ]
          in
          let result =
            run_with_exit ~input 0 [ "lsp"; "--include"; includes ]
          in
          equal_string ~expected:"" result.stderr;
          let field value name = Json.member value name in
          let cursor = ref 0 in
          let next () =
            if !cursor = String.length result.stdout then raise End_of_file;
            let ch = result.stdout.[!cursor] in
            incr cursor;
            ch
          in
          let rec messages acc =
            match Json_rpc.read_length next with
            | None -> List.rev acc
            | Some length -> (
                let body =
                  Json.parse (String.sub result.stdout !cursor length)
                in
                cursor := !cursor + length;
                match (field body "method", field body "params") with
                | Some method_, Some params
                  when method_ = str "textDocument/publishDiagnostics" ->
                    messages (params :: acc)
                | _ -> messages acc)
          in
          let diagnostics = messages [] in
          let for_uri uri =
            List.filter
              (fun value -> field value "uri" = Some (str uri))
              diagnostics
          in
          let root_messages = for_uri root in
          equal_int ~expected:1 (List.length (for_uri other));
          List.iter
            (fun value ->
              assert_eq ~expected:(Some (integer 1)) (field value "version"))
            root_messages;
          match
            List.map (fun value -> field value "diagnostics") root_messages
          with
          | [
           Some (Json.Array []);
           Some (Json.Array []);
           Some (Json.Array [ error ]);
           Some (Json.Array []);
          ] ->
              containing (Json.render error) "Bool !=< Nat"
          | _ -> fail (Json.render (Json.array root_messages))));
  it "should render rich, compact, and JSON diagnostics from the owning source"
    (fun () ->
      Exec.with_directory (fun directory ->
          let broken = Filename.concat directory "Broken.agda" in
          let root = Filename.concat directory "Root.agda" in
          write broken "module Broken where\nbad : Set\nbad = Set\n";
          write root "module Root where\nopen import Broken\n";
          let rich =
            run_with_exit 1
              [ "check"; "--diagnostics"; "rich"; "--color"; "never"; root ]
          in
          containing rich.stderr "bad = ⟦Set⟧";
          containing rich.stderr "Broken.agda:3:7";
          let compact =
            run_with_exit 1 [ "check"; "--diagnostics"; "compact"; root ]
          in
          equal_int ~expected:2
            (List.length (String.split_on_char '\n' compact.stderr));
          containing compact.stderr "typing: Set₁ !=< Set";
          let json =
            run_with_exit 1 [ "check"; "--diagnostics"; "json"; root ]
          in
          containing json.stderr "\"schema\":1";
          containing json.stderr "\"message\":\"Set₁ !=< Set\"";
          require
            (not (String.contains json.stderr '\027'))
            "JSON contains terminal color";
          let style = Filename.concat directory "Style.agda" in
          write style "U : Set₁  \nU = Set\n";
          containing
            (run_with_exit 1 [ "lint"; "--diagnostics"; "json"; style ]).stderr
            "\"replacement\":\"\"";
          let colored =
            run_with_exit 1 [ "check"; "--color"; "always"; root ]
          in
          require
            (String.contains colored.stderr '\027')
            "explicit rich color was ignored";
          ignore (run_with_exit 2 [ "check"; "--diagnostics"; "unknown"; root ])));
  it "should reject oversized argument lists before reading anything" (fun () ->
      let path = "missing.agda" in
      let invalid =
        [
          ( [ "dump"; "hir"; "--max-dump-bytes"; "0"; path ],
            "between 1 and 1048576" );
          ( [ "dump"; "hir"; "--max-dump-bytes"; "1048577"; path ],
            "between 1 and 1048576" );
          ("check" :: List.init 1025 (fun _ -> path), "at most 1024 files");
        ]
      in
      List.iter
        (fun (arguments, message) ->
          let result = run_with_exit 2 arguments in
          equal_string ~expected:"" result.stdout;
          containing result.stderr message)
        invalid);
  it "should read standard input in order alongside ordinary files" (fun () ->
      let fixture = List.hd fixtures in
      let source = "U : Set₁\nU = Set\n" in
      let stdin = (run_with_exit ~input:source 0 [ "check"; "-" ]).stdout in
      let disk = (run_with_exit 0 [ "check"; fixture ]).stdout in
      let both files =
        run_with_exit ~input:source 0 ([ "check"; "--jobs"; "2" ] @ files)
      in
      let prefix = both [ "-"; fixture ] and suffix = both [ fixture; "-" ] in
      equal_string ~expected:(stdin ^ disk) prefix.stdout;
      equal_string ~expected:(disk ^ stdin) suffix.stdout;
      equal_string ~expected:"" prefix.stderr;
      equal_string ~expected:"" suffix.stderr);
  it "should report the number of lint diagnostics past the display limit"
    (fun () ->
      let source = String.concat "" (List.init 70 (fun _ -> "x  \n")) in
      let result =
        run_with_exit ~input:source 1
          [ "lint"; "--diagnostics"; "compact"; "--color"; "auto"; "-" ]
      in
      equal_string ~expected:"" result.stdout;
      containing result.stderr "6 more diagnostics omitted";
      let lines =
        List.filter (( <> ) "") (String.split_on_char '\n' result.stderr)
      in
      equal_int ~expected:65 (List.length lines));
  it "should read empty, special, oversized, and unreadable inputs" (fun () ->
      Exec.with_directory (fun directory ->
          let path name = Filename.concat directory name in
          write (path "Empty.agda") "";
          containing (run_with_exit 0 [ "check"; path "Empty.agda" ]).stdout
            "(0 definitions)";
          containing (run_with_exit 0 [ "check"; "/dev/null" ]).stdout
            "(0 definitions)";
          write (path "Root.agda") "module Root where\nopen import Lib\n";
          write (path "Lib.agda") "";
          containing (run_with_exit 0 [ "check"; path "Root.agda" ]).stdout
            "(0 definitions)";
          write (path "Lib.agda") ("module Lib where\n" ^ String.make 64 '\n');
          let limited =
            run_with_exit 3 [ "check"; "--max-bytes"; "64"; path "Root.agda" ]
          in
          equal_string ~expected:"" limited.stdout;
          Unix.chmod (path "Lib.agda") 0o000;
          let denied =
            Fun.protect
              ~finally:(fun () -> Unix.chmod (path "Lib.agda") 0o600)
              (fun () -> run_with_exit 4 [ "check"; path "Root.agda" ])
          in
          containing denied.stderr "Permission denied"));
  it "should withhold the executable when the host linker fails" (fun () ->
      Exec.with_directory (fun directory ->
          let bin = Filename.concat directory "bin" in
          Unix.mkdir bin 0o700;
          Unix.symlink "/usr/bin/false" (Filename.concat bin "cc");
          let environment =
            Unix.environment () |> Array.to_list
            |> List.filter (fun value ->
                   not (String.starts_with ~prefix:"PATH=" value))
            |> fun retained -> Array.of_list (("PATH=" ^ bin) :: retained)
          in
          let output = Filename.concat directory "program" in
          let good = "open import Agda.Builtin.Nat\nmain : Nat\nmain = 42\n" in
          let failed =
            run_with_exit ~environment ~input:good 4
              [ "build"; "-o"; output; "-" ]
          in
          containing failed.stderr "host cc exited with status 1";
          require (not (Sys.file_exists output)) "failed link was published";
          equal_int ~expected:1 (Array.length (Sys.readdir directory))));
  it "should reject incomplete build and language server arguments" (fun () ->
      List.iter
        (fun arguments ->
          let result = run_with_exit 2 arguments in
          equal_string ~expected:"" result.stdout;
          containing result.stderr "build requires -o OUTPUT")
        [
          [ "build"; "-" ];
          [ "build"; "-o"; "-"; "-" ];
          [ "build"; "-o"; ""; "-" ];
        ];
      containing (run_with_exit 0 [ "build"; "--help" ]).stdout
        "Usage: ag2o build";
      containing (run_with_exit 2 [ "lsp"; "--include"; "" ]).stderr
        "lsp expects up to 64 nonempty include directories";
      let many =
        List.concat_map
          (fun index -> [ "--include"; "dir" ^ string_of_int index ])
          (List.init 65 Fun.id)
      in
      containing (run_with_exit 2 ("lsp" :: many)).stderr
        "lsp expects up to 64 nonempty include directories");
  it "should report lexical nesting exhaustion as a tooling limit" (fun () ->
      let input = String.concat "" (List.init 300 (fun _ -> "{- ")) in
      List.iter
        (fun command ->
          let result = run_with_exit ~input 3 [ command; "-" ] in
          equal_string ~expected:"" result.stdout;
          equal_string ~expected:"<stdin>: resource: tooling budget exhausted\n"
            result.stderr)
        [ "fmt"; "lint" ])
