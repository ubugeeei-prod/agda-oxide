let describe, assert_eq, fail = Test.(describe, assert_eq, fail)

(* Compare every closed first-order top-level definition of each module with
   the checker's evaluator: the emitted ES module runs under Node, and the
   evaluator's normal form is lowered to a JavaScript literal beside it. *)

let check path source =
  match Check.run ~path (Source.of_string source) with
  | Ok checked -> Ok checked
  | Error (error : Check.diagnostic) -> Error error.message

(* A saturated constructor of literals, read back as a closed term. A
   partially applied constructor is a function, which is not compared. *)
let rec value_term checked (value : Core.value) =
  match value with
  | Core.VLit literal -> Some (Core.Lit literal)
  | Core.VCon (id, fields) -> (
      match Check.Hir.compiled_definition checked id with
      | _, Core.Constructor info when info.fields = List.length fields ->
          List.fold_left
            (fun acc field ->
              match (acc, value_term checked field) with
              | Some fn, Some argument -> Some (Core.App (fn, argument))
              | _ -> None)
            (Some (Core.Con id)) (List.rev fields)
      | _ -> None)
  | Core.VPi _ | Core.VSort _ | Core.VLevel _ -> Some (Core.Def Core.erased)
  | _ -> None

(* The module as emitted and again after lambda lifting, which native code
   consumes: both must agree with the evaluator. *)
type compiled = {
  module_texts : string list;
  wasm : (Wasm_emit.output * Wasm_emit.output, string) result;
      (** The lifted program as Wasm GC modules exporting its constants, with
          JavaScript strings and with owned strings. *)
  refused : (string * string) list;
  compared : int;
}

let first_line text =
  match String.index_opt text '\n' with
  | Some at -> String.sub text 0 at
  | None -> text

(* Lower all top-level definitions, dropping the roots that cannot be
   compiled and recording why. *)
let compile checked ~module_name =
  let names = Erase.top_level_names checked ~module_name in
  let refused, accepted =
    match Erase.lower checked ~module_name with
    | Ok _ -> ([], names)
    | Error _ ->
        List.partition_map
          (fun root ->
            match Erase.lower ~roots:[ root ] checked ~module_name with
            | Ok _ -> Right root
            | Error message -> Left (root, first_line message))
          names
  in
  match Erase.lower ~roots:accepted checked ~module_name with
  | Error message -> fail ("combined roots refused: " ^ message)
  | Ok program ->
      let exported = Js_emit.export_names program in
      let expected =
        List.filter_map
          (fun (export : Erase.export) ->
            match export.ty with
            | Erase.Ty_function _ -> None
            | _ -> (
                match
                  Check.Hir.normal_form checked ~steps:5_000_000
                    (Core.Def export.target)
                with
                | None -> None
                | Some value -> (
                    match value_term checked value with
                    | None -> None
                    | Some term -> (
                        match Erase.closed_value checked term with
                        | Error _ -> None
                        | Ok literal ->
                            let name =
                              fst
                                (List.find
                                   (fun (_, agda) ->
                                     String.equal agda export.name)
                                   exported)
                            in
                            (* Export names are identifiers: no escapes. *)
                            Some
                              (Printf.sprintf "  [\"%s\", () => (%s)],\n" name
                                 (Js_emit.expression literal))))))
          (Erase.exports program)
      in
      let compared = List.length expected in
      let constants =
        List.filter_map
          (fun (export : Erase.export) ->
            match export.ty with
            | Erase.Ty_function _ -> None
            | _ ->
                Option.map
                  (fun (name, _) -> (name, export.target))
                  (List.find_opt
                     (fun (_, agda) -> String.equal agda export.name)
                     exported))
          (Erase.exports program)
      in
      let expected =
        "export const $$expected = [\n" ^ String.concat "" expected ^ "];\n"
      in
      {
        module_texts =
          [
            (Js_emit.emit ~module_name program).javascript ^ expected;
            (* Every lifted definition stays a definition, as native code
               sees it. *)
            (Js_emit.emit ~inline:false ~module_name (Erase.lift program))
              .javascript ^ expected;
          ];
        wasm =
          (let lifted = Erase.lift program in
           match
             ( Wasm_emit.emit ~exports:constants lifted,
               Wasm_emit.emit ~strings:Wasm_emit.Owned_strings
                 ~exports:constants lifted )
           with
           | Ok js, Ok owned -> Ok (js, owned)
           | Error message, _ | _, Error message -> Error message);
        refused;
        compared;
      }

let driver =
  {|import * as fs from "node:fs";
const equal = (a, b) => {
  if (typeof a !== typeof b) return false;
  if (typeof a === "number") return Object.is(a, b);
  if (typeof a !== "object" || a === null) return a === b;
  const ka = Object.keys(a), kb = Object.keys(b);
  if (ka.length !== kb.length) return false;
  return ka.every((k, i) => k === kb[i] && equal(a[k], b[k]));
};
const show = (v) => JSON.stringify(v, (_, x) => typeof x === "bigint" ? x + "n" : typeof x === "function" ? "<function>" : x);
for (const file of process.argv.slice(2)) {
  let m;
  try { m = await import(file); } catch (e) { console.log(`${file}\terror\t${String(e).split("\n")[0]}`); continue; }
  for (const [name, expected] of m.$$expected) {
    const actual = m[name], wanted = expected();
    console.log(`${file}\t${equal(actual, wanted) ? "ok" : "mismatch"}\t${name}\t${equal(actual, wanted) ? "" : show(actual) + " vs " + show(wanted)}`);
  }
  // The same values from the Wasm GC modules, read back through their
  // readers: JavaScript strings through the builtins, then owned strings.
  for (const [suffix, prefix] of [[".wasm", "wasm"], [".owned.wasm", "owned"]]) {
    const wasm = file.replace(/\.mjs$/, suffix);
    if (!fs.existsSync(wasm)) continue;
    const records = JSON.parse(fs.readFileSync(wasm + ".json", "utf8"));
    const options = { builtins: ["js-string"], importedStringConstants: "'" };
    const { instance } = await WebAssembly.instantiate(fs.readFileSync(wasm), {}, options);
    const x = instance.exports;
    const decode = (v) => {
      switch (x.__kind(v)) {
        case 0: return x.__nat(v);
        case 1: return x.__bool(v) === 1;
        case 3: return null;
        case 4: return String.fromCodePoint(x.__char(v));
        case 5: {
          let s = "";
          for (let i = 0, n = x.__string_length(v); i < n; i++) s += String.fromCharCode(x.__string_unit(v, i));
          return s;
        }
        case 6: return x.__float(v);
        case 7: return BigInt.asUintN(64, x.__word(v));
        case 8: return "<function>";
      }
      const names = records[x.__datatype(v)];
      const out = names ? {} : { tag: x.__tag(v) };
      for (let i = 0; i < x.__size(v); i++) out[names ? names[i] : "f" + i] = decode(x.__field(v, i));
      return out;
    };
    for (const [name, expected] of m.$$expected) {
      let actual;
      try { actual = decode(x[name]()); } catch (e) { console.log(`${file}\t${prefix}-trap\t${name}\t${String(e).split("\n")[0]}`); continue; }
      const wanted = expected();
      console.log(`${file}\t${equal(actual, wanted) ? prefix + "-ok" : prefix + "-mismatch"}\t${name}\t${equal(actual, wanted) ? "" : show(actual) + " vs " + show(wanted)}`);
    }
  }
}
|}

let node_available =
  lazy
    (match Exec.run ~timeout:30. [ "node"; "--version" ] with
    | { status = Exec.Exited 0; _ } -> true
    | _ -> false
    | exception _ -> false)

(* Run each module and return the driver's lines by file. *)
let run_modules ?(timeout = 600.) ?wasm modules =
  Exec.with_directory (fun directory ->
      let files =
        List.mapi
          (fun index text ->
            let file =
              Filename.concat directory (Printf.sprintf "m%03d.mjs" index)
            in
            Exec.write_file file text;
            file)
          modules
      in
      let write name (output : Wasm_emit.output) =
        let file = Filename.concat directory name in
        Exec.write_file file output.bytes;
        let quote text =
          "\"" ^ String.concat "\\\"" (String.split_on_char '"' text) ^ "\""
        in
        Exec.write_file (file ^ ".json")
          ("{"
          ^ String.concat ","
              (List.map
                 (fun (id, names) ->
                   quote (string_of_int id)
                   ^ ":["
                   ^ String.concat "," (Array.to_list (Array.map quote names))
                   ^ "]")
                 output.records)
          ^ "}")
      in
      (match wasm with
      | Some (js, owned) ->
          write "m000.wasm" js;
          write "m000.owned.wasm" owned
      | None -> ());
      let script = Filename.concat directory "driver.mjs" in
      Exec.write_file script driver;
      let result =
        Exec.run ~timeout
          ~max_output:(64 * 1024 * 1024)
          ("node" :: "--stack-size=8000" :: script :: files)
      in
      (match result.status with
      | Exec.Exited 0 -> ()
      | Exec.Timed_out ->
          fail (Printf.sprintf "node ran longer than %.0f s" timeout)
      | _ -> fail ("node failed: " ^ result.stderr));
      let lines =
        String.split_on_char '\n' result.stdout
        |> List.filter (fun line -> line <> "")
      in
      List.map
        (fun file ->
          List.filter_map
            (fun line ->
              match String.split_on_char '\t' line with
              | f :: rest when String.equal f file -> Some rest
              | _ -> None)
            lines)
        files)

(* One module of the inventory: [verify javascript-rules] generates a run per
   playground example and owned fixture. A module that does not check is
   recorded as such. Each Node run has a time limit, each evaluator normal form
   a step budget, and each lowering its own budget, so a run is bounded. *)
let conformance it ~path ~case =
  it ("should agree with the evaluator on " ^ path) (fun () ->
      if not (Lazy.force node_available) then
        print_endline "node is not available; skipping the run"
      else
        let report = Buffer.create 1024 in
        (match check path (Exec.read_file path) with
        | Error _ -> Buffer.add_string report "does not check\n"
        | Ok checked -> (
            let module_name = Check.module_name ~path (Check.syntax checked) in
            let compiled = compile checked ~module_name in
            let wasm = Result.to_option compiled.wasm in
            match run_modules ~timeout:60. ?wasm compiled.module_texts with
            | [ all; lifted ] ->
                let wasm_lines, lines =
                  List.partition
                    (function
                      | ( "wasm-ok" | "wasm-mismatch" | "wasm-trap" | "owned-ok"
                        | "owned-mismatch" | "owned-trap" )
                        :: _ ->
                          true
                      | _ -> false)
                    all
                in
                if lifted <> lines then
                  fail
                    ("the lifted module disagrees: "
                    ^ String.concat " | " (List.map (String.concat " ") lifted)
                    );
                let failures =
                  List.filter (function "ok" :: _ -> false | _ -> true) lines
                in
                (match failures with
                | [] -> ()
                | lines ->
                    fail
                      (String.concat "\n" (List.map (String.concat " ") lines)));
                let ok = List.length lines in
                if ok <> compiled.compared then
                  fail "not every expected value ran";
                Printf.bprintf report "%d values agree\n" ok;
                (match compiled.wasm with
                | Error reason ->
                    Printf.bprintf report "wasm refused: %s\n" reason
                | Ok _ ->
                    let count tag =
                      List.length
                        (List.filter
                           (function t :: _ -> t = tag | [] -> false)
                           wasm_lines)
                    in
                    (match
                       List.filter
                         (function
                           | ("wasm-mismatch" | "owned-mismatch") :: _ -> true
                           | _ -> false)
                         wasm_lines
                     with
                    | [] -> ()
                    | lines ->
                        fail
                          (String.concat "\n"
                             (List.map (String.concat " ") lines)));
                    if
                      count "owned-ok" <> count "wasm-ok"
                      || count "owned-trap" <> count "wasm-trap"
                    then fail "owned strings and JavaScript strings disagree";
                    Printf.bprintf report "wasm: %d values agree, %d trapped\n"
                      (count "wasm-ok") (count "wasm-trap"));
                List.iter
                  (fun (root, reason) ->
                    Printf.bprintf report "refused %s: %s\n" root reason)
                  compiled.refused
            | _ -> fail "two modules"));
        let logical = ".x/fixtures/.snap/javascript/" ^ case ^ ".snap" in
        Snap.check
          ~file:("../.snap/javascript/" ^ case ^ ".snap")
          ~path:logical (Buffer.contents report))

(* The trusted bindings of ag2o-ffi_js, through the command line: the output
   names each binding it uses, and the host runs [main]. *)
let foreign it ~ag2o ~library =
  it "should run a program with trusted bindings and list them" (fun () ->
      if not (Lazy.force node_available) then
        print_endline "node is not available; skipping the run"
      else
        Exec.with_directory (fun directory ->
            let output = Filename.concat directory "hello.mjs" in
            let build =
              Exec.run ~timeout:120.
                [
                  ag2o;
                  "build";
                  "--target";
                  "js";
                  "--include";
                  library;
                  "-o";
                  output;
                  Filename.concat library "ffi_js/hello.agda";
                ]
            in
            (match build.status with
            | Exec.Exited 0 -> ()
            | _ -> fail build.stderr);
            let javascript = Exec.read_file output in
            assert_eq
              ~expected:
                "// Trusted foreign bindings: ffi_js.console.log, \
                 ffi_js.effect._>>=_, ffi_js.effect.pure."
              (List.nth (String.split_on_char '\n' javascript) 1);
            let run =
              Exec.run ~timeout:60.
                [
                  "node";
                  "-e";
                  Printf.sprintf "import(%S).then(m => m.main())" output;
                ]
            in
            assert_eq ~expected:"hello from Agda\nline 1\nline 2\nline 3\n"
              run.stdout))

(* The same bindings compiled to Wasm GC: [COMPILE WASM] pragmas become
   imports from the host module beside the binary, and an event listener
   re-enters the module through [__apply] and [__run]. Node has no DOM, so
   the driver lends the program a document of plain objects. *)
let foreign_wasm it ~ag2o ~library =
  let build ?file directory name source =
    let file =
      match file with
      | Some file -> file
      | None ->
          let file = Filename.concat directory (name ^ ".agda") in
          Exec.write_file file source;
          file
    in
    let output = Filename.concat directory (name ^ ".wasm") in
    let build =
      Exec.run ~timeout:120.
        [
          ag2o;
          "build";
          "--target";
          "wasm";
          "--include";
          library;
          "-o";
          output;
          file;
        ]
    in
    (match build.status with Exec.Exited 0 -> () | _ -> fail build.stderr);
    output
  in
  let run directory script =
    let file = Filename.concat directory "run.mjs" in
    Exec.write_file file script;
    let result = Exec.run ~timeout:60. [ "node"; file ] in
    (match result.status with
    | Exec.Exited 0 -> ()
    | _ -> fail ("node failed: " ^ result.stderr));
    result.stdout
  in
  it "should run a program with trusted bindings as Wasm and list them"
    (fun () ->
      if not (Lazy.force node_available) then
        print_endline "node is not available; skipping the run"
      else
        Exec.with_directory (fun directory ->
            let output =
              build
                ~file:(Filename.concat library "ffi_js/hello.agda")
                directory "hello" ""
            in
            let host = Filename.remove_extension output ^ ".mjs" in
            assert_eq
              ~expected:
                "// Trusted bindings: ffi_js.console.log, ffi_js.effect._>>=_, \
                 ffi_js.effect.pure"
              (List.hd (String.split_on_char '\n' (Exec.read_file host)));
            assert_eq ~expected:"hello from Agda\nline 1\nline 2\nline 3\n"
              (run directory
                 (Printf.sprintf
                    "import * as fs from \"node:fs\";\n\
                     import { instantiate } from %S;\n\
                     const x = await instantiate(fs.readFileSync(%S));\n\
                     x.__run(x.main());\n"
                    host output))));
  it "should call the DOM through imports and run listeners from the host"
    (fun () ->
      if not (Lazy.force node_available) then
        print_endline "node is not available; skipping the run"
      else
        Exec.with_directory (fun directory ->
            let output =
              build directory "clicks"
                {|module clicks where
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.String using (String; primStringAppend)
open import ffi_js.effect using (JS; pure; _>>=_; _>>_)
open import ffi_js.dom using (window; Window-document; Document-createElement;
  Element-as-Node; Node-as-EventTarget; EventTarget-addEventListener;
  Event-type; Element-setAttribute; Element-getAttribute; Node-appendChild;
  Document-as-Node; set-Node-textContent)

main : JS ⊤
main =
  window >>= λ w → Window-document w >>= λ d →
  Document-createElement d "button" >>= λ b →
  Element-setAttribute b "class" "counter" >>
  EventTarget-addEventListener (Node-as-EventTarget (Element-as-Node b)) "click"
    (λ e → Event-type e >>= λ t → Element-getAttribute b "class" >>= λ c →
      set-Node-textContent (Element-as-Node b) (shown t c)) >>
  Node-appendChild (Document-as-Node d) (Element-as-Node b) >> pure _
  where
  shown : String → Maybe String → Maybe String
  shown t (just c) = just (primStringAppend t (primStringAppend " on " c))
  shown t nothing = nothing
|}
            in
            let host = Filename.remove_extension output ^ ".mjs" in
            assert_eq ~expected:"click on counter\n"
              (run directory
                 (Printf.sprintf
                    "import * as fs from \"node:fs\";\n\
                     import { instantiate } from %S;\n\
                     const node = () => ({ attributes: {}, listeners: {}, \
                     children: [],\n\
                    \  setAttribute(k, v) { this.attributes[k] = v; },\n\
                    \  getAttribute(k) { return k in this.attributes ? \
                     this.attributes[k] : null; },\n\
                    \  addEventListener(t, f) { this.listeners[t] = f; },\n\
                    \  appendChild(c) { this.children.push(c); return c; } });\n\
                     const document = Object.assign(node(), { createElement: \
                     (tag) => Object.assign(node(), { tag }) });\n\
                     globalThis.document = document;\n\
                     const x = await instantiate(fs.readFileSync(%S));\n\
                     x.__run(x.main());\n\
                     const button = document.children[0];\n\
                     button.listeners.click({ type: \"click\" });\n\
                     console.log(button.textContent);\n"
                    host output))))

(* The DOM bindings of ag2o-ffi_js come from webidl.generate, a safe Agda
   program that this backend compiles. Regenerating them from the WebIDL
   source must reproduce the committed module byte for byte. *)
let bindings it ~ag2o ~library ~webidl =
  it "should regenerate the DOM bindings from their WebIDL" (fun () ->
      if not (Lazy.force node_available) then
        print_endline "node is not available; skipping the run"
      else
        Exec.with_directory (fun directory ->
            let output = Filename.concat directory "generate.mjs" in
            let build =
              Exec.run ~timeout:120.
                [
                  ag2o;
                  "build";
                  "--target";
                  "js";
                  "--export";
                  "generate";
                  "-o";
                  output;
                  Filename.concat webidl "webidl/generate.agda";
                ]
            in
            (match build.status with
            | Exec.Exited 0 -> ()
            | _ -> fail build.stderr);
            let source = Filename.concat library "ffi_js/dom.webidl" in
            let run =
              Exec.run ~timeout:60.
                ~max_output:(4 * 1024 * 1024)
                [
                  "node";
                  "-e";
                  Printf.sprintf
                    "import(%S).then(m => \
                     process.stdout.write(m.generate(\"ffi_js.dom\", \
                     require(\"node:fs\").readFileSync(%S, \"utf8\"))))"
                    output source;
                ]
            in
            assert_eq
              ~expected:
                (Exec.read_file (Filename.concat library "ffi_js/dom.agda"))
              run.stdout))

let () =
  describe "JavaScript backend" @@ fun it ->
  match Array.to_list Sys.argv with
  | [ _; "case"; path; case ] -> conformance it ~path ~case
  | [ _; "sample"; ag2o; library; webidl ] ->
      foreign it ~ag2o ~library;
      foreign_wasm it ~ag2o ~library;
      bindings it ~ag2o ~library ~webidl;
      it
        "should compute the evaluator's values for a program with data, \
         records and strings" (fun () ->
          if not (Lazy.force node_available) then
            print_endline "node is not available; skipping the run"
          else
            let source =
              {|module sample where
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String; primStringAppend; primShowNat; primStringToList; primStringFromList)
open import Agda.Builtin.Sigma using (Σ; _,_)

data Tree (A : Set) : Set where
  leaf : Tree A
  node : Tree A → A → Tree A → Tree A

insert : Nat → Tree Nat → Tree Nat
insert x leaf = node leaf x leaf
insert x (node l y r) with x < y
... | true = node (insert x l) y r
... | false = node l y (insert x r)

toList : {A : Set} → Tree A → List A → List A
toList leaf acc = acc
toList (node l x r) acc = toList l (x ∷ toList r acc)

foldr : {A B : Set} → (A → B → B) → B → List A → B
foldr f z [] = z
foldr f z (x ∷ xs) = f x (foldr f z xs)

triangle : Nat → Nat → Nat
triangle zero acc = acc
triangle (suc n) acc = triangle n (acc + suc n)

sorted : List Nat
sorted = toList (foldr insert leaf (5 ∷ 3 ∷ 8 ∷ 1 ∷ 4 ∷ [])) []

shown : String
shown = foldr (λ n s → primStringAppend (primShowNat n) (primStringAppend "," s)) "" sorted

big : Nat
big = triangle 1000 0 * 123456789123456789

pair : Σ Nat (λ _ → String)
pair = 3 , "three"

reversed : String
reversed = primStringFromList (foldr (λ c acc → foldr _∷_ (c ∷ []) acc) [] (primStringToList "héllo→"))

open import Agda.Builtin.Char using (Char; primToLower; primToUpper; primIsAlpha; primIsPrint)
open import Agda.Builtin.String using (primShowString)

-- Simple case mappings and predicates from the checker's Unicode tables.
cased : List Char
cased = foldr (λ c acc → primToLower c ∷ primToUpper c ∷ acc) [] (primStringToList "İßǅΣ")

classified : List Bool
classified = foldr (λ c acc → primIsAlpha c ∷ primIsPrint c ∷ acc) [] (primStringToList "a1\x378\x1F6DC")

escaped : String
escaped = primShowString "tab\there\x7f\x378 1"
|}
            in
            let checked =
              match check "sample.agda" source with
              | Ok checked -> checked
              | Error message -> fail message
            in
            let compiled = compile checked ~module_name:"sample" in
            assert_eq ~expected:[] compiled.refused;
            assert_eq ~show:string_of_int ~expected:8 compiled.compared;
            match run_modules compiled.module_texts with
            | [ lines; lifted ] ->
                assert_eq ~expected:lines lifted;
                assert_eq ~expected:8 (List.length lines);
                List.iter
                  (fun line ->
                    match line with
                    | "ok" :: _ -> ()
                    | _ -> fail (String.concat " " line))
                  lines
            | _ -> fail "two modules")
  | _ -> fail "expected sample AG2O FFI_JS WEBIDL, or case PATH GROUP/NAME"
