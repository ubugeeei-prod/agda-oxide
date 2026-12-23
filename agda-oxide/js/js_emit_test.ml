module RuntimeTest = Js_runtime_test

let describe, assert_eq, fail = Test.(describe, assert_eq, fail)

let check, compile, node_available, run_modules =
  RuntimeTest.(check, compile, node_available, run_modules)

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

(* The UI runtime of ag2o-ffi_ui, written in Agda, compiled with a keyed
   list to JavaScript and to Wasm. Both builds run on a small DOM under
   Node and must give the same HTML after each click, and a kept key must
   keep its node. *)
let ui_runtime it ~ag2o ~includes =
  it "should run the Agda UI runtime alike as JavaScript and as Wasm" (fun () ->
      if not (Lazy.force node_available) then
        print_endline "node is not available; skipping the run"
      else
        Exec.with_directory (fun directory ->
            let file name = Filename.concat directory name in
            Exec.write_file (file "keyed_todos.agda")
              {agda|{-# OPTIONS --safe --without-K --html-syntax --erasure #-}

-- A keyed list with buttons that add, remove and reorder items. Each item's
-- key is its text, so an item that stays keeps its node.
module keyed_todos where

open import prelude.list using (List; []; _∷_; _++_; reverse; drop)
open import prelude.nat using (ℕ; suc)
open import prelude.string using (String; _≟ˢ_; _++ˢ_; from-list; show-ℕ)
open import prelude.logic using (⊤)
open import ui.html using (div; ul; li; button; class; click)

record Backend : Set where

open import ui.core Backend using
  ( _>>=_; _>>_; return; signal; observe; constant; sample; modify; react
  ; attr; text; show; element; for; []; _∷_; Action; ClientView
  )

-- Append a numbered item.
add : ∀ {R} → R (List String) → R ℕ → Action R ⊤
add items next = do
  n ← sample (observe next)
  modify next suc
  modify items (λ xs → xs ++ (("item " ++ˢ from-list (show-ℕ n)) ∷ []))

todos : ClientView
todos = do
  items ← signal ("milk" ∷ "eggs" ∷ "bread" ∷ [])
  next ← signal 0
  return html⟦
    <div class="todos">
      <ul>
        <For each={observe items} key={λ item → item} by={_≟ˢ_}>
          {λ item → html⟦<li>{constant item}</li>⟧}
        </For>
      </ul>
      <button onClick={add items next}>Add</button>
      <button onClick={modify items (drop 1)}>Remove first</button>
      <button onClick={modify items reverse}>Reverse</button>
    </div>
  ⟧
|agda};
            Exec.write_file (file "todos_main.agda")
              {agda|{-# OPTIONS --without-K --erasure #-}
module todos_main where
open import Agda.Builtin.Unit using (⊤)
open import ffi_js.effect using (JS)
open import keyed_todos using (todos; Backend)
open import ffi_ui.run Backend using (start)
main : JS ⊤
main = start "html-app" todos
|agda};
            Exec.write_file (file "fake_dom.mjs")
              {js|// A small DOM for Node: enough for the UI runtime, serialised as HTML.
class N {
  constructor() { this.parentNode = null; this.children = []; }
  appendChild(c) { if (c.parentNode) c.parentNode.removeChild(c); c.parentNode = this; this.children.push(c); return c; }
  removeChild(c) { const i = this.children.indexOf(c); if (i < 0) throw new Error("not a child"); this.children.splice(i, 1); c.parentNode = null; return c; }
  set textContent(v) { for (const c of this.children) c.parentNode = null; this.children = []; if (v) this.appendChild(new T(v)); }
}
class T extends N { constructor(data) { super(); this.data = data; } html() { return this.data.replace(/&/g, "&amp;").replace(/</g, "&lt;"); } }
class E extends N {
  constructor(tag) { super(); this.tagName = tag.toUpperCase(); this.attributes = new Map(); this.listeners = {}; this.value = ""; }
  setAttribute(k, v) { this.attributes.set(k, String(v)); }
  getAttribute(k) { return this.attributes.has(k) ? this.attributes.get(k) : null; }
  removeAttribute(k) { this.attributes.delete(k); }
  addEventListener(t, f) { (this.listeners[t] ??= []).push(f); }
  dispatch(type, extra = {}) { for (const f of this.listeners[type] ?? []) f({ type, target: this, ...extra }); }
  html() { const a = [...this.attributes].map(([k, v]) => ` ${k}="${v}"`).join(""); const t = this.tagName.toLowerCase(); return `<${t}${a}>${this.children.map((c) => c.html()).join("")}</${t}>`; }
  find(pred) { if (pred(this)) return this; for (const c of this.children) if (c instanceof E) { const f = c.find(pred); if (f) return f; } return null; }
  all(pred, out = []) { if (pred(this)) out.push(this); for (const c of this.children) if (c instanceof E) c.all(pred, out); return out; }
}
export function install() {
  const body = new E("body");
  const document = { body, createElement: (t) => new E(t), createTextNode: (d) => new T(d), getElementById: (id) => body.find((e) => e.getAttribute("id") === id) };
  globalThis.document = document;
  globalThis.window = globalThis;
  return document;
}
|js};
            Exec.write_file (file "run.mjs")
              {js|import * as fs from "node:fs";
import { install } from "./fake_dom.mjs";
const document = install();
const root = document.createElement("div");
root.setAttribute("id", "html-app");
document.body.appendChild(root);
if (process.argv[2] === "wasm") {
  const { instantiate } = await import("./todos.mjs");
  const x = await instantiate(fs.readFileSync(new URL("./todos.wasm", import.meta.url)));
  x.__run(x.main());
} else {
  (await import("./todos_js.mjs")).main();
}
const button = (i) => root.all((e) => e.tagName === "BUTTON")[i];
const items = () => new Map(root.all((e) => e.tagName === "LI").map((li) => [li.children[0].data, li]));
console.log(root.html());
const before = items();
button(0).dispatch("click");
console.log(root.html());
button(2).dispatch("click");
console.log(root.html());
const after = items();
console.log("kept " + [...before].every(([k, n]) => after.get(k) === n));
button(1).dispatch("click");
console.log(root.html());
|js};
            let build target output =
              let result =
                Exec.run ~timeout:300.
                  ([ ag2o; "build"; "--target"; target ]
                  @ List.concat_map
                      (fun d -> [ "--include"; d ])
                      (directory :: includes)
                  @ [
                      "--export";
                      "main";
                      "-o";
                      file output;
                      file "todos_main.agda";
                    ])
              in
              match result.status with
              | Exec.Exited 0 -> ()
              | _ -> fail result.stderr
            in
            build "js" "todos_js.mjs";
            build "wasm" "todos.wasm";
            let run target =
              let result =
                Exec.run ~timeout:60. [ "node"; file "run.mjs"; target ]
              in
              (match result.status with
              | Exec.Exited 0 -> ()
              | _ -> fail ("node failed: " ^ result.stderr));
              result.stdout
            in
            let javascript = run "js" in
            assert_eq ~expected:javascript (run "wasm");
            let list items =
              {|<div id="html-app"><div class="todos"><ul><span style="display: contents">|}
              ^ String.concat ""
                  (List.map (fun i -> "<li>" ^ i ^ "</li>") items)
              ^ {|</span></ul><button>Add</button><button>Remove first</button><button>Reverse</button></div></div>|}
              ^ "\n"
            in
            assert_eq
              ~expected:
                (list [ "milk"; "eggs"; "bread" ]
                ^ list [ "milk"; "eggs"; "bread"; "item 0" ]
                ^ list [ "item 0"; "bread"; "eggs"; "milk" ]
                ^ "kept true\n"
                ^ list [ "bread"; "eggs"; "milk" ])
              javascript))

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
  | _ :: "sample" :: ag2o :: library :: webidl :: includes ->
      foreign it ~ag2o ~library;
      ui_runtime it ~ag2o ~includes:(library :: includes);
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

open import Agda.Builtin.Char using (primCharToNat)

-- A fold over the code points, compiled to a loop over the string.
advance : Nat → Nat → Nat
advance n i with n < 65536
... | true = suc i
... | false = suc (suc i)

size-of : List Char → Nat → Nat
size-of [] i = i
size-of (c ∷ cs) i = size-of cs (advance (primCharToNat c) i)

measured : Nat
measured = size-of (primStringToList "héllo 𝔸gda") 0
|}
            in
            let checked =
              match check "sample.agda" source with
              | Ok checked -> checked
              | Error message -> fail message
            in
            let compiled = compile checked ~module_name:"sample" in
            assert_eq ~expected:[] compiled.refused;
            assert_eq ~show:string_of_int ~expected:9 compiled.compared;
            (* The fold over primStringToList is a loop over the string. *)
            List.iter
              (fun text ->
                let contains needle =
                  let n = String.length needle in
                  let rec go i =
                    i + n <= String.length text
                    && (String.sub text i n = needle || go (i + 1))
                  in
                  go 0
                in
                if not (contains "size_of$chars") then
                  fail "the string fold was not fused")
              compiled.module_texts;
            match run_modules compiled.module_texts with
            | [ lines; lifted ] ->
                assert_eq ~expected:lines lifted;
                assert_eq ~expected:9 (List.length lines);
                List.iter
                  (fun line ->
                    match line with
                    | "ok" :: _ -> ()
                    | _ -> fail (String.concat " " line))
                  lines
            | _ -> fail "two modules");
      RuntimeTest.register it;
      Js_names_test.register it;
      Js_expressions_test.register it;
      Js_inline_test.register it;
      Js_declarations_test.register it
  | _ -> fail "expected sample AG2O FFI_JS WEBIDL, or case PATH GROUP/NAME"
