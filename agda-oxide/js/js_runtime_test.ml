module JsEmit = Js_emit
module WasmEmit = Wasm_emit

let assert_eq, fail = Test.(assert_eq, fail)

(* Compare every closed first-order top-level definition of each module with
   the checker's evaluator: the emitted ES module runs under Node, and the
   evaluator's normal form is lowered to a JavaScript literal beside it. *)

let check path source =
  match Check.run ~path (Source.of_string source) with
  | Ok checked -> Ok checked
  | Error (error : Check.diagnostic) -> Error error.message

(* A saturated constructor of literals, read back as a closed term. A
   partially applied constructor is a function, which is not compared. *)
let rec value_term checked (value : Term.value) =
  match value with
  | Term.VLit literal -> Some (Term.Lit literal)
  | Term.VCon (id, fields) -> (
      match Check.Hir.compiled_definition checked id with
      | _, Term.Constructor info when info.fields = List.length fields ->
          List.fold_left
            (fun acc (field : Term.operand) ->
              match (acc, value_term checked field.operand_raw) with
              | Some fn, Some argument -> Some (Term.App (fn, argument))
              | _ -> None)
            (Some (Term.Con id)) (List.rev fields)
      | _ -> None)
  | Term.VPi _ | Term.VSort _ | Term.VLevel _ -> Some (Term.Def Term.erased)
  | _ -> None

(* The module as emitted and again after lambda lifting, which native code
   consumes: both must agree with the evaluator. *)
type compiled = {
  module_texts : string list;
  wasm : (WasmEmit.output * WasmEmit.output, string) result;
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
      let exported = JsEmit.export_names program in
      let expected =
        List.filter_map
          (fun (export : Erase.export) ->
            match export.ty with
            | Erase.Ty_function _ -> None
            | _ -> (
                match
                  Check.Hir.normal_form checked ~steps:5_000_000
                    (Term.Def export.target)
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
                                 (JsEmit.expression literal))))))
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
            (JsEmit.emit ~module_name program).javascript ^ expected;
            (* Every lifted definition stays a definition, as native code
               sees it. *)
            (JsEmit.emit ~inline:false ~module_name (Erase.lift program))
              .javascript ^ expected;
          ];
        wasm =
          (let lifted = Erase.lift program in
           match
             ( WasmEmit.emit ~names:true ~exports:constants lifted,
               WasmEmit.emit ~strings:WasmEmit.Owned_strings ~exports:constants
                 lifted )
           with
           | Ok js, Ok owned -> Ok (js, owned)
           | Error message, _ | _, Error message -> Error message);
        refused;
        compared;
      }

let driver =
  {|import * as fs from "node:fs";
const $strings = (exports) => ({
  length: (s) => s.length,
  charCodeAt: (s, i) => s.charCodeAt(i),
  concat: (a, b) => a + b,
  substring: (s, start, end) => s.substring(start, end),
  equals: (a, b) => a === b,
  fromCharCodeArray: (array, start, end) => {
    let s = "";
    for (let i = start; i < end; i++) s += String.fromCharCode(exports().__unit_at(array, i));
    return s;
  },
});
// The string builtins where the engine has them, else their polyfill.
const $load = async (bytes) => {
  let instance;
  const module = await WebAssembly.compile(bytes, { builtins: ["js-string"], importedStringConstants: "'" });
  const imported = {}, constants = {};
  for (const { module: from, name } of WebAssembly.Module.imports(module)) {
    if (from === "wasm:js-string") imported[from] = $strings(() => instance.exports);
    if (from === "'") constants[name] = name;
  }
  if (Object.keys(constants).length > 0) imported["'"] = constants;
  instance = await WebAssembly.instantiate(module, imported);
  return instance;
};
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
    const instance = await $load(fs.readFileSync(wasm));
    const x = instance.exports;
    const decode = (v) => {
      switch (x.__kind(v)) {
        case 0: { const n = x.__nat(v); return n <= 9007199254740991n ? Number(n) : n; }
        case 9: {
          let n = 0n;
          for (let i = x.__nat_limbs(v) - 1; i >= 0; i--) n = (n << 32n) | BigInt(x.__nat_limb(v, i) >>> 0);
          return n;
        }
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
      let write name (output : WasmEmit.output) =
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

let register it =
  (* A natural up to 2⁵³ − 1 is a number and a larger one a bigint, so
     the driver's comparison, which tells the two apart, checks that
     every result is normalised. The Wasm build must agree. *)
  it "should keep naturals normalised across 2⁵³" (fun () ->
      if not (Lazy.force node_available) then
        print_endline "node is not available; skipping the run"
      else
        let source =
          {|module sample where
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _-_; _<_; _==_; div-helper; mod-helper)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String; primShowNat)
open import Agda.Builtin.Int using (Int; pos; negsuc; primShowInteger)
open import Agda.Builtin.Float using (Float; primNatToFloat)
open import Agda.Builtin.Word using (Word64; primWord64FromNat; primWord64ToNat)
open import Agda.Builtin.Char using (Char; primNatToChar)

pred : Nat → Nat
pred zero = zero
pred (suc n) = n

three? : Nat → Bool
three? 3 = true
three? _ = false

safe over over1 : Nat
safe = 9007199254740991
over = 9007199254740992
over1 = 9007199254740993

sums : List Nat
sums = safe + 0 ∷ safe + 1 ∷ safe + 2 ∷ suc safe ∷ suc (suc safe) ∷ 4503599627370496 + 4503599627370495 ∷ 4503599627370496 + 4503599627370496 ∷ []

differences : List Nat
differences = over - 1 ∷ over1 - 2 ∷ over - over ∷ safe - over ∷ (over * over) - (over * over - 5) ∷ []

products : List Nat
products = 94906265 * 94906265 ∷ 94906267 * 94906267 ∷ safe * 1 ∷ safe * 2 ∷ 3 * 3002399751580331 ∷ 0 * over ∷ []

predecessors : List Nat
predecessors = pred over ∷ pred over1 ∷ pred (suc safe) ∷ []

quotients : List Nat
quotients = div-helper 0 1 over 1 ∷ div-helper 0 0 over1 0 ∷ mod-helper 0 2 over1 2 ∷ div-helper safe 0 1 0 ∷ mod-helper safe 5 3 7 ∷ div-helper 0 safe over1 0 ∷ mod-helper 0 safe over1 0 ∷ []

comparisons : List Bool
comparisons = (safe < over) ∷ (over < safe) ∷ (over == over) ∷ (over == suc safe) ∷ (safe == over) ∷ three? (over - safe + 2) ∷ three? (over - 1) ∷ []

shown : List String
shown = primShowNat over1 ∷ primShowInteger (negsuc safe) ∷ primShowInteger (pos over) ∷ []

words : List Nat
words = primWord64ToNat (primWord64FromNat over1) ∷ primWord64ToNat (primWord64FromNat 18446744073709551617) ∷ primWord64ToNat (primWord64FromNat 18446744073709551615) ∷ []

floats : List Float
floats = primNatToFloat over1 ∷ primNatToFloat safe ∷ []

codes : List Char
codes = primNatToChar (over + 65) ∷ []
|}
        in
        let checked =
          match check "sample.agda" source with
          | Ok checked -> checked
          | Error message -> fail message
        in
        let compiled = compile checked ~module_name:"sample" in
        assert_eq ~expected:[] compiled.refused;
        (* The runtime's conversions for hosts. *)
        let helpers =
          "export const $$helpers = [natToNumber(5), natFromNumber(7), \
           natCompare(1, 2n ** 60n), natCompare(2n ** 60n, 2n ** 60n), \
           natCompare(9, 2), (() => { try { natToNumber(2n ** 60n); return \
           \"no\"; } catch (e) { return e.name; } })(), (() => { try { \
           natFromNumber(-1); return \"no\"; } catch (e) { return e.name; } \
           })()];\n\
           $$expected.push([\"$$helpers\", () => [5, 7, -1, 0, 1, \
           \"RangeError\", \"RangeError\"]]);\n"
        in
        let texts = List.map (fun t -> t ^ helpers) compiled.module_texts in
        let wasm = Result.to_option compiled.wasm in
        if wasm = None then fail "the Wasm build was refused";
        match run_modules ?wasm texts with
        | [ all; lifted ] ->
            let wasm_lines, lines =
              List.partition
                (function
                  | tag :: _ ->
                      String.starts_with ~prefix:"wasm-" tag
                      || String.starts_with ~prefix:"owned-" tag
                  | [] -> false)
                all
            in
            assert_eq ~expected:lines lifted;
            assert_eq ~expected:(compiled.compared + 1) (List.length lines);
            (* The Wasm module has no [$$helpers]; everything else agrees. *)
            List.iter
              (function
                | ("wasm-ok" | "owned-ok") :: _ -> ()
                | ("wasm-trap" | "owned-trap") :: "$$helpers" :: _ -> ()
                | line -> fail (String.concat " " line))
              wasm_lines;
            assert_eq
              ~expected:(2 * (compiled.compared + 1))
              (List.length wasm_lines);
            List.iter
              (fun line ->
                match line with
                | "ok" :: _ -> ()
                | _ -> fail (String.concat " " line))
              lines
        | _ -> fail "two modules")
