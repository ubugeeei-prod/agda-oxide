module JsEmit = Js_emit
module WasmEmit = Wasm_emit

let describe, assert_eq, fail = Test.(describe, assert_eq, fail)

(* Each closed value the Wasm module computes is read back through its
   exported readers and compared with the evaluator's normal form, written as
   the JavaScript backend writes values. *)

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

let node_available =
  lazy
    (match Exec.run ~timeout:30. [ "node"; "--version" ] with
    | { status = Exec.Exited 0; _ } -> true
    | _ -> false
    | exception _ -> false)

let driver =
  {|const fs = require("node:fs");
const [wasm, expectedFile, recordsFile] = process.argv.slice(2);
const expected = JSON.parse(fs.readFileSync(expectedFile, "utf8"));
const records = JSON.parse(fs.readFileSync(recordsFile, "utf8"));
const equal = (a, b) => {
  if (typeof a !== typeof b) return false;
  if (typeof a === "number") return Object.is(a, b);
  if (typeof a !== "object" || a === null) return a === b;
  const ka = Object.keys(a), kb = Object.keys(b);
  return ka.length === kb.length && ka.every((k, i) => k === kb[i] && equal(a[k], b[k]));
};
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
$load(fs.readFileSync(wasm)).then((instance) => {
  const x = instance.exports;
  const text = (s) => {
    let out = "";
    for (let i = 0, n = x.__string_length(s); i < n; i++) out += String.fromCharCode(x.__string_unit(s, i));
    return out;
  };
  const decode = (v) => {
    switch (x.__kind(v)) {
      case 0: { const n = x.__nat(v); return n <= 9007199254740991n ? Number(n) : n; }
      case 1: return x.__bool(v) === 1;
      case 3: return null;
      case 4: return String.fromCodePoint(x.__char(v));
      case 5: return text(v);
      case 9: {
        // A natural of 2⁶³ or more: its limbs, and its digits where the
        // module has strings.
        let n = 0n;
        for (let i = x.__nat_limbs(v) - 1; i >= 0; i--) n = (n << 32n) | BigInt(x.__nat_limb(v, i) >>> 0);
        if (x.__nat_digits && text(x.__nat_digits(v)) !== String(n)) throw new Error("digits disagree with limbs");
        if (n < 1n << 63n) throw new Error("a natural below 2^63 in limbs");
        return n;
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
  for (const [name, source] of expected) {
    const wanted = (0, eval)("(" + source + ")");
    const actual = decode(x[name]());
    const show = (v) => JSON.stringify(v, (_, y) => typeof y === "bigint" ? y + "n" : y);
    console.log(`${name}\t${equal(actual, wanted) ? "ok" : "mismatch " + show(actual) + " vs " + show(wanted)}`);
  }
});
|}

let prepare ?foreign source =
  let checked =
    match Check.run ~path:"sample.agda" (Source.of_string source) with
    | Ok checked -> checked
    | Error (error : Check.diagnostic) -> fail error.message
  in
  let program =
    match Erase.lower ?foreign checked ~module_name:"sample" with
    | Ok program -> Erase.lift program
    | Error message -> fail message
  in
  (checked, program)

(* Lower, lift and emit a module, then run every closed value under Node. *)
let run ?strings source =
  let checked, program = prepare source in
  let names = JsEmit.export_names program in
  let constants =
    List.filter_map
      (fun (export : Erase.export) ->
        match export.ty with
        | Erase.Ty_function _ -> None
        | _ ->
            let name =
              fst (List.find (fun (_, agda) -> agda = export.name) names)
            in
            Some (name, export.target))
      (Erase.exports program)
  in
  let expected =
    List.map
      (fun (name, target) ->
        match
          Check.Hir.normal_form checked ~steps:5_000_000 (Term.Def target)
        with
        | None -> fail (name ^ ": the evaluator ran out of steps")
        | Some value -> (
            match value_term checked value with
            | None -> fail (name ^ ": not a first-order value")
            | Some term -> (
                match Erase.closed_value checked term with
                | Ok literal -> (name, JsEmit.expression literal)
                | Error message -> fail message)))
      constants
  in
  match WasmEmit.emit ?strings ~exports:constants program with
  | Error message -> Error message
  | Ok output ->
      Ok
        (Exec.with_directory (fun directory ->
             let file name = Filename.concat directory name in
             Exec.write_file (file "m.wasm") output.bytes;
             Exec.write_file (file "driver.js") driver;
             let json_string s =
               let b = Buffer.create (String.length s + 2) in
               Buffer.add_char b '"';
               String.iter
                 (function
                   | ('"' | '\\') as c ->
                       Buffer.add_char b '\\';
                       Buffer.add_char b c
                   | c -> Buffer.add_char b c)
                 s;
               Buffer.add_char b '"';
               Buffer.contents b
             in
             Exec.write_file (file "expected.json")
               ("["
               ^ String.concat ","
                   (List.map
                      (fun (name, source) ->
                        "[" ^ json_string name ^ "," ^ json_string source ^ "]")
                      expected)
               ^ "]");
             Exec.write_file (file "records.json")
               ("{"
               ^ String.concat ","
                   (List.map
                      (fun (id, fields) ->
                        "\"" ^ string_of_int id ^ "\":["
                        ^ String.concat ","
                            (Array.to_list (Array.map json_string fields))
                        ^ "]")
                      output.records)
               ^ "}");
             let result =
               Exec.run ~timeout:60.
                 [
                   "node";
                   file "driver.js";
                   file "m.wasm";
                   file "expected.json";
                   file "records.json";
                 ]
             in
             (match result.status with
             | Exec.Exited 0 -> ()
             | _ -> fail ("node failed: " ^ result.stderr));
             String.split_on_char '\n' result.stdout |> List.filter (( <> ) "")))

let header =
  "module sample where\n\
   open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _-_; _<_; \
   _==_; div-helper; mod-helper)\n\
   open import Agda.Builtin.Bool using (Bool; true; false)\n\
   open import Agda.Builtin.List using (List; []; _∷_)\n\
   open import Agda.Builtin.Sigma using (Σ; _,_)\n\
   open import Agda.Builtin.Equality using (_≡_; refl)\n"

let () =
  let emit ~names ~mark_cli_artifact body =
    let source = header ^ body in
    let foreign =
      match
        Erase.foreign_pragmas ~backend:"WASM" ~module_name:"sample"
          ~path:"sample.agda" (Source.of_string source)
      with
      | Ok foreign -> foreign
      | Error message -> fail message
    in
    let _, program = prepare ~foreign source in
    WasmEmit.emit ~names ~mark_cli_artifact ~exports:[] program
  in
  Encoding_test.check ();
  Builder_test.check emit;
  Assembly_test.check emit;
  Usage_test.check emit;
  Foreign_test.check emit;
  Host_glue_test.check emit;
  let compare ~expected body =
    if not (Lazy.force node_available) then
      print_endline "node is not available; skipping the run"
    else
      List.iter
        (fun strings ->
          match run ~strings (header ^ body) with
          | Error message -> fail message
          | Ok lines ->
              assert_eq
                ~expected:(List.map (fun name -> name ^ "\tok") expected)
                lines)
        [ WasmEmit.Js_strings; WasmEmit.Owned_strings ]
  in
  Types_test.check compare;
  Instructions_test.check compare;
  Surrogates_test.check compare;
  Strings_test.check compare;
  Unit_buffer_test.check compare;
  Limbs_test.check compare;
  Limb_arithmetic_test.check compare;
  Control_test.check compare;
  Conversion_test.check compare;
  Naturals_test.check compare;
  Characters_test.check compare;
  Formatting_test.check compare;
  String_lists_test.check compare;
  Operands_test.check compare;
  Primitives_test.check compare;
  Lower_test.check compare;
  Readers_test.check compare;
  describe "Wasm emitter" @@ fun it ->
  it
    "should compute the evaluator's values for naturals, data, records, \
     closures, erased splits and applied proofs" (fun () ->
      if not (Lazy.force node_available) then
        print_endline "node is not available; skipping the run"
      else
        let source =
          header
          ^ "data Tree : Set where\n\
            \  leaf : Tree\n\
            \  node : Tree → Nat → Tree → Tree\n\
             insert : Nat → Tree → Tree\n\
             insert x leaf = node leaf x leaf\n\
             insert x (node l y r) with x < y\n\
             ... | true = node (insert x l) y r\n\
             ... | false = node l y (insert x r)\n\
             toList : Tree → List Nat → List Nat\n\
             toList leaf acc = acc\n\
             toList (node l x r) acc = toList l (x ∷ toList r acc)\n\
             build : List Nat → Tree\n\
             build [] = leaf\n\
             build (x ∷ xs) = insert x (build xs)\n\
             triangle : Nat → Nat → Nat\n\
             triangle zero acc = acc\n\
             triangle (suc n) acc = triangle n (acc + suc n)\n\
             sorted : List Nat\n\
             sorted = toList (build (5 ∷ 3 ∷ 8 ∷ 1 ∷ 4 ∷ [])) []\n\
             big : Nat\n\
             big = triangle 1000 0 * 1000\n\
             arithmetic : List Nat\n\
             arithmetic = (3 - 5) ∷ (10 - 4) ∷ div-helper 0 2 17 2 ∷ \
             mod-helper 0 2 17 2 ∷ []\n\
             tests : List Bool\n\
             tests = (3 < 4) ∷ (4 == 5) ∷ []\n\
             pair : Σ Nat (λ _ → Bool)\n\
             pair = 7 , true\n\
             foldr : {A B : Set} → (A → B → B) → B → List A → B\n\
             foldr f z [] = z\n\
             foldr f z (x ∷ xs) = f x (foldr f z xs)\n\
             map : {A B : Set} → (A → B) → List A → List B\n\
             map f [] = []\n\
             map f (x ∷ xs) = f x ∷ map f xs\n\
             total : Nat\n\
             total = foldr (λ x acc → x + acc) 0 sorted\n\
             shifted : List Nat\n\
             shifted = map (_+_ total) (map (λ n → n * n) sorted)\n\
             data Dec (A : Set) : Set where\n\
            \  yes : A → Dec A\n\
            \  no : Dec A\n\
             eqNat : (m n : Nat) → Dec (m ≡ n)\n\
             eqNat zero zero = yes refl\n\
             eqNat zero (suc n) = no\n\
             eqNat (suc m) zero = no\n\
             eqNat (suc m) (suc n) with eqNat m n\n\
             ... | yes refl = yes refl\n\
             ... | no = no\n\
             cong-suc : {m n : Nat} → m ≡ n → suc m ≡ suc n\n\
             cong-suc refl = refl\n\
             mapDec : {A B : Set} → (A → B) → Dec A → Dec B\n\
             mapDec f (yes x) = yes (f x)\n\
             mapDec f no = no\n\
             isYes : {A : Set} → Dec A → Bool\n\
             isYes (yes _) = true\n\
             isYes no = false\n\
             decided : List Bool\n\
             decided = isYes (mapDec cong-suc (eqNat 3 3)) ∷ isYes (eqNat 2 5) \
             ∷ []\n"
        in
        match run source with
        | Error message -> fail message
        | Ok lines ->
            assert_eq
              ~expected:
                [
                  "sorted\tok";
                  "big\tok";
                  "arithmetic\tok";
                  "tests\tok";
                  "pair\tok";
                  "total\tok";
                  "shifted\tok";
                  "decided\tok";
                ]
              lines);
  let text_cases =
    [
      "greeting";
      "joined";
      "same";
      "different";
      "chars";
      "rebuilt";
      "astral";
      "first";
      "empty";
      "shown";
      "quoted";
      "escaped";
      "classes";
      "cases";
      "codes";
      "wrapped";
      "matched";
      "floats";
      "tests";
      "word";
      "measured";
      "unmeasured";
    ]
  in
  let text_source =
    header
    ^ "open import Agda.Builtin.String using (String; primStringAppend; \
       primStringEquality; primStringToList; primStringFromList; \
       primStringUncons; primShowNat; primShowChar; primShowString)\n\
       open import Agda.Builtin.Char using (Char; primIsDigit; primIsAlpha; \
       primIsSpace; primIsLower; primToUpper; primToLower; primCharToNat; \
       primNatToChar)\n\
       open import Agda.Builtin.Maybe using (Maybe)\n\
       open import Agda.Builtin.Float using (Float; primFloatPlus; \
       primFloatTimes; primNatToFloat; primFloatLess; primFloatSqrt)\n\
       open import Agda.Builtin.Word using (Word64; primWord64FromNat; \
       primWord64ToNat)\n\
       greeting : String\n\
       greeting = \"héllo, wörld\"\n\
       joined : String\n\
       joined = primStringAppend greeting \" and 𝔸gda\"\n\
       same : Bool\n\
       same = primStringEquality joined (primStringAppend \"héllo, wörld\" \" \
       and 𝔸gda\")\n\
       different : Bool\n\
       different = primStringEquality greeting joined\n\
       chars : List Char\n\
       chars = primStringToList \"a𝔸b\"\n\
       rebuilt : String\n\
       rebuilt = primStringFromList ('x' ∷ '𝔹' ∷ 'y' ∷ [])\n\
       astral : Nat\n\
       astral = primCharToNat '𝔸'\n\
       first : Maybe (Σ Char (λ _ → String))\n\
       first = primStringUncons \"𝔸bc\"\n\
       empty : Maybe (Σ Char (λ _ → String))\n\
       empty = primStringUncons \"\"\n\
       shown : String\n\
       shown = primStringAppend (primShowNat 1234567890) (primShowNat 0)\n\
       quoted : List String\n\
       quoted = primShowChar 'a' ∷ primShowChar '\\n' ∷ primShowChar '\\'' ∷ []\n\
       escaped : String\n\
       escaped = primShowString \"tab\\there \\\"q\\\" \\SO\\&H \\1234\\&5 ok\"\n\
       classes : List Bool\n\
       classes = primIsDigit '7' ∷ primIsAlpha 'é' ∷ primIsSpace ' ' ∷ \
       primIsLower 'A' ∷ primIsAlpha '1' ∷ []\n\
       cases : List Char\n\
       cases = primToUpper 'é' ∷ primToLower 'Ω' ∷ primToUpper '1' ∷ []\n\
       codes : List Char\n\
       codes = primNatToChar 65 ∷ primNatToChar 55296 ∷ primNatToChar 1114177 \
       ∷ []\n\
       wrapped : Nat\n\
       wrapped = primCharToNat (primNatToChar 1114177)\n\
       kind : String → Nat\n\
       kind \"one\" = 1\n\
       kind \"two\" = 2\n\
       kind _ = 0\n\
       letter : Char → Nat\n\
       letter 'a' = 1\n\
       letter _ = 0\n\
       matched : List Nat\n\
       matched = kind \"two\" ∷ kind \"three\" ∷ letter 'a' ∷ letter 'b' ∷ []\n\
       floats : List Float\n\
       floats = primFloatPlus 0.5 1.25 ∷ primFloatTimes 3.0 (primNatToFloat 7) \
       ∷ primFloatSqrt 2.0 ∷ []\n\
       tests : List Bool\n\
       tests = primFloatLess 1.0 2.0 ∷ primFloatLess 2.0 1.0 ∷ []\n\
       word : Nat\n\
       word = primWord64ToNat (primWord64FromNat 12345678901234)\n\
       advance : Nat → Nat → Nat\n\
       advance n i with n < 65536\n\
       ... | true = suc i\n\
       ... | false = suc (suc i)\n\
       size-of : List Char → Nat → Nat\n\
       size-of [] i = i\n\
       size-of (c ∷ cs) i = size-of cs (advance (primCharToNat c) i)\n\
       measured : Nat\n\
       measured = size-of (primStringToList \"h\\233llo \\120120gda\") 0\n\
       unmeasured : Nat\n\
       unmeasured = size-of (primStringToList \"\") 5\n"
  in
  it
    "should compute strings, characters, floats and words with JavaScript \
     strings" (fun () ->
      if not (Lazy.force node_available) then
        print_endline "node is not available; skipping the run"
      else
        match run text_source with
        | Error message -> fail message
        | Ok lines ->
            assert_eq
              ~expected:(List.map (fun name -> name ^ "\tok") text_cases)
              lines);
  it "should compute the same values with owned strings" (fun () ->
      if not (Lazy.force node_available) then
        print_endline "node is not available; skipping the run"
      else
        match run ~strings:WasmEmit.Owned_strings text_source with
        | Error message -> fail message
        | Ok lines ->
            assert_eq
              ~expected:(List.map (fun name -> name ^ "\tok") text_cases)
              lines);
  let natural_cases =
    [
      "two30";
      "two63";
      "two64";
      "smalls";
      "limits";
      "words";
      "bigs";
      "products";
      "differences";
      "quotients";
      "remainders";
      "comparisons";
      "predecessors";
      "patterns";
      "shown";
      "integers";
      "floats";
      "codes";
    ]
  in
  (* Each representation boundary: 2³⁰ − 2 leaves [i31ref], 2⁶³ leaves
     [i64], and 2⁶⁴ needs a third limb. *)
  let natural_source =
    header
    ^ "open import Agda.Builtin.String using (String; primShowNat)\n\
       open import Agda.Builtin.Int using (Int; pos; negsuc; primShowInteger)\n\
       open import Agda.Builtin.Char using (Char; primNatToChar)\n\
       open import Agda.Builtin.Float using (Float; primNatToFloat)\n\
       open import Agda.Builtin.Word using (Word64; primWord64FromNat; \
       primWord64ToNat)\n\
       pred : Nat → Nat\n\
       pred zero = zero\n\
       pred (suc n) = n\n\
       _/_ : Nat → Nat → Nat\n\
       n / m = div-helper 0 (m - 1) n (m - 1)\n\
       _%_ : Nat → Nat → Nat\n\
       n % m = mod-helper 0 (m - 1) n (m - 1)\n\
       two30 two63 two64 : Nat\n\
       two30 = 1073741824\n\
       two63 = 9223372036854775808\n\
       two64 = 18446744073709551616\n\
       smalls : List Nat\n\
       smalls = 1073741821 ∷ suc 1073741821 ∷ 1073741821 + 1 ∷ (two30 - 2) ∷ \
       pred (two30 - 2) ∷ (two30 - 3) * 1 ∷ 32768 * 32768 ∷ []\n\
       limits : List Nat\n\
       limits = 9223372036854775807 ∷ suc 9223372036854775807 ∷ \
       9223372036854775807 + 9223372036854775807 ∷ two63 - 1 ∷ two64 - 1 ∷ suc \
       (two64 - 1) ∷ []\n\
       words : List Nat\n\
       words = primWord64ToNat (primWord64FromNat (two64 - 1)) ∷ \
       primWord64ToNat (primWord64FromNat (two64 + 5)) ∷ primWord64ToNat \
       (primWord64FromNat two63) ∷ []\n\
       bigs : List Nat\n\
       bigs = two64 ∷ two64 + 1 ∷ two64 + two64 ∷ \
       340282366920938463463374607431768211457 ∷ []\n\
       products : List Nat\n\
       products = two30 * two30 ∷ two30 * two30 * 8 ∷ 4294967296 * 4294967296 \
       ∷ two64 * two64 ∷ two64 * 0 ∷ 0 * two64 ∷ []\n\
       differences : List Nat\n\
       differences = two64 - 1 ∷ two64 - two63 ∷ (two64 * two64) - two64 ∷ \
       two63 - two64 ∷ (two64 + 7) - two64 ∷ two64 - two64 ∷ []\n\
       quotients : List Nat\n\
       quotients = (two64 * two64 + 12345) / two64 ∷ two64 / 3 ∷ (two64 * 10) \
       / 10 ∷ 100 / two64 ∷ two63 / 7 ∷ div-helper two64 5 3 7 ∷ []\n\
       remainders : List Nat\n\
       remainders = (two64 * two64 + 12345) % two64 ∷ two64 % 3 ∷ 100 % two64 \
       ∷ (two64 * 3 + 2) % (two64 + 1) ∷ mod-helper two64 5 3 7 ∷ []\n\
       comparisons : List Bool\n\
       comparisons = (two64 < two64 + 1) ∷ (two64 + 1 < two64) ∷ (two63 < \
       two64) ∷ (5 < two64) ∷ (two64 < 5) ∷ (two64 == two64) ∷ (two64 == \
       two63) ∷ (two63 == suc 9223372036854775807) ∷ ((two30 - 2) == \
       1073741822) ∷ []\n\
       predecessors : List Nat\n\
       predecessors = pred two64 ∷ pred two63 ∷ pred (two64 * two64) ∷ []\n\
       big? : Nat → Bool\n\
       big? 3 = true\n\
       big? _ = false\n\
       patterns : List Bool\n\
       patterns = big? two64 ∷ big? (two30 - 2) ∷ big? (two64 - two64 + 3) ∷ \
       big? 7 ∷ []\n\
       shown : List String\n\
       shown = primShowNat two64 ∷ primShowNat (two64 * two64 * two64) ∷ \
       primShowNat 1000000000000000000000000000 ∷ primShowNat two63 ∷ []\n\
       integers : List String\n\
       integers = primShowInteger (negsuc (two64 - 1)) ∷ primShowInteger \
       (negsuc 9223372036854775807) ∷ primShowInteger (pos two64) ∷ []\n\
       floats : List Float\n\
       floats = primNatToFloat two64 ∷ primNatToFloat (two64 * 16 + 1) ∷ \
       primNatToFloat (two64 * 2048 + 1024) ∷ primNatToFloat (two64 * 2048 + \
       1025) ∷ primNatToFloat (two64 * two64 * two64 + 1) ∷ []\n\
       codes : List Char\n\
       codes = primNatToChar (two64 + 65) ∷ primNatToChar (two63 + 66) ∷ []\n"
  in
  it "should compute naturals across each representation boundary" (fun () ->
      if not (Lazy.force node_available) then
        print_endline "node is not available; skipping the run"
      else
        List.iter
          (fun strings ->
            match run ~strings natural_source with
            | Error message -> fail message
            | Ok lines ->
                assert_eq
                  ~expected:(List.map (fun name -> name ^ "\tok") natural_cases)
                  lines)
          [ WasmEmit.Js_strings; WasmEmit.Owned_strings ])
