let describe, assert_eq, require, fail =
  Test.(describe, assert_eq, require, fail)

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

type compiled = {
  module_text : string;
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
      let emitted = Js_emit.emit ~module_name program in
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
      {
        module_text =
          emitted.javascript ^ "export const $$expected = [\n"
          ^ String.concat "" expected ^ "];\n";
        refused;
        compared = List.length expected;
      }

let driver =
  {|const equal = (a, b) => {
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
}
|}

let node_available =
  lazy
    (match Exec.run ~timeout:30. [ "node"; "--version" ] with
    | { status = Exec.Exited 0; _ } -> true
    | _ -> false
    | exception _ -> false)

(* Run each module and return the driver's lines by file. *)
let run_modules modules =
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
      let script = Filename.concat directory "driver.mjs" in
      Exec.write_file script driver;
      let result =
        Exec.run ~timeout:600.
          ~max_output:(64 * 1024 * 1024)
          ("node" :: "--stack-size=8000" :: script :: files)
      in
      (match result.status with
      | Exec.Exited 0 -> ()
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

let () =
  describe "JavaScript backend" @@ fun it ->
  let arguments = Array.to_list Sys.argv |> List.tl in
  let snapshot, corpus =
    match arguments with
    | snapshot :: corpus -> (snapshot, corpus)
    | [] -> fail "expected the snapshot and the corpus files"
  in
  it
    "should compute the evaluator's values for a program with data, records \
     and strings" (fun () ->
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
|}
        in
        let checked =
          match check "sample.agda" source with
          | Ok checked -> checked
          | Error message -> fail message
        in
        let compiled = compile checked ~module_name:"sample" in
        assert_eq ~expected:[] compiled.refused;
        assert_eq ~show:string_of_int ~expected:5 compiled.compared;
        match run_modules [ compiled.module_text ] with
        | [ lines ] ->
            assert_eq ~expected:5 (List.length lines);
            List.iter
              (fun line ->
                match line with
                | "ok" :: _ -> ()
                | _ -> fail (String.concat " " line))
              lines
        | _ -> fail "one module");
  it
    "should agree with the evaluator on the playground examples and owned \
     fixtures" (fun () ->
      if not (Lazy.force node_available) then
        print_endline "node is not available; skipping the run"
      else
        let entries =
          List.filter_map
            (fun path ->
              let source = Exec.read_file path in
              match check path source with
              | Error _ -> None
              | Ok checked ->
                  let module_name =
                    Check.module_name ~path (Check.syntax checked)
                  in
                  Some (path, compile checked ~module_name))
            corpus
        in
        let results =
          run_modules (List.map (fun (_, c) -> c.module_text) entries)
        in
        let report = Buffer.create 4096 in
        let failures = ref [] in
        let total_ok = ref 0 and total_refused = ref 0 in
        List.iter2
          (fun (path, compiled) lines ->
            let ok =
              List.length
                (List.filter (function "ok" :: _ -> true | _ -> false) lines)
            in
            total_ok := !total_ok + ok;
            total_refused := !total_refused + List.length compiled.refused;
            List.iter
              (function
                | "ok" :: _ -> ()
                | line ->
                    failures :=
                      (path ^ ": " ^ String.concat " " line) :: !failures)
              lines;
            if ok <> compiled.compared then
              failures := (path ^ ": not every expected value ran") :: !failures;
            Printf.bprintf report "%s: %d values agree, %d roots refused\n"
              (Filename.basename path) ok
              (List.length compiled.refused);
            List.iter
              (fun (root, reason) ->
                Printf.bprintf report "  refused %s: %s\n" root reason)
              compiled.refused)
          entries results;
        Printf.bprintf report "total: %d values agree, %d roots refused\n"
          !total_ok !total_refused;
        (match !failures with
        | [] -> ()
        | failures -> fail (String.concat "\n" (List.rev failures)));
        require (!total_ok > 0) "some values were compared";
        Snap.check ~file:snapshot ~path:"agda-oxide/js/.snap/js_backend.snap"
          (Buffer.contents report))
