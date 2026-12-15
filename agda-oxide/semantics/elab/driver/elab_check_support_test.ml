let require, failf = Test.(require, failf)

let prelude =
  "open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)\n\
   open import Agda.Builtin.Bool using (Bool; true; false)\n\
   open import Agda.Builtin.Equality using (_≡_; refl)\n\
   open import Agda.Builtin.List using (List; []; _∷_)\n\
   data ⊥ : Set where\n"

let check ?(options = "") ?(modules = []) body =
  let load name =
    match Library.find name with
    | Some text ->
        Elab.Loaded ("<builtin>/" ^ name, Source.of_string text, Elab.No_library)
    | None -> (
        match List.assoc_opt name modules with
        | Some text ->
            Elab.Loaded (name ^ ".agda", Source.of_string text, Elab.No_library)
        | None -> Elab.Missing)
  in
  let session = Elab.session () in
  let text = options ^ "module test where\n" ^ prelude ^ body in
  let tokens = Lex.scan (Source.of_string text) in
  match Elab.check session ~load ~path:"test.agda" (Parse.parse tokens) with
  | (_ : Warnings.report list) -> Ok (Elab.definitions session)
  | exception Elab.Error diagnostic -> Error diagnostic.message
  | exception Parse.Error { message; _ } -> Error ("syntax: " ^ message)

let accepts ?options ?modules body =
  match check ?options ?modules body with
  | Ok _ -> ()
  | Error message -> failf "rejected: %s\n%s" message body

let contains text fragment =
  let size = String.length fragment in
  let rec search position =
    position + size <= String.length text
    && (String.sub text position size = fragment || search (position + 1))
  in
  search 0

let rejects ?options ?modules body fragment =
  match check ?options ?modules body with
  | Ok _ -> failf "accepted:\n%s" body
  | Error message ->
      require
        (contains message fragment)
        (Printf.sprintf "expected %S in the message %S" fragment message)

let cubical = "{-# OPTIONS --cubical #-}\n"

let interval =
  "open import Agda.Primitive.Cubical\n\
  \  renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_;\n\
  \            itIsOne to 1=1)\n"

(* A module that stands in for a cubical builtin module binds its
   builtins only with upstream's types and in upstream's order. *)
let standing_in ~name body fragment =
  let load name =
    match Library.find name with
    | Some text ->
        Elab.Loaded ("<builtin>/" ^ name, Source.of_string text, Elab.No_library)
    | None -> Elab.Missing
  in
  let text = "{-# OPTIONS --cubical #-}\nmodule " ^ name ^ " where\n" ^ body in
  match
    Elab.check (Elab.session ()) ~load
      ~path:(String.map (function '.' -> '/' | c -> c) name ^ ".agda")
      (Parse.parse (Lex.scan (Source.of_string text)))
  with
  | (_ : Warnings.report list) -> failf "accepted:\n%s" text
  | exception Elab.Error diagnostic ->
      require
        (contains diagnostic.message fragment)
        (Printf.sprintf "expected %S in the message %S" fragment
           diagnostic.message)

let primitive_module body =
  standing_in ~name:"Agda.Primitive.Cubical"
    ("{-# BUILTIN INTERVAL I #-}\n" ^ body)

let universe =
  {|module Universe where
open import Agda.Builtin.Cubical.HCompU
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Sub
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
|}
