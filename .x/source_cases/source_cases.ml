(* Agda sources as test cases: a source either checks or is rejected for a
   stated reason. Used by the processor's module tests. *)

let prelude =
  "open import Agda.Builtin.Nat using (zero; suc; _+_; _*_) renaming (Nat to ℕ)\n\
   open import Agda.Builtin.Bool using (Bool; true; false)\n\
   open import Agda.Builtin.Equality using (_≡_; refl)\n\
   open import Agda.Builtin.List using (List; []; _∷_)\n\
   data ⊥ : Set where\n"

(* [bare] checks the body alone; otherwise it follows a module header and the
   prelude. [modules] are importable by name. *)
let check ?(options = "") ?(modules = []) ?(bare = false) body =
  let load name =
    match List.assoc_opt name modules with
    | Some text ->
        Check.Loaded (name ^ ".agda", Source.of_string text, Check.No_library)
    | None -> Check.Missing
  in
  let text =
    if bare then options ^ body
    else options ^ "module test where\n" ^ prelude ^ body
  in
  match Check.run ~load (Source.of_string text) with
  | Ok checked -> Ok (Check.declarations checked)
  | Error diagnostic -> Error diagnostic

let accepts ?options ?modules ?bare body =
  match check ?options ?modules ?bare body with
  | Ok _ -> ()
  | Error (diagnostic : Check.diagnostic) ->
      Test.failf "rejected at %d:%d: %s\n%s" diagnostic.line diagnostic.column
        diagnostic.message body

let rejects ?options ?modules ?bare body fragment =
  match check ?options ?modules ?bare body with
  | Ok _ -> Test.failf "accepted:\n%s" body
  | Error (diagnostic : Check.diagnostic) ->
      Test.require
        (Test.contains diagnostic.message fragment)
        (Printf.sprintf "expected %S in the message %S" fragment
           diagnostic.message)

let definitions ?options ?modules ?bare body =
  match check ?options ?modules ?bare body with
  | Ok count -> count
  | Error (diagnostic : Check.diagnostic) ->
      Test.failf "rejected: %s\n%s" diagnostic.message body

(* Checking succeeds under every budget above the least one. *)
let least_steps ?(limit = 100_000_000) check =
  let rec search exhausted sufficient =
    if sufficient - exhausted <= 1 then sufficient
    else
      let steps = exhausted + ((sufficient - exhausted) / 2) in
      match check steps with
      | Error { Check.kind = Check.Resource; _ } -> search steps sufficient
      | Ok _ | Error _ -> search exhausted steps
  in
  search (-1) limit
