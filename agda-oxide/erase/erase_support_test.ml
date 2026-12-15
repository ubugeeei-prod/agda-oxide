let fail = Test.fail

let checked source =
  match Check.run ~path:"sample.agda" (Source.of_string source) with
  | Ok checked -> checked
  | Error (error : Check.diagnostic) -> fail error.message

let lower ?roots ?foreign source =
  match Erase.lower ?roots ?foreign (checked source) ~module_name:"sample" with
  | Ok program -> program
  | Error message -> fail message

let refused ?foreign source =
  match Erase.lower ?foreign (checked source) ~module_name:"sample" with
  | Ok _ -> fail "expected a refusal"
  | Error message -> message

let definition program name =
  match
    List.find_opt
      (fun (d : Erase.definition) ->
        String.equal d.agda_name ("sample." ^ name))
      (Erase.definitions program)
  with
  | Some d -> d
  | None -> fail ("no definition " ^ name)

let header =
  "module sample where\n\
   open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)\n"
