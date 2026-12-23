module Support = Erase_support_test

let describe = Test.describe
let assert_eq = Test.assert_eq

let run () =
  describe "definitions to lower" @@ fun it ->
  let lower, header = Support.(lower, header) in
  it "should lower what the roots reach once, in the order of the source"
    (fun () ->
      let program =
        lower ~roots:[ "last" ]
          (header
         ^ "shared unused left right last : Nat → Nat\n\
            shared n = n + 1\n\
            unused n = n\n\
            left n = shared (shared n)\n\
            right n = shared n\n\
            last n = right n + left n\n")
      in
      assert_eq
        ~expected:
          [ "sample.shared"; "sample.left"; "sample.right"; "sample.last" ]
        (List.map
           (fun (d : Erase.definition) -> d.agda_name)
           (Erase.definitions program)))
