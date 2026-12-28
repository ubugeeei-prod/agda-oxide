module Programs = Unary_programs_test
module Lower = Lower_unary

let describe, assert_eq = Test.(describe, assert_eq)
let front_end = Nat_erased.front_end
let check = Programs.check

let run () =
  describe "unary block emission" @@ fun it ->
  it "should retain the high half only for checked products" (fun () ->
      let body = Programs.bounded_distance () in
      let checked = check body in
      let entry = Check.Hir.global_count checked - 1 in
      let text =
        Result.get_ok (Lower.dump ~front_end ~max_bytes:max_int checked ~entry)
      in
      let count op =
        String.split_on_char ' ' text
        |> List.filter (String.starts_with ~prefix:op)
        |> List.length
      in
      (* One high half in setup and one in source arithmetic. *)
      assert_eq ~expected:2 (count "umulhi");
      assert_eq ~expected:3 (count "imul"))
