let assert_eq = Test.assert_eq

module Lower = Scalar.Make (struct
  type t = int list list ref
  type value = int

  let literal _ n = n
  let binary _ _ ~magnitude _ _ = magnitude

  let branch _ condition ~yes ~no =
    let left = yes () in
    let right = no () in
    if condition = 0 then right else left
end)

let register ~check ~entry ~refuses it =
  it "should bind predecessors before later natural arguments" (fun () ->
      let checked =
        check
          {|
open import Agda.Builtin.Nat
add : Nat → Nat → Nat
add zero m = m
add (suc n) m = add n (suc m)
answer : Nat
answer = add 2 5
|}
      in
      let calls = ref [] in
      let call log args emit =
        log := Array.to_list args :: !log;
        emit log args
      in
      let run name =
        Lower.natural_with_calls ~call calls checked ~entry:(entry checked name)
      in
      assert_eq ~expected:7 (run "demo.answer");
      assert_eq ~expected:[ [ 2; 5 ]; [ 1; 6 ]; [ 0; 7 ] ] (List.rev !calls);
      refuses "expected a closed natural definition" (fun () ->
          ignore (run "demo.add")))
