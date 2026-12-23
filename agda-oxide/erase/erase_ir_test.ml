let describe, assert_eq = Test.(describe, assert_eq)

let run () =
  describe "erased representation" @@ fun it ->
  it "should merge foreign code in the order of its modules" (fun () ->
      let binding agda_name : Erase.binding = { agda_name; code = "x" } in
      let part name : Erase.foreign =
        { bindings = [ binding name ]; blocks = [ name ] }
      in
      let expected : Erase.foreign =
        { bindings = [ binding "a"; binding "b" ]; blocks = [ "a"; "b" ] }
      in
      assert_eq ~expected
        (Erase.merge_foreign [ part "a"; Erase.no_foreign; part "b" ]));
  it "should list the parts of code in evaluation order" (fun () ->
      let a, b, c = Erase.(Local 0, Local 1, Local 2) in
      let written : Erase.written =
        { condition = 2; if_true = 0; if_false = 1 }
      in
      assert_eq ~expected:[ a; b; c ] (Erase.operands (Apply (a, [ b; c ])));
      assert_eq ~expected:[ a; b; c ] (Erase.operands (If (a, b, c, written)));
      let split : Erase.stmt =
        Switch
          {
            scrutinee = 0;
            datatype = 0;
            kind = Boolean_switch;
            arms = [ { tag = 1; binds = []; body = Return b } ];
            default = Some (Return c);
          }
      in
      assert_eq ~expected:[ a ] (Erase.expressions (Let (3, a, split)));
      assert_eq ~expected:[ split ] (Erase.continuations (Let (3, a, split)));
      assert_eq
        ~expected:[ Erase.Return b; Return c ]
        (Erase.continuations split))
