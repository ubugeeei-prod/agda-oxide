module Programs = Unary_programs_test
module Lower = Lower_unary
module Erased = Nat_erased

let describe, assert_eq, require = Test.(describe, assert_eq, require)
let check, main = Programs.(check, main)
let front_end = Erased.front_end

let () =
  describe "lower_unary" @@ fun it ->
  it "should enforce the exact unary object budget" (fun () ->
      let checked = check (main "x") in
      let entry = Check.Hir.global_count checked - 1 in
      let emit max_bytes =
        Lower.object_code ~front_end ~max_bytes checked ~entry
      in
      let length = String.length (Result.get_ok (emit max_int)) in
      require (length > 0 && Result.is_ok (emit length)) "object at limit";
      assert_eq
        ~expected:(Error (Scalar.Limit "native object byte budget exhausted"))
        (emit (length - 1)));
  it "should report the object ABI from one lowering" (fun () ->
      let arena = 128 in
      let verify body expected_arena =
        let checked = check body in
        let entry = Check.Hir.global_count checked - 1 in
        let calls = ref 0 in
        let front_end checked ~entry =
          incr calls;
          Erased.front_end checked ~entry
        in
        let object_ =
          Result.get_ok
            (Lower.object_file ~front_end ~arena ~max_bytes:max_int checked
               ~entry)
        in
        assert_eq ~expected:1 !calls;
        assert_eq ~expected:expected_arena object_.arena;
        assert_eq ~expected:(Ok object_.bytes)
          (Lower.object_code ~front_end:Erased.front_end ~arena
             ~max_bytes:max_int checked ~entry)
      in
      verify (main "x") 0;
      verify
        ({|data Box : Set where
  box : N.Nat → Box

unbox : Box → N.Nat
unbox (box n) = n
|}
       ^ main "unbox (box x)")
        arena);
  it "should emit wide loop and branch schedules with the input guard"
    (fun () ->
      List.iter
        (fun source ->
          let checked = source () in
          let entry = Check.Hir.global_count checked - 1 in
          require
            (Result.is_ok
               (Lower.object_code ~front_end ~max_bytes:max_int checked ~entry))
            "wide object")
        [
          Programs.arena_loop;
          Programs.wide_loops;
          Programs.wide_branch;
          Programs.full_state;
        ]);
  it "should accept aliases of the two unary signatures" (fun () ->
      Programs.iter_aliases ~natural:() ~boolean:() (fun body () _ ->
          let checked = check body in
          let entry = Check.Hir.global_count checked - 1 in
          require
            (Result.is_ok
               (Lower.object_code ~front_end ~max_bytes:max_int checked ~entry))
            "aliased object"));
  it "should enforce dump capacity and reject an invalid arena before lowering"
    (fun () ->
      let checked =
        check
          ("count : N.Nat → N.Nat → N.Nat\n\
            count acc N.zero = acc\n\
            count acc (N.suc n) = count (N.suc acc) n\n" ^ main "count 1 x")
      in
      let entry = Check.Hir.global_count checked - 1 in
      require
        (Result.is_ok
           (Lower.object_code ~front_end ~max_bytes:max_int checked ~entry))
        "object";
      let dump max_bytes = Lower.dump ~front_end ~max_bytes checked ~entry in
      let text = Result.get_ok (dump max_int) in
      let size = String.length text in
      assert_eq ~expected:(Ok text) (dump size);
      assert_eq
        ~expected:(Error (Scalar.Limit "CLIF dump byte budget exhausted"))
        (dump (size - 1));
      let front_end _ ~entry:_ = Test.fail "lowered with an invalid arena" in
      require
        (Result.is_error
           (Lower.dump ~front_end ~arena:1000 ~max_bytes:max_int checked ~entry))
        "invalid arena");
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
