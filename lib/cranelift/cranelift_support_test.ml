let run_object program ~entry =
  Object_runner_test.run (Cranelift.object_code program ~entry)

let equal_word ~expected actual =
  Test.assert_eq ~show:Int64.to_string ~expected:(Int64.of_int expected) actual

let check_linked_words ~difference cases evaluate =
  let module_ = Cranelift.create () in
  let entry = Cranelift.declare module_ ~parameters:0 in
  let first, _ = Cranelift.block entry ~parameters:0 in
  let rec check block index = function
    | [] -> Cranelift.return block (Cranelift.iconst block 0)
    | (input, expected) :: rest ->
        let actual = evaluate block input in
        let expected = Cranelift.iconst block expected in
        let differs = difference block actual expected in
        let failure, _ = Cranelift.block entry ~parameters:0 in
        let next, _ = Cranelift.block entry ~parameters:0 in
        Cranelift.branch block differs ~yes:failure ~no:next;
        Cranelift.return failure (Cranelift.iconst failure index);
        check next (index + 1) rest
  in
  check first 1 cases;
  let mismatch = run_object module_ ~entry in
  if mismatch <> 0L then
    Test.failf "linked object returned a different result for input %Ld"
      mismatch

let not_equal block actual expected =
  Cranelift.compare block Cranelift.Not_equal actual expected
