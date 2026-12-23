let describe = Test.describe

let () =
  describe "term" @@ fun it ->
  let set = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in

  let set_value = Term.VSort (Term.VUniverse Term.zero_level) in

  let axiom st name =
    Term.add_global st ~name ~type_:set ~type_value:set_value Term.Axiom
  in
  Term_values_test.register it;
  Term_state_test.register ~axiom it;
  Term_occurrences_test.register ~set ~set_value it;
  Term_demand_test.register it
