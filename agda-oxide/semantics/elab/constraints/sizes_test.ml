let () =
  Test.describe "sizes" @@ fun it ->
  Sizes_constraints_test.register it;
  Sizes_clusters_test.register it;
  Sizes_comparison_test.register it;
  Sizes_polarities_test.register it;
  Sizes_views_test.register it

let () = Sizes_differential_test.run ()
