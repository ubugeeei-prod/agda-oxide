let () =
  Test.describe "elab" @@ fun it ->
  Elab_core_judgments_test.register it;
  Elab_path_and_partial_test.register it;
  Elab_composition_and_split_test.register it;
  Elab_indexed_transport_test.register it;
  Elab_glue_and_square_test.register it;
  Elab_constructor_and_face_test.register it;
  Elab_transport_families_test.register it;
  Elab_kan_primitives_test.register it;
  Elab_glue_fibres_test.register it;
  Elab_session_test.register it;
  Elab_modules_test.register it;
  File_headers_test.register it;
  Elab_checkpoints_test.register it;
  Elab_navigation_test.register it

let () = Elab_interval_differential_test.run ()
