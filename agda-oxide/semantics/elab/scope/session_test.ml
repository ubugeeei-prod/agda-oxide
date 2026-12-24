let describe, equal_int = Test.(describe, equal_int)
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "session" @@ fun it ->
  Session_state_test.register it;
  Session_scope_test.register it;
  Session_seals_test.register it;
  Session_stored_types_test.register it;
  Session_delayed_fields_test.register it;
  Session_context_test.register it;
  Session_types_test.register it;
  it "should ensure that builtins are bound by the modules that declare them"
    (fun () ->
      (* Literals need NATURAL, which the prelude's import binds. *)
      accepts "x : ℕ\nx = 42\n";
      rejects ~bare:true "data N : Set where\n  z : N\nx : N\nx = 0\n" "NATURAL");
  it "should record the definitions that applying a module copies" (fun () ->
      let session = Elab.session () in
      let copied_from = Session.copied_from session in
      equal_int ~expected:(-1) (copied_from 0);
      (* The table starts empty and grows to the first copy, *)
      Session.record_copy session 5 2;
      (* takes an id within its length in place, *)
      Session.record_copy session 1 0;
      (* doubles for a copy just past its end, *)
      Session.record_copy session 7 5;
      (* and grows to a copy beyond twice its length. *)
      Session.record_copy session 40 7;
      equal_int ~expected:2 (copied_from 5);
      equal_int ~expected:0 (copied_from 1);
      equal_int ~expected:5 (copied_from 7);
      equal_int ~expected:7 (copied_from 40);
      equal_int ~expected:(-1) (copied_from 3);
      equal_int ~expected:(-1) (copied_from 41);
      equal_int ~expected:(-1) (copied_from 1_000));
  Session_entities_test.register it
