let register it =
  it "should reject a transitive self-import before requesting the root again"
    (fun () ->
      let requested = ref [] in
      let load name =
        requested := name :: !requested;
        Elab.Loaded
          ( "Child.agda",
            Source.of_string "module Child where\nimport Root\n",
            Elab.No_library )
      in
      let source = Source.of_string "module Root where\nimport Child\n" in
      let file = Parse.parse (Lex.scan source) in
      (match Elab.check (Elab.session ()) ~load ~path:"Root.agda" file with
      | _ -> Test.fail "accepted a cyclic import"
      | exception Elab.Error diagnostic ->
          Test.assert_eq ~expected:"Child.agda" diagnostic.path;
          Test.assert_eq ~expected:"cyclic module dependency through Root"
            diagnostic.message);
      Test.assert_eq ~expected:[ "Child" ] !requested);
  it "should complete the copies of a module before the next declaration"
    (fun () ->
      let session = Elab.session () in
      let observed = ref [] in
      let load name =
        let core = Elab.core session in
        observed :=
          (name, core.Term.global_count - core.scope.completed_globals)
          :: !observed;
        let body =
          if String.equal name "Shapes" then
            " (A : Set) where\nid : A → A\nid x = x\n"
          else " where\n"
        in
        Elab.Loaded
          ( name ^ ".agda",
            Source.of_string ("module " ^ name ^ body),
            Elab.No_library )
      in
      let source =
        Source.of_string
          {|module Root where
import Shapes
postulate B : Set
open Shapes B
import Opened
module Named = Shapes B
import Applied
open import Shapes B using () renaming (id to same)
import Imported
|}
      in
      let file = Parse.parse (Lex.scan source) in
      ignore (Elab.check session ~load ~path:"Root.agda" file);
      Test.assert_eq
        ~expected:[ ("Imported", 0); ("Applied", 0); ("Opened", 0) ]
        (List.filter (fun (name, _) -> name <> "Shapes") !observed))
