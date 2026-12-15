let describe, equal_int = Test.(describe, equal_int)
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "session" @@ fun it ->
  Session_state_test.register it;
  Session_scope_test.register it;
  Session_context_test.register it;
  it "should infer the universe of a local carrier before comparing a join"
    (fun () ->
      let source left right result =
        Printf.sprintf
          {|
open import Agda.Primitive using (Level; _⊔_)
open import Agda.Builtin.Equality using (_≡_; refl)

data Tag (a b : Level) (T : Set a) (x : T) : Set where
  tag : Tag a b T x

give : ∀ {k} {T : Set k} (x : T) → Tag k k T x
give _ = tag

use : ∀ (i j : Level) {m} {T : Set ((i ⊔ j) ⊔ m)} {x : T} →
      Tag ((i ⊔ j) ⊔ m) m T x → Level
use i j {m} _ = m

module _ {i j : Level} {X : Set (%s ⊔ %s)} (x : X) where
  value : Level
  value = use i j (give x)

  law : value ≡ %s
  law = refl
|}
          left right result
      in
      accepts ~bare:true (source "i" "j" "(i ⊔ j)");
      accepts ~bare:true (source "j" "i" "(i ⊔ j)");
      rejects ~bare:true (source "i" "j" "i") "!=<");
  it "should require the builtin type of a text literal" (fun () ->
      rejects "x : ℕ\nx = \"text\"\n" "needs the STRING builtin");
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
