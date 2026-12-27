let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should check the entire argument before reusing observed blockers"
    (fun () ->
      let check mode =
        let core = Term.create ~eval_mode:mode () in
        core.retain_calls <- true;
        core.call_inference <- Term.Lossy;
        core.scope.completed_globals <- Term.global_count core;
        core.scope.completed_metas <- Term.meta_count core;
        let head = Term.fresh_meta core and earlier = Term.fresh_meta core in
        let seen = Term.fresh_meta core and late = Term.fresh_meta core in
        let flex i = Term.VFlex (i, []) in
        let rec shared = function
          | 0 -> flex seen
          | n ->
              let child = shared (n - 1) in
              Term.VRigid (0, Term.spine_of [ child; child ])
        in
        let repeated = shared 19 in
        let check last expected =
          let alias = Term.fresh_meta core in
          let image =
            Term.VRigid (0, Term.spine_of [ last; repeated; flex seen ])
          in
          Unify.set_solution core alias image;
          let side =
            Term.VFlex (head, Term.spine_of [ flex earlier; flex alias ])
          in
          core.postponed <- [];
          Unify.postpone core Unify.Solve 1 side (Term.VRigid (0, []));
          match Instances.equation_blockers ~waking:true core with
          | [ (_, ids) ] -> Test.assert_eq ~expected (List.sort Int.compare ids)
          | _ -> Test.fail "lost a postponed equation"
        in
        check (flex seen) [ head; earlier; seen ];
        check (flex late) [ head; earlier; seen; late ];
        Test.equal_int ~expected:0 (Term.depth core)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should stop reading once every reachable metavariable is known" (fun () ->
      let core = Term.create () in
      core.retain_calls <- true;
      core.call_inference <- Term.Unique;
      let add name definition =
        Term.add_global core ~name ~type_:(Term.Sort Term.Level_universe)
          ~type_value:Term.set_zero definition
      in
      let pair = add "pair" Term.Axiom in
      let left = add "left" Term.Axiom and right = add "right" Term.Axiom in
      let both x y = Term.App (Term.App (Term.Def pair, x), y) in
      (* [paths n x] lists the paths of a binary tree. The definitions are
         short, but no two of the 2^14 leaves are equal. *)
      let rec paths n =
        let body =
          if n = 0 then Term.Var 0
          else
            let rest = Term.Def (paths (n - 1)) in
            let turn way = Term.App (rest, both (Term.Var 0) (Term.Def way)) in
            both (turn left) (turn right)
        in
        add "paths"
          (Term.Function
             {
               tree = Some (Term.Bind (Term.Body body));
               constant = None;
               builtin = None;
             })
      in
      let paths = paths 14 in
      core.scope.completed_globals <- Term.global_count core;
      core.scope.completed_metas <- Term.meta_count core;
      let seen = Term.fresh_meta core and late = Term.fresh_meta core in
      let read argument =
        core.postponed <- [];
        let call = Term.App (Term.Def paths, Term.Meta argument) in
        let left = Term.VFlex (seen, []) in
        Unify.postpone core Unify.Solve 0 left (Eval.eval core [] call);
        let before = core.fuel in
        match Instances.equation_blockers ~waking:true core with
        | [ (_, ids) ] -> (List.sort Int.compare ids, before - core.fuel)
        | _ -> Test.fail "lost a postponed equation"
      in
      let ids, steps = read seen in
      Test.assert_eq ~expected:[ seen ] ids;
      Test.require (steps < 20_000) "read every copy of a known argument";
      Test.assert_eq ~expected:[ seen; late ] (fst (read late));
      Test.equal_int ~expected:0 (Term.depth core));
  it "should retain hidden dependencies of a neutral argument across retries"
    (fun () ->
      let core = Term.create () in
      core.retain_calls <- true;
      core.call_inference <- Term.Lossy;
      let global name tree =
        Term.add_global core ~name ~type_:(Term.Sort Term.Level_universe)
          ~type_value:Term.set_zero
          (Term.Function { tree = Some tree; constant = None; builtin = None })
      in
      let identity = global "id" (Term.Bind (Term.Body (Term.Var 0))) in
      let stuck =
        Term.add_global core ~name:"stuck"
          ~type_:(Term.Sort Term.Level_universe) ~type_value:Term.set_zero
          (Term.Function { tree = None; constant = None; builtin = None })
      in
      core.scope.completed_globals <- Term.global_count core;
      core.scope.completed_metas <- Term.meta_count core;
      let visible = Term.fresh_meta core in
      let hidden = Term.fresh_meta core in
      let flex id = Term.VFlex (id, []) in
      let helper = global "local" (Term.Body (Term.Meta hidden)) in
      let rec copies n =
        if n = 0 then flex visible
        else
          let child = copies (n - 1) in
          Term.VRigid (0, Term.spine_of [ child; child ])
      in
      let delayed = Term.VCall (helper, [], flex hidden) in
      let arg =
        Term.VBlocked
          (stuck, Term.spine_of [ delayed; copies 15 ], Term.undefined stuck)
      in
      let right = Term.VCall (identity, Term.spine_of [ arg ], arg) in
      Unify.postpone core Unify.Solve 1 (flex visible) right;
      let check expected =
        match Instances.equation_blockers ~waking:true core with
        | [ (_, ids) ] -> Test.assert_eq ~expected (List.sort Int.compare ids)
        | _ -> Test.fail "lost a delayed call"
      in
      check [ visible; hidden ];
      Unify.set_solution core hidden (flex visible);
      check [ visible ]);
  it "should wake only on live instance dependencies across retries" (fun () ->
      let core = Term.create () in
      core.retain_calls <- true;
      let variable = Term.VRigid (0, []) in
      let global name =
        Term.add_global core ~name
          ~type_:(Term.Sort (Term.Universe (Term.Def Term.level_zero)))
          ~type_value:Term.set_zero Term.Axiom
      in
      let old = Term.fresh_meta core and fixed = Term.fresh_meta core in
      Term.freeze_meta core fixed;
      let earlier = global "earlier" in
      core.scope.completed_globals <- Term.global_count core;
      core.scope.completed_metas <- Term.meta_count core;
      let later = global "later" in
      let open_arg = Term.fresh_meta core and hidden = Term.fresh_meta core in
      let flex id = Term.VFlex (id, []) in
      let call id arg value = Term.VCall (id, Term.spine_of [ arg ], value) in
      let check ?(waking = true) expected value =
        core.postponed <- [];
        Unify.postpone core Unify.Solve 1 value (flex hidden);
        match Instances.equation_blockers ~waking core with
        | [ (_, ids) ] ->
            Test.assert_eq ~expected:(expected @ [ hidden ])
              (List.sort Int.compare ids);
            Test.equal_int ~expected:0 (Term.depth core)
        | _ -> assert false
      in
      let older = call earlier variable (flex old) in
      check [ old ] older;
      let inspect () =
        ignore (Unify.install core old 0 (Term.Meta open_arg));
        check [ open_arg ] older;
        raise Term.Mismatch
      in
      Test.assert_eq ~expected:Unify.Different
        (Unify.trial ~commit:false core inspect);
      check [ old ] older;
      Test.require (not (Term.meta_solved core old)) "stale blocker solution";
      Term.freeze_meta core old;
      check [] older;
      check ~waking:false [ old ] older;
      core.call_inference <- Term.Lossy;
      check [] older;
      check [ open_arg ] (call earlier (flex open_arg) (flex open_arg));
      check [] (call earlier (flex open_arg) variable);
      check [ open_arg ] (call later variable (flex open_arg));
      core.call_inference <- Term.Marked Term.Inference_ids.empty;
      check [ old ] older;
      core.call_inference <- Term.Unique;
      check [ open_arg ] (call earlier (flex open_arg) (flex open_arg));
      check [] (call earlier (flex open_arg) variable);
      check [ open_arg ] (call later variable (flex open_arg));
      check [ open_arg ] (call earlier (Term.VDef (later, [])) (flex open_arg));
      let rec shared = function
        | 0 -> variable
        | n ->
            let v = shared (n - 1) in
            Term.VRigid (0, Term.spine_of [ v; v ])
      in
      check [ open_arg ]
        (Term.VRigid (0, Term.spine_of [ flex open_arg; shared 13 ]));
      core.call_inference <- Term.Lossy;
      check [] (call earlier (shared 13) (flex old));
      let delayed n =
        Term.VRigid (0, Term.spine_of [ flex open_arg; shared n ])
      in
      check [ open_arg ] (call earlier (delayed 13) (flex open_arg));
      check [ open_arg ] (call earlier (delayed 16) (flex open_arg));
      core.fuel <- 0;
      match Instances.equation_blockers ~waking:true core with
      | exception Term.Resource_exhausted Term.Steps -> ()
      | _ -> Test.fail "lost the blocker step limit");
  it "should avoid quoting an unopposed instance before committing it"
    (fun () ->
      let source options result =
        "{-# OPTIONS --safe" ^ options
        ^ {| #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
  later : (Nat → Tree) → Tree

grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc n) x = later (λ y → fork (grow n x) (grow n y))

record Table : Set where
  constructor table
  field tag : Nat
        entries : Tree

instance
  one : Table
  one = table 5 (grow 10 0)

use : ⦃ Table ⦄ → Nat
use ⦃ t ⦄ = Table.tag t
test : use ≡ |}
        ^ result ^ {|
test = refl
|}
      in
      let exercise options =
        List.iter
          (fun mode ->
            let check fuel result =
              Check.run ~eval_mode:mode ~max_steps:fuel ~path:"Demo.agda"
                (Source.of_string (source options result))
            in
            Test.require
              (Result.is_ok (check 1_000 "5"))
              "expanded the completed instance";
            Test.assert_eq ~expected:Check.Typing
              (Result.get_error (check 1_000 "6")).kind;
            Test.assert_eq ~expected:Check.Resource
              (Result.get_error (check 100 "5")).kind)
          [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]
      in
      exercise "";
      (* A non-projection candidate is still suspended at the goal. *)
      exercise " --no-projection-like");
  it "should retain a closed instance only for fresh pattern goals" (fun () ->
      let st = Term.create () in
      let global name =
        Term.add_global st ~name
          ~type_:(Term.Sort (Term.Universe (Term.Def Term.level_zero)))
          ~type_value:Term.set_zero Term.Axiom
      in
      let old = Term.fresh_meta st in
      let completed = global "earlier" in
      st.scope.completed_globals <- Term.global_count st;
      st.scope.completed_metas <- Term.meta_count st;
      let pending = global "pending" in
      let hole = Term.fresh_meta st and frozen = Term.fresh_meta st in
      Term.freeze_meta st frozen;
      let attempt expected id spine head =
        let target = Term.VFlex (id, Term.spine_of spine) in
        Test.assert_eq ~expected
          (Instances.Witness.install_closed st target (Term.Def head))
      in
      let x = Term.VRigid (0, []) in
      attempt false old [] completed;
      attempt false frozen [] completed;
      attempt false hole [] pending;
      attempt false hole [ x; x ] completed;
      st.solution_trail <- Some [];
      attempt true hole [ x ] completed;
      attempt false hole [ x ] completed;
      Term.retract st (Option.get st.solution_trail) ~count:(Term.meta_count st);
      Test.assert_eq ~expected:false (Term.meta_solved st hole));
  it "should rank path reversal while the argument action is still open"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source pragma target =
        {|open import Agda.Primitive.Cubical using (I; primINeg)
open import Agda.Builtin.Cubical.Path using (PathP; _≡_)
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
record Dual {A B : Set} (R : A → B → Set) (S : B → A → Set) : Set where
  no-eta-equality
  field rev : {x : A} {y : B} → R x y → S y x
open Dual ⦃ ... ⦄ using (rev)
sym : {A : Set} {R : A → A → Set} ⦃ d : Dual R R ⦄ {x y : A} → R x y → R y x
sym = rev
instance
  alt : {A : Set} → Dual {⊤} {⊤} (λ _ _ → A) (λ _ _ → A)
  alt .rev p = p
|}
        ^ pragma
        ^ {|  dual : {A : I → Set} → Dual (λ x y → PathP A x y) (λ x y → PathP (λ i → A (primINeg i)) x y)
  dual .rev p i = p (primINeg i)
record Action (D : Set) (B : Bool → D → Set) : Set where
  field run : (f : Bool) (x : D) → B f x
open Action ⦃ ... ⦄
instance
  onBool : Action Bool (λ _ _ → Bool)
  onBool .run _ x = x
  onUnit : Action ⊤ (λ _ _ → ⊤)
  onUnit .run _ x = x
act : {D : Set} {B : Bool → D → Set} ⦃ a : Action D B ⦄ {f g : Bool} (p : f ≡ g) (x : D)
    → PathP (λ i → B (p i) x) (run f x) (run g x)
act p x i = run (p i) x
test : {f g : Bool} → f ≡ g → |}
        ^ target ^ "\ntest p = sym (act p _)\n"
      in
      let incoherent = "  {-# INCOHERENT alt #-}\n" in
      accepts ~bare:true ~options (source incoherent "true ≡ true");
      accepts ~bare:true ~options (source incoherent "tt ≡ tt");
      rejects ~bare:true ~options
        (source "" "true ≡ true")
        "candidates alt, dual";
      rejects ~bare:true ~options (source incoherent "true ≡ false") "!=<");
  it "should collect both sides of a shared equation again after assignment"
    (fun () ->
      let core = Term.create () in
      let hole = Term.fresh_meta core and tail = Term.fresh_meta core in
      let rec shared = function
        | 0 -> Term.VFlex (hole, [])
        | n ->
            let arg = shared (n - 1) in
            Term.VRigid (0, Term.spine_of [ arg; arg ])
      in
      Unify.postpone core Unify.Solve 1 (shared 14) (Term.VFlex (tail, []));
      let check expected =
        match Instances.equation_blockers core with
        | [ (_, ids) ] -> Test.assert_eq ~expected (List.sort Int.compare ids)
        | _ -> assert false
      in
      check [ hole; tail ];
      core.metas.(hole).solution <- Some (Term.VRigid (0, []));
      check [ tail ];
      core.metas.(hole).solution <- None;
      check [ hole; tail ]);
  it "should resume search after the body fixes a generalized carrier"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source proof =
        {|
open import Agda.Primitive using (Level; _⊔_)
open import Agda.Builtin.Cubical.Path using (_≡_)
record Refl {a b} {A : Set a} (R : A → A → Set b) : Set (a ⊔ b) where
  field refl : {x : A} → R x x
open Refl ⦃ ... ⦄
instance
  paths : ∀ {a} {A : Set a} → Refl {A = A} _≡_
  paths .Refl.refl {x} i = x
record TestR {a b} {A : Set a} (R : A → A → Set b)
             (r : (x : A) → R x x) : Set a where
data Empty : Set where
NN : ∀ {a} → Set a → Set a
NN X = (X → Empty) → Empty
private variable
  A : Set
pack : {X : Set} → TestR (λ (x y : X) → NN (x ≡ y)) (λ _ k → k refl)
pack = record {}
proof : A → TestR (λ x y → NN (x ≡ y)) (λ _ k → k refl)
proof {A} v = |}
        ^ proof ^ "\n"
      in
      accepts ~bare:true ~options (source "pack {A}");
      rejects ~bare:true ~options (source "v") "A !=< TestR");
  it "should keep a private instance available to later siblings only"
    (fun () ->
      let source =
        {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
read : ⦃ Nat ⦄ → Nat
read ⦃ x ⦄ = x
module Parent where
  instance
    private
      n : Nat
      n = zero
    proof : read ≡ zero
    proof = refl
law : zero ≡ zero
law = Parent.proof
|}
      in
      accepts ~bare:true source;
      rejects ~bare:true
        (source ^ "bad : Nat\nbad = Parent.n\n")
        "not in scope: Parent.n";
      rejects ~bare:true
        (source ^ "bad : Nat\nbad = read\n")
        "No instance of type Nat");
  it "should retry a bind payload before collecting local instance fields"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source result =
        {|open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero)
record Wrap : Set₁ where
  constructor wrap
  field T : Set → Set
Fn : Bool → Set → Set → Set
Fn true X Y = X → Y
Fn false X Y = Y
record Act (b : Bool) (G X Y : Set) : Set where
  field _#_ : G → Fn b X Y
open Act ⦃ ... ⦄
instance
  app : {X Y : Set} → Act true (X → Y) X Y
  app .Act._#_ f x = f x
record Bind (w : Wrap) : Set₁ where
  field _>>=_ : {A B : Set} → Wrap.T w A → (A → Wrap.T w B) → Wrap.T w B
open Bind ⦃ ... ⦄
data Box (X : Set) : Set where
  box : X → Box X
instance
  second : Bind (wrap (λ A → Bool))
  second .Bind._>>=_ b f = b
  bind : Bind (wrap Box)
  bind .Bind._>>=_ (box x) f = f x
test : Box |}
        ^ result ^ {|
test = do
  x ← box zero
  box # x
|}
      in
      accepts ~bare:true ~options (source "Nat");
      rejects ~bare:true ~options (source "Bool") "No instance of type Act");
  it "should use a shared binder index while the effect projection waits"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source one other =
        {|open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero)
record Wrap : Set₁ where
  constructor wrap
  field T : Set → Set
record F (w : Wrap) : Set₁ where
  field pure : {A : Set} → A → Wrap.T w A
open F ⦃ ... ⦄
instance
|}
        ^ one
        ^ {|
  two : F (wrap (λ A → Bool))
  two .F.pure x = true
Fn : Bool → Set → Set → Set
Fn true X Y = X → Y
Fn false X Y = Y
record Act (b : Bool) (G X Y : Set) : Set where
  field _#_ : G → Fn b X Y
open Act ⦃ ... ⦄
instance
  app : {X Y : Set} → Act true (X → Y) X Y
  app .Act._#_ f x = f x
|}
        ^ other ^ {|
test : Nat
test = pure # zero
|}
      in
      let one = {|  one : F (wrap (λ A → A))
  one .F.pure x = x|} in
      let other =
        {|  other : Act true (Bool → Bool) Bool Bool
  other .Act._#_ f x = f x|}
      in
      accepts ~bare:true ~options (source one other);
      rejects ~bare:true ~options (source "" other) "No instance of type F";
      rejects ~bare:true ~options
        (source ""
           {|  other : Act false (Bool → Bool) Bool Bool
  other .Act._#_ f = true|})
        "not a function type");
  it "should compare methods at the common family inferred by candidate trials"
    (fun () ->
      let source operation =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
record Act (A : Nat → Set) (R : Nat → Nat → Set) : Set where
  field act : ∀ {c d} → A d → R c d → A c
open Act {{...}}
postulate S R : Nat → Nat → Set
F : Nat → Bool → Nat → Set
F n false m = R m n
F n true m = S m n
postulate
  other : ∀ {n a b} → S b n → R a b → S a n
  op : ∀ {n a b} → S b n → R a b → S a n
  rel : ∀ {n a b} → R b n → R a b → R a n
run : ∀ {n} i {a b} → F n i b → R a b → F n i a
run false s r = rel s r
run true s r = %s s r
instance
  direct : ∀ {n} → Act (λ m → S m n) R
  direct = record { act = op }
  general : ∀ {n i} → Act (F n i) R
  general {i = i} = record { act = run i }
test : ∀ {n a b} → S b n → R a b → S a n
test s r = act s r
|}
          operation
      in
      accepts ~bare:true (source "op");
      rejects ~bare:true (source "other") "Resolve instance argument")
