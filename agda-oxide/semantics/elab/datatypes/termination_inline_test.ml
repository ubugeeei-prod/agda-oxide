let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let run () =
  describe "termination inlining" @@ fun it ->
  it "should inspect recursive source types inferred for composition" (fun () ->
      let source flag body =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K %s #-}
module Demo where
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Sigma using (Σ)
infixl 5 _∘_
_∘_ : {X Y : Set} {Z : Y → Set₁}
    → ((y : Y) → Z y) → (f : X → Y) → (x : X) → Z (f x)
g ∘ f = λ x → g (f x)
data Tree : Set
Index : Tree → Set
data Tree where
 leaf : Tree
 node : (t : Tree) → (Index t → Tree) → Tree
Index leaf = Bool
Index (node t f) = Σ (Index t) (%s)
|}
          flag body
      in
      let composition = "Index ∘ f" in
      let good = source "--auto-inline" composition in
      accepts ~bare:true good;
      accepts ~bare:true (source "--no-auto-inline" "λ x → Index (f x)");
      rejects ~bare:true
        (source "--no-auto-inline" composition)
        "does not decrease";
      let reject body =
        rejects ~bare:true (source "--auto-inline" body) "does not decrease"
      in
      reject "Index ∘ (λ _ → node t f)";
      reject "(λ _ → Index (node t f)) ∘ f";
      Test.assert_eq ~expected:Check.Resource
        (Result.get_error
           (Check.run ~max_steps:100 ~path:"Demo.agda" (Source.of_string good)))
          .kind);
  it "should visit a dependent composition family at the supplied subtree"
    (fun () ->
      let source ?(map = "test") option_ pragma branch =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K %s #-}
module Demo where
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
data T : Set₁ where
  leaf : T
  node : (A : Set) → (A → T) → T
data U : Set₁ where
  branch : (A : Set) → (A → U) → U
data Empty : Set where
Total : T → Set
Total leaf = Empty
Total (node A f) = (x : A) → Total (f x)
Tree : Set₁
Tree = Σ T Total
_∘_ : ∀ {a b c} {X : Set a} {Y : Set b} {Z : Y → Set c}
    → ((y : Y) → Z y) → (f : X → Y) → (x : X) → Z (f x)
g ∘ f = λ x → g (f x)
infixl 5 _∘_
%s
outer : U → Tree
outer = test
 where
  test : U → Tree
  test (branch A f) = node A (fst ∘ %s ∘ %s) , snd ∘ %s ∘ %s
|}
          option_ pragma map branch map branch
      in
      let ordinary = source "--auto-inline" "" "f" in
      let loop = source "--auto-inline" "" "(λ _ → branch A f)" in
      let check eval_mode =
        let run max_steps body =
          Check.run ~eval_mode ~max_steps ~path:"Demo.agda"
            (Source.of_string body)
        in
        (match run 50_000 ordinary with
        | Ok result -> Test.assert_eq ~expected:11 (Check.declarations result)
        | Error d -> Test.failf "%s" d.message);
        let failure = Result.get_error (run 50_000 loop) in
        Test.assert_eq ~expected:Check.Typing failure.kind;
        Test.require
          (Test.contains failure.message "does not decrease")
          failure.message;
        Test.assert_eq ~expected:Check.Resource
          (Result.get_error (run 100 ordinary)).kind
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ];
      accepts ~bare:true (source "--auto-inline" "{-# INLINE _∘_ #-}" "f");
      rejects ~bare:true
        (source ~map:"(λ _ → test (branch A f))" "--auto-inline" "" "f")
        "does not decrease";
      rejects ~bare:true
        (source "--auto-inline" "{-# NOINLINE _∘_ #-}" "f")
        "does not decrease";
      rejects ~bare:true (source "--no-auto-inline" "" "f") "does not decrease");
  it "should compare an implicit function passed on as itself" (fun () ->
      (* [wf] is elaborated as [λ {y} → wf {_y}] against the implicit
         function type of the field. Upstream instantiates and eta-contracts
         the arguments of a call, so [acc wf] rebuilds the pattern. *)
      let source argument =
        {|
data _≤′_ (m : ℕ) : ℕ → Set where
  ≤′-refl : m ≤′ m
  ≤′-step : ∀ {n} → m ≤′ n → m ≤′ suc n

data Acc (x : ℕ) : Set where
  acc : (∀ {y} → suc y ≤′ x → Acc y) → Acc x

data Big (n : ℕ) : Set where
  big : ∀ {y} → suc y ≤′ n → Big n

postulate
  mk : ∀ {n} → Big n
  weaken : ∀ {y x} → suc y ≤′ x → suc y ≤′ x

mutual
  down : ∀ {n} → Acc n → Big n → ℕ
  down (acc wf) (big p) = again (wf p)

  again : ∀ {n} → Acc n → ℕ
  again (acc wf) = down (acc |}
        ^ argument ^ ") mk\n"
      in
      accepts (source "wf");
      accepts (source "(λ {y} p → wf {y} p)");
      (* A lambda that does more than pass its argument on is unrelated.
         Agda 2.8.0 rejects it. *)
      rejects (source "(λ p → wf (weaken p))") "does not decrease";
      rejects (source "(λ {y} p → wf {y} (weaken p))") "does not decrease");
  it "should look through a let definition as upstream substitutes it"
    (fun () ->
      accepts
        {|
g : ℕ → ℕ
g zero = zero
g (suc n) = let m = n in h m
  where
  h : ℕ → ℕ
  h k = g k

f : ℕ → ℕ
f zero = zero
f (suc n) =
  let id : ℕ → ℕ
      id x = x
  in f (id n)
|};
      rejects {|
g : ℕ → ℕ
g zero = zero
g (suc n) = let m = suc n in g m
|}
        "does not decrease";
      rejects
        {|
f : ℕ → ℕ
f zero = zero
f (suc n) =
  let id : ℕ → ℕ
      id x = x
  in f (id (suc n))
|}
        "does not decrease");
  it "should keep calls through a let-bound record match subject to termination"
    (fun () ->
      rejects
        {|
record Pair : Set where
  constructor _,_
  field fst snd : ℕ

f : ℕ → ℕ
f zero = zero
f (suc n) =
  let first : Pair → ℕ
      first (x , y) = x
  in f (first (suc n , n))
|}
        "does not decrease");
  it "should ensure that an INLINE function never hides a call" (fun () ->
      (* The pragma alone proves nothing: without descent the call fails. *)
      rejects
        "compose : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ\n\
         compose f g = λ x → f (g x)\n\
         {-# INLINE compose #-}\n\
         loop : ℕ → ℕ\n\
         loop = compose suc loop\n"
        "termination checking failed for loop";
      (* An argument the body drops keeps its call, so it is not inlined. *)
      rejects
        "const : ℕ → ℕ → ℕ\n\
         const x _ = x\n\
         {-# INLINE const #-}\n\
         f : ℕ → ℕ\n\
         f x = const zero (f x)\n"
        "termination checking failed for f";
      (* Without the pragma, the composition is an opaque call. *)
      rejects
        "compose : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ\n\
         compose f g = λ x → f (g x)\n\
         down : ℕ → ℕ\n\
         down zero = zero\n\
         down (suc n) = compose suc down n\n"
        "termination checking failed for down";
      accepts
        "compose : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ\n\
         compose f g = λ x → f (g x)\n\
         {-# INLINE compose #-}\n\
         down : ℕ → ℕ\n\
         down zero = zero\n\
         down (suc n) = compose suc down n\n");
  it "should keep the subterms that shifting and substitution leave unchanged"
    (fun () ->
      let x = Term.explicit "x" in
      let closed =
        [
          Term.Def 7;
          Term.Lam (x, Term.App (Term.Var 0, Term.Def 7));
          Term.Pi (x, Term.Def 7, Term.Var 0);
          Term.Proj (Term.Def 7, 0, 9);
          Term.Sort (Term.Universe (Term.Def 7));
          Term.Sort (Term.Proposition (Term.Def 7));
          Term.Sort (Term.Strict (Term.Def 7));
          Term.Sort Term.Level_universe;
        ]
      in
      List.iter
        (fun term ->
          Test.require
            (Termination.shift 0 2 term == term)
            "shifting a closed term copied it";
          Test.require
            (Termination.substitute 1 [| Term.Def 3 |] term == term)
            "substituting into a closed term copied it")
        closed;
      let open_ = Term.Var 0 in
      List.iter
        (fun (term, shifted, substituted) ->
          Test.assert_eq ~expected:shifted (Termination.shift 0 2 term);
          Test.assert_eq ~expected:substituted
            (Termination.substitute 1 [| Term.Def 3 |] term))
        [
          ( Term.Lam (x, Term.Var 1),
            Term.Lam (x, Term.Var 3),
            Term.Lam (x, Term.Def 3) );
          ( Term.Pi (x, open_, Term.Var 0),
            Term.Pi (x, Term.Var 2, Term.Var 0),
            Term.Pi (x, Term.Def 3, Term.Var 0) );
          ( Term.Pi (x, Term.Def 7, Term.Var 1),
            Term.Pi (x, Term.Def 7, Term.Var 3),
            Term.Pi (x, Term.Def 7, Term.Def 3) );
          ( Term.App (Term.Def 7, open_),
            Term.App (Term.Def 7, Term.Var 2),
            Term.App (Term.Def 7, Term.Def 3) );
          ( Term.App (open_, Term.Def 7),
            Term.App (Term.Var 2, Term.Def 7),
            Term.App (Term.Def 3, Term.Def 7) );
          ( Term.Proj (open_, 0, 9),
            Term.Proj (Term.Var 2, 0, 9),
            Term.Proj (Term.Def 3, 0, 9) );
          ( Term.Sort (Term.Universe open_),
            Term.Sort (Term.Universe (Term.Var 2)),
            Term.Sort (Term.Universe (Term.Def 3)) );
          ( Term.Sort (Term.Proposition open_),
            Term.Sort (Term.Proposition (Term.Var 2)),
            Term.Sort (Term.Proposition (Term.Def 3)) );
          ( Term.Sort (Term.Strict open_),
            Term.Sort (Term.Strict (Term.Var 2)),
            Term.Sort (Term.Strict (Term.Def 3)) );
        ]);
  it "should substitute inlined arguments without capture or escape" (fun () ->
      (* Conformance with `substitute-weakened` and `substitute-scoped` in
         termination.agda, on terms with every binder shape. *)
      let x = Term.explicit "x" in
      let level = Term.Sort (Term.Universe (Term.Var 0)) in
      let terms =
        [
          Term.Var 0;
          Term.Var 3;
          Term.Def 7;
          Term.Lam (x, Term.App (Term.Var 0, Term.Var 1));
          Term.Pi
            (x, Term.Var 2, Term.Lam (x, Term.App (Term.Var 1, Term.Var 4)));
          Term.App (Term.Proj (Term.Var 1, 0, 9), level);
          Term.Lam
            ( x,
              Term.Pi (x, Term.Var 1, Term.Sort (Term.Proposition (Term.Var 2)))
            );
        ]
      in
      let rec free_below bound depth = function
        | Term.Var index -> index < depth + bound
        | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _
        | Term.Sort
            ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
            | Term.Interval_universe | Term.Level_universe | Term.Size_universe
              ) ->
            true
        | Term.Lam (_, body) -> free_below bound (depth + 1) body
        | Term.Pi (_, domain, body) ->
            free_below bound depth domain && free_below bound (depth + 1) body
        | Term.App (fn, argument) ->
            free_below bound depth fn && free_below bound depth argument
        | Term.Proj (record, _, _) -> free_below bound depth record
        | Term.Sort
            (Term.Universe level | Term.Proposition level | Term.Strict level)
          ->
            free_below bound depth level
      in
      for count = 0 to 3 do
        let arguments =
          Array.init count (fun slot ->
              Term.App (Term.Var slot, Term.Lam (x, Term.Var 0)))
        in
        List.iter
          (fun term ->
            Test.assert_eq ~expected:term
              (Termination.substitute count arguments
                 (Termination.shift 0 count term));
            let outer = 4 in
            if free_below (count + outer) 0 term then
              Test.require
                (free_below outer 0
                   (Termination.substitute count arguments term))
                "a substituted term escapes its scope")
          terms
      done);
  it "should keep exactly the arguments that occurs reports" (fun () ->
      (* Conformance with `substitute-keeps` and `substitute-ignores` in
         termination.agda: each argument is a distinct marker, so it is in
         the result exactly when `occurs` holds for its index. *)
      let x = Term.explicit "x" in
      let terms =
        [
          Term.Var 0;
          Term.Var 2;
          Term.Lam (x, Term.App (Term.Var 1, Term.Var 3));
          Term.Pi
            (x, Term.Var 0, Term.Lam (x, Term.App (Term.Var 2, Term.Var 0)));
          Term.App
            ( Term.Proj (Term.Var 1, 0, 9),
              Term.Sort (Term.Universe (Term.Var 2)) );
        ]
      in
      let rec mentions marker = function
        | Term.Def id -> id = marker
        | Term.Var _ | Term.Con _ | Term.Meta _ | Term.Lit _
        | Term.Sort
            ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
            | Term.Interval_universe | Term.Level_universe | Term.Size_universe
              ) ->
            false
        | Term.Lam (_, body) -> mentions marker body
        | Term.Pi (_, domain, body) ->
            mentions marker domain || mentions marker body
        | Term.App (fn, argument) ->
            mentions marker fn || mentions marker argument
        | Term.Proj (record, _, _) -> mentions marker record
        | Term.Sort
            (Term.Universe level | Term.Proposition level | Term.Strict level)
          ->
            mentions marker level
      in
      for count = 1 to 3 do
        let arguments =
          Array.init count (fun index -> Term.Def (100 + index))
        in
        List.iter
          (fun term ->
            let result = Termination.substitute count arguments term in
            for index = 0 to count - 1 do
              Test.assert_eq
                ~expected:(Termination.occurs count index term)
                (mentions (100 + index) result)
            done)
          terms
      done);
  it "should look through INLINE functions given lambdas, types, and sorts"
    (fun () ->
      (* Agda 2.8.0 accepts each call once the INLINE function is unfolded. *)
      accepts
        {|app : (ℕ → ℕ) → ℕ → ℕ
app g x = g x
{-# INLINE app #-}
f : ℕ → ℕ
f zero = zero
f (suc n) = app (λ m → f m) n
cst : {A : Set} {B : Set₂} → A → B → A
cst a _ = a
{-# INLINE cst #-}
g : ℕ → ℕ
g zero = zero
g (suc n) = cst (g n) ((x : ℕ) → Set)
cst1 : {A : Set} {B : Set₁} → A → B → A
cst1 a _ = a
{-# INLINE cst1 #-}
h : ℕ → ℕ
h zero = zero
h (suc n) = cst1 (h n) (λ (X : Set) → X → X)
|};
      rejects
        {|app : (ℕ → ℕ) → ℕ → ℕ
app g x = g x
{-# INLINE app #-}
f : ℕ → ℕ
f zero = zero
f (suc n) = app (λ m → f (suc m)) n
|}
        "termination checking failed for f")
