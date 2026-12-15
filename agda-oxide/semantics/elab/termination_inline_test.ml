let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let run () =
  describe "termination inlining" @@ fun it ->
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
      let x = Core.explicit "x" in
      let closed =
        [
          Core.Def 7;
          Core.Lam (x, Core.App (Core.Var 0, Core.Def 7));
          Core.Pi (x, Core.Def 7, Core.Var 0);
          Core.Proj (Core.Def 7, 0, 9);
          Core.Sort (Core.Universe (Core.Def 7));
          Core.Sort (Core.Proposition (Core.Def 7));
          Core.Sort (Core.Strict (Core.Def 7));
          Core.Sort Core.Level_universe;
        ]
      in
      List.iter
        (fun term ->
          Test.require
            (Termination.shift 0 2 term == term)
            "shifting a closed term copied it";
          Test.require
            (Termination.substitute 1 [| Core.Def 3 |] term == term)
            "substituting into a closed term copied it")
        closed;
      let open_ = Core.Var 0 in
      List.iter
        (fun (term, shifted, substituted) ->
          Test.assert_eq ~expected:shifted (Termination.shift 0 2 term);
          Test.assert_eq ~expected:substituted
            (Termination.substitute 1 [| Core.Def 3 |] term))
        [
          ( Core.Lam (x, Core.Var 1),
            Core.Lam (x, Core.Var 3),
            Core.Lam (x, Core.Def 3) );
          ( Core.Pi (x, open_, Core.Var 0),
            Core.Pi (x, Core.Var 2, Core.Var 0),
            Core.Pi (x, Core.Def 3, Core.Var 0) );
          ( Core.Pi (x, Core.Def 7, Core.Var 1),
            Core.Pi (x, Core.Def 7, Core.Var 3),
            Core.Pi (x, Core.Def 7, Core.Def 3) );
          ( Core.App (Core.Def 7, open_),
            Core.App (Core.Def 7, Core.Var 2),
            Core.App (Core.Def 7, Core.Def 3) );
          ( Core.App (open_, Core.Def 7),
            Core.App (Core.Var 2, Core.Def 7),
            Core.App (Core.Def 3, Core.Def 7) );
          ( Core.Proj (open_, 0, 9),
            Core.Proj (Core.Var 2, 0, 9),
            Core.Proj (Core.Def 3, 0, 9) );
          ( Core.Sort (Core.Universe open_),
            Core.Sort (Core.Universe (Core.Var 2)),
            Core.Sort (Core.Universe (Core.Def 3)) );
          ( Core.Sort (Core.Proposition open_),
            Core.Sort (Core.Proposition (Core.Var 2)),
            Core.Sort (Core.Proposition (Core.Def 3)) );
          ( Core.Sort (Core.Strict open_),
            Core.Sort (Core.Strict (Core.Var 2)),
            Core.Sort (Core.Strict (Core.Def 3)) );
        ]);
  it "should substitute inlined arguments without capture or escape" (fun () ->
      (* Conformance with `substitute-weakened` and `substitute-scoped` in
         termination.agda, on terms with every binder shape. *)
      let x = Core.explicit "x" in
      let level = Core.Sort (Core.Universe (Core.Var 0)) in
      let terms =
        [
          Core.Var 0;
          Core.Var 3;
          Core.Def 7;
          Core.Lam (x, Core.App (Core.Var 0, Core.Var 1));
          Core.Pi
            (x, Core.Var 2, Core.Lam (x, Core.App (Core.Var 1, Core.Var 4)));
          Core.App (Core.Proj (Core.Var 1, 0, 9), level);
          Core.Lam
            ( x,
              Core.Pi (x, Core.Var 1, Core.Sort (Core.Proposition (Core.Var 2)))
            );
        ]
      in
      let rec free_below bound depth = function
        | Core.Var index -> index < depth + bound
        | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _
        | Core.Sort
            ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
            | Core.Interval_universe | Core.Level_universe | Core.Size_universe
              ) ->
            true
        | Core.Lam (_, body) -> free_below bound (depth + 1) body
        | Core.Pi (_, domain, body) ->
            free_below bound depth domain && free_below bound (depth + 1) body
        | Core.App (fn, argument) ->
            free_below bound depth fn && free_below bound depth argument
        | Core.Proj (record, _, _) -> free_below bound depth record
        | Core.Sort
            (Core.Universe level | Core.Proposition level | Core.Strict level)
          ->
            free_below bound depth level
      in
      for count = 0 to 3 do
        let arguments =
          Array.init count (fun slot ->
              Core.App (Core.Var slot, Core.Lam (x, Core.Var 0)))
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
      let x = Core.explicit "x" in
      let terms =
        [
          Core.Var 0;
          Core.Var 2;
          Core.Lam (x, Core.App (Core.Var 1, Core.Var 3));
          Core.Pi
            (x, Core.Var 0, Core.Lam (x, Core.App (Core.Var 2, Core.Var 0)));
          Core.App
            ( Core.Proj (Core.Var 1, 0, 9),
              Core.Sort (Core.Universe (Core.Var 2)) );
        ]
      in
      let rec mentions marker = function
        | Core.Def id -> id = marker
        | Core.Var _ | Core.Con _ | Core.Meta _ | Core.Lit _
        | Core.Sort
            ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
            | Core.Interval_universe | Core.Level_universe | Core.Size_universe
              ) ->
            false
        | Core.Lam (_, body) -> mentions marker body
        | Core.Pi (_, domain, body) ->
            mentions marker domain || mentions marker body
        | Core.App (fn, argument) ->
            mentions marker fn || mentions marker argument
        | Core.Proj (record, _, _) -> mentions marker record
        | Core.Sort
            (Core.Universe level | Core.Proposition level | Core.Strict level)
          ->
            mentions marker level
      in
      for count = 1 to 3 do
        let arguments =
          Array.init count (fun index -> Core.Def (100 + index))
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
