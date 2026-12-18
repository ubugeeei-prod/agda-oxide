let accepts, rejects = Source_cases.(accepts, rejects)

let rewriting, relation, fatal_rejects =
  Rewriting_sources_test.(rewriting, relation, fatal_rejects)

let register it =
  it "should check the rewrite relation" (fun () ->
      rejects "postulate R : ℕ → ℕ → Set\n{-# BUILTIN REWRITE R #-}\n"
        "[NeedOptionRewriting] Option --rewriting needed";
      accepts ~options:rewriting
        "postulate\n\
        \  _~_ : {A : Set} → A → A → Set\n\
        \  f : ℕ → ℕ\n\
        \  f-id : (n : ℕ) → f n ~ n\n\
         {-# BUILTIN REWRITE _~_ #-}\n\
         {-# REWRITE f-id #-}\n\
         three : f 3 ≡ 3\n\
         three = refl\n";
      rejects ~options:rewriting
        "postulate R : {A : Set} {x y : A} → Set\n{-# BUILTIN REWRITE R #-}\n"
        "because its two final arguments are not both visible.";
      rejects ~options:rewriting
        "postulate R : ℕ → Set\n{-# BUILTIN REWRITE R #-}\n"
        "because it should accept at least two arguments";
      rejects ~options:rewriting
        "postulate R : ℕ → ℕ → ℕ\n{-# BUILTIN REWRITE R #-}\n"
        "because its type does not end in a sort, but in Nat";
      rejects ~options:rewriting "{-# BUILTIN REWRITE R #-}\n" "not in scope: R";
      rejects ~options:rewriting "{-# BUILTIN REWRITE zero #-}\n"
        "unsupported: a rewrite relation that is not a definition");
  it "should register the reduced definition behind a rewrite relation alias"
    (fun () ->
      List.iter
        (fun equation ->
          accepts ~options:rewriting
            ("postulate\n\
             \  R : Bool → ℕ → ℕ → Set\n\
             \  f : ℕ → ℕ\n\
             \  p : R true (f 0) 0\n\n\
              Alias : ℕ → ℕ → Set\n" ^ equation
           ^ "\n\
              {-# BUILTIN REWRITE Alias #-}\n\
              {-# REWRITE p #-}\n\
              check : f 0 ≡ 0\n\
              check = refl\n"))
        [ "Alias x y = R true x y"; "Alias = R true" ]);
  it
    "should accept rewrite relations stuck on a case split or pending \
     definition" (fun () ->
      accepts ~options:rewriting
        {|Split : Bool → Set → Set
Split true A = A
Split false A = ℕ
{-# BUILTIN REWRITE Split #-}

Forward : Set → Set → Set
{-# BUILTIN REWRITE Forward #-}
Forward A B = A
|});
  it "should reject rewrite relations that reduce to a variable" (fun () ->
      let rejects_relation source =
        rejects ~options:rewriting source
          "[InvalidBuiltin] Invalid rewrite relation"
      in
      rejects_relation
        {|R : {A : Set} → Set → Set → Set
R {A} B C = A
{-# BUILTIN REWRITE R #-}
|};
      rejects_relation
        {|choose : Bool → Set → Set → Set
choose true A B = A
choose false A B = B

module M (select : Bool) where
  R : Set → Set → Set
  R A B = choose select A B

module N = M true
{-# BUILTIN REWRITE N.R #-}
|});
  it "should accept a projected rewrite relation" (fun () ->
      accepts ~options:rewriting
        {|record Relations : Set₁ where
  field related : ℕ → ℕ → Set

R : Relations → ℕ → ℕ → Set
R rules x y = Relations.related rules x y
{-# BUILTIN REWRITE R #-}
|});
  it "should reject builtin rewrite bindings inside a bound context" (fun () ->
      rejects ~options:rewriting
        {|module M (A : Set) where
  postulate R : A → A → Set
  {-# BUILTIN REWRITE R #-}
|}
        "The BUILTIN pragma cannot appear inside a bound context");
  it "should report illegal rules as Agda does" (fun () ->
      let illegal body fragment =
        fatal_rejects body fragment;
        (* Without --warning=error the rule is only left out. *)
        accepts ~options:rewriting (relation ^ body)
      in
      illegal
        "postulate\n\
        \  f : ℕ → ℕ\n\
        \  any : (m n : ℕ) → f m ≡ n\n\
         {-# REWRITE any #-}\n"
        "[RewriteVariablesNotBoundByLHS] any is not a legal rewrite rule, \
         since the following variables are not bound by the left hand side: n";
      illegal
        "postulate\n\
        \  f : ℕ → ℕ\n\
        \  ignore : (m n : ℕ) → f m ≡ m\n\
         {-# REWRITE ignore #-}\n"
        "following variables are not bound by the left hand side: n";
      illegal
        "zero+ : (n : ℕ) → zero + n ≡ n\n\
         zero+ n = refl\n\
         {-# REWRITE zero+ #-}\n"
        "[RewriteLHSReduces] zero+ is not a legal rewrite rule, since the \
         left-hand side zero + n reduces to n";
      illegal
        "postulate everything : (n : ℕ) → n ≡ zero\n\
         {-# REWRITE everything #-}\n"
        "[RewriteLHSNotDefinitionOrConstructor]";
      illegal "postulate p : ℕ\n{-# REWRITE p #-}\n"
        "[RewriteDoesNotTargetRewriteRelation] p does not target rewrite \
         relation";
      illegal "postulate p : List ℕ ≡ List ℕ\n{-# REWRITE p #-}\n"
        "[RewriteHeadSymbolIsTypeConstructor] p is not a legal rewrite rule, \
         since the head symbol List is a type constructor.";
      illegal
        "postulate\n\
        \  f : ℕ → ℕ\n\
        \  f-0 : f 0 ≡ 0\n\
         {-# REWRITE f-0 #-}\n\
         {-# REWRITE f-0 #-}\n"
        "[DuplicateRewriteRule] Rewrite rule f-0 has already been added";
      illegal "{-# REWRITE #-}\n" "[EmptyRewritePragma] Empty REWRITE pragma";
      illegal "{-# REWRITE missing #-}\n" "[NotInScope] Not in scope: missing";
      (* A pattern synonym is no rule either; [pattern] itself is a mark
         that --warning=error refuses. *)
      accepts ~options:rewriting
        (relation ^ "pattern one = suc zero\n{-# REWRITE one #-}\n");
      illegal "f : ℕ → ℕ\nf n = n\n  where\n  {-# REWRITE n #-}\n"
        "[NotARewriteRule] n is not a legal rewrite rule";
      fatal_rejects
        "postulate f : ℕ → ℕ\n\
         later : (n : ℕ) → f n ≡ n\n\
         {-# REWRITE later #-}\n\
         later n = later n\n"
        "[RewriteBeforeFunctionDefinition] Rewrite rule from function later \
         cannot be added before the function definition";
      rejects "postulate\n  f : ℕ → ℕ\n  f-0 : f 0 ≡ 0\n{-# REWRITE f-0 #-}\n"
        "[NeedOptionRewriting]");
  (* [Legal] in rewriting.agda asks both sides to have the head's sort and
     every variable to occur on the left; under it a step keeps sorts
     ([preserve]). Each module below is one case of [Conditions] or
     [NonLinear] there, and pinned Agda 2.8.0 gives the verdicts asserted. *)
  it "should rewrite only by rules that Legal admits" (fun () ->
      (* A legal rule fires, below a symbol too. *)
      accepts ~options:rewriting
        (relation
       ^ "postulate\n\
         \  A : Set\n\
         \  k : A → A\n\
         \  k-id : (x : A) → k x ≡ x\n\
          {-# REWRITE k-id #-}\n\
          use : (x : A) → k (k x) ≡ x\n\
          use x = refl\n");
      (* [unbound-result-untyped]: y does not occur on the left, so the rule
         is left out and k x does not become g y. *)
      rejects ~options:rewriting
        (relation
       ^ "postulate\n\
         \  A B : Set\n\
         \  k : A → A\n\
         \  g : B → A\n\
         \  unbound : (x : A) (y : B) → k x ≡ g y\n\
          {-# REWRITE unbound #-}\n\
          use : (x : A) (y : B) → k x ≡ g y\n\
          use x y = refl\n")
        "k x ≡ k x !=< k x ≡ g y";
      (* [variable-result-untyped]: a variable left-hand side has no head
         symbol, so the rule is left out. *)
      rejects ~options:rewriting
        (relation
       ^ "postulate\n\
         \  A : Set\n\
         \  c : A\n\
         \  everything : (x : A) → x ≡ c\n\
          {-# REWRITE everything #-}\n\
          use : (x : A) → x ≡ c\n\
          use x = refl\n")
        "x ≡ x !=< x ≡ c";
      (* [not-an-instance]: matching p x x by union would rewrite p c (k c).
         Agda compares the two bindings and leaves that term alone, as agx
         does. *)
      let diagonal =
        relation
        ^ "postulate\n\
          \  A : Set\n\
          \  c : A\n\
          \  k : A → A\n\
          \  p : A → A → A\n\
          \  diagonal : (x : A) → p x x ≡ x\n\
           {-# REWRITE diagonal #-}\n"
      in
      accepts ~options:rewriting (diagonal ^ "use : p c c ≡ c\nuse = refl\n");
      rejects ~options:rewriting
        (diagonal ^ "use : p c (k c) ≡ c\nuse = refl\n")
        "p c (k c) ≡ p c (k c) !=< p c (k c) ≡ c");
  (* Pinned Agda 2.8.0 gives each verdict below. A variable that occurs on
     the right only below a binder is still unbound, so its rule is left out
     and the equation stays unproved. *)
  it "should find the right-hand side's variables below its binders" (fun () ->
      let unbound sides =
        let body =
          "postulate\n  f : ℕ → ℕ → ℕ\n  F : ℕ → Set\n  bad : (m n : ℕ) → "
          ^ sides ^ "\n{-# REWRITE bad #-}\n"
        in
        fatal_rejects body
          "[RewriteVariablesNotBoundByLHS] bad is not a legal rewrite rule, \
           since the following variables are not bound by the left hand side: \
           n";
        rejects ~options:rewriting
          (relation ^ body ^ "use : (m n : ℕ) → " ^ sides ^ "\nuse m n = refl\n")
          "!=<"
      in
      unbound "f m ≡ (λ k → n)";
      unbound "F m ≡ (ℕ → F n)";
      unbound "F m ≡ (F n → ℕ)";
      (* The variables bound on the left may occur below binders. *)
      accepts ~options:rewriting
        (relation
       ^ "postulate\n\
         \  f : ℕ → ℕ → ℕ\n\
         \  F : ℕ → Set\n\
         \  shift : (m : ℕ) → f m ≡ (λ k → k + m)\n\
         \  spread : (m : ℕ) → F (suc m) ≡ ((k : ℕ) → F (k + m))\n\
          {-# REWRITE shift spread #-}\n\
          five : f 2 3 ≡ 5\n\
          five = refl\n\
          apply : ((k : ℕ) → F (k + 2)) → F 3\n\
          apply h = h\n"));
  (* A module parameter is a variable of the rule. A head declared in the
     module takes it as an argument, so the left-hand side binds it; a head
     declared outside does not. Pinned Agda 2.8.0 agrees. *)
  it "should treat module parameters as variables of a rule" (fun () ->
      accepts ~options:rewriting
        (relation
       ^ "module M (k : ℕ) where\n\
         \  postulate\n\
         \    f : ℕ → ℕ\n\
         \    r : (n : ℕ) → f n ≡ k\n\
         \  {-# REWRITE r #-}\n\
         \  use : f 3 ≡ k\n\
         \  use = refl\n");
      fatal_rejects
        "postulate\n\
        \  f : ℕ → ℕ\n\
         module M (k : ℕ) where\n\
        \  postulate\n\
        \    r : (n : ℕ) → f n ≡ k\n\
        \  {-# REWRITE r #-}\n"
        "[RewriteVariablesNotBoundByLHS] r is not a legal rewrite rule, since \
         the following variables are not bound by the left hand side: k");
  (* An omitted argument of the rule is a solved metavariable, which the
     left-hand side matches as written: [g] at another type is left alone. *)
  it "should match the solved implicit arguments of a rule" (fun () ->
      let rule =
        relation
        ^ "postulate\n\
          \  g : {A : Set} → A → A\n\
          \  g-suc : (x : ℕ) → g x ≡ suc x\n\
           {-# REWRITE g-suc #-}\n\
           four : g 3 ≡ 4\n\
           four = refl\n"
      in
      accepts ~options:rewriting rule;
      rejects ~options:rewriting
        (rule ^ "same : g true ≡ true\nsame = refl\n")
        "g Bool true ≡ g Bool true !=< g Bool true ≡ true";
      accepts ~options:rewriting
        (relation
       ^ "postulate\n\
         \  g : {A : Set} → A → A\n\
         \  g-id : {A : Set} (x : A) → g x ≡ x\n\
          {-# REWRITE g-id #-}\n\
          three : g 3 ≡ 3\n\
          three = refl\n\
          same : g true ≡ true\n\
          same = refl\n"));
  it "should rewrite Set terms with propositions enabled" (fun () ->
      let options = "{-# OPTIONS --rewriting --prop #-}\n" in
      accepts ~options
        (relation
       ^ {|
postulate
  F : Set → Set
  G : Set → Set
  decode : (X : Set) → F (G X) ≡ X
{-# REWRITE decode #-}
test : F (G ℕ) ≡ ℕ
test = refl
|}
        );
      accepts ~options
        (relation
       ^ {|
postulate
  P : Prop
  g : P → ℕ
  f : ℕ → (P → ℕ) → ℕ
  rule : (p : P) (k : P → ℕ) → f (g p) k ≡ k p
{-# REWRITE rule #-}
test : (p : P) (k : P → ℕ) → f (g p) k ≡ k p
test p k = refl
|}
        );
      rejects ~options
        (relation
       ^ {|
postulate
  P : Prop
  f : P → P → ℕ
  rule : (p : P) → f p p ≡ 0
{-# REWRITE rule #-}
|}
        )
        "matches an irrelevant argument";
      rejects ~options
        (relation
       ^ {|
postulate
  P : Prop
  p : P
  f : P → ℕ
  rule : f p ≡ 0
{-# REWRITE rule #-}
|}
        )
        "matches an irrelevant argument");
  it "should match a partially applied postulate at a function type" (fun () ->
      accepts ~options:rewriting
        (relation
       ^ {|
postulate
  ret : {A : Set} → A → A
  bind : {A : Set} → A → (A → A) → A
  right : {A : Set} (x : A) → bind x (ret {A}) ≡ x
{-# REWRITE right #-}
test : bind 1 ret ≡ 1
test = refl
|}
        ));
  it "should compare the captured arguments of a function pattern" (fun () ->
      rejects ~options:rewriting
        (relation
       ^ {|
postulate
  ret : ℕ → ℕ → ℕ
  bind : ℕ → (ℕ → ℕ) → ℕ
  right : (x : ℕ) → bind x (ret x) ≡ x
{-# REWRITE right #-}
test : bind 1 (ret 2) ≡ 1
test = refl
|}
        )
        "!=<");
  it "should compare a field of a record bound earlier in the pattern"
    (fun () ->
      let source n =
        relation
        ^ Printf.sprintf
            {|
record R : Set where
  constructor box
  field cost : ℕ
open R
postulate
  f : R → ℕ → ℕ
  rule : (r : R) → f r (cost r) ≡ 0
{-# REWRITE rule #-}
test : (r : R) → f r (cost r) ≡ 0
test r = refl
exact : f (box 1) %d ≡ 0
exact = refl
|}
            n
      in
      accepts ~options:rewriting (source 1);
      rejects ~options:rewriting (source 2) "!=<";
      rejects ~options:rewriting
        (relation
       ^ {|
record R : Set where
  field cost : ℕ
postulate
  f : ℕ → R → ℕ
  rule : (r : R) → f (R.cost r) r ≡ 0
{-# REWRITE rule #-}
|}
        )
        "unsupported: a rewrite rule with this left-hand side pattern");
  it "should distinguish different rigid heads at a postulated carrier"
    (fun () ->
      accepts ~options:rewriting
        (relation
       ^ {|
postulate
  A : Set
  k : A
  f : A → A → ℕ
  other : (x y : A) → f x y ≡ 0
  same : (x : A) → f x x ≡ 1
{-# REWRITE other same #-}
test : (x : A) → f x k ≡ 0
test x = refl
equal : f k k ≡ 1
equal = refl
|}
        ));
  it "should fall through for a constant continuation at a rigid result"
    (fun () ->
      let source result =
        relation
        ^ {|
postulate
  ret : ℕ → ℕ
  run : ℕ → (ℕ → ℕ) → ℕ
  beta : (n : ℕ) (f : ℕ → ℕ) → run (ret n) f ≡ f n
  eta : (n : ℕ) → run n ret ≡ n
{-# REWRITE beta eta #-}
branch : ℕ → ℕ
branch zero = ret zero
branch (suc n) = n
direct : (n : ℕ) → run (ret 1) (λ _ → branch n) ≡ branch n
direct n = refl
test : (m n : ℕ) → run (ret 1) (λ _ → branch (m + n)) ≡ |}
        ^ result ^ "\ntest m n = refl\n"
      in
      accepts ~options:rewriting (source "branch (m + n)");
      rejects ~options:rewriting (source "ret 1") "!=<";
      accepts ~options:rewriting
        (relation
       ^ {|
postulate
  ret : ℕ → ℕ
  run : ℕ → (ℕ → ℕ) → ℕ
  beta : (n : ℕ) (f : ℕ → ℕ) → run (ret n) f ≡ f n
  eta : (n : ℕ) → run n ret ≡ n
{-# REWRITE beta eta #-}
test : run (ret 1) (λ _ → 2) ≡ 2
test = refl
|}
        );
      rejects ~options:rewriting
        (relation
       ^ {|
record R : Set where
  constructor mk
postulate
  ret : ℕ → R
  other : R
  run : (ℕ → R) → ℕ
  beta : (f : ℕ → R) → run f ≡ 0
  eta : run ret ≡ 1
{-# REWRITE beta eta #-}
test : run (λ _ → other) ≡ 0
test = refl
|}
        )
        "!=<");
  it "should distinguish a changed argument from an eta expansion" (fun () ->
      let source n =
        relation
        ^ Printf.sprintf
            {|
postulate
  ret : ℕ → ℕ
  run : ℕ → (ℕ → ℕ) → ℕ
  beta : (n : ℕ) (f : ℕ → ℕ) → run (ret n) f ≡ f n
  eta : (n : ℕ) → run n ret ≡ n
{-# REWRITE beta eta #-}
test : run (ret 1) (λ n → ret (suc n)) ≡ ret %d
test = refl
|}
            n
      in
      accepts ~options:rewriting (source 2);
      rejects ~options:rewriting (source 1) "!=<");
  it "should keep an eta record argument convertible to its constructor"
    (fun () ->
      let source n =
        relation
        ^ Printf.sprintf
            {|
record R : Set where
  constructor mk
postulate
  ret : R → ℕ
  run : (R → ℕ) → ℕ
  other : (f : R → ℕ) → run f ≡ 0
  eta : run ret ≡ 1
{-# REWRITE other eta #-}
test : run (λ _ → ret mk) ≡ %d
test = refl
|}
            n
      in
      accepts ~options:rewriting (source 1);
      rejects ~options:rewriting (source 0) "!=<");
  it "should prune beneath a decoder only when its pattern cannot match"
    (fun () ->
      let source tag =
        relation
        ^ Printf.sprintf
            {|
postulate
  A T : Set
  U F G : T → T
  V : T → Set
  decode : (x : T) → V (U (G x)) ≡ A
{-# REWRITE decode #-}
K : T → Set
K x = V (U (%s x))
postulate
  D : (B : A → T) (a : A) → K (B a) → Set
  R : {B : A → T} → ((a : A) → K (B a)) → Set
  goal : ∀ {B : A → T} {f} → (∀ a → D B a (f a)) → R f
|}
            tag
      in
      accepts ~options:rewriting (source "F");
      rejects ~options:rewriting (source "G") "unsolved metavariable");
  it "should distinguish tags carrying different type constructors" (fun () ->
      accepts ~options:rewriting
        (relation
       ^ {|
record Unit : Set where
  constructor tt
postulate
  A : Set
  tag : Set → A
  f : A → A → ℕ
  other : (x y : A) → f x y ≡ 0
  same : (x : A) → f x x ≡ 1
{-# REWRITE other same #-}
test : f (tag ℕ) (tag Unit) ≡ 0
test = refl
equal : f (tag ℕ) (tag ℕ) ≡ 1
equal = refl
|}
        ));
  it "should distinguish nested binders when comparing repeated arguments"
    (fun () ->
      let source variable =
        relation
        ^ Printf.sprintf
            {|
postulate
  tag : (ℕ → ℕ → ℕ) → ℕ
  check : ℕ → ℕ → ℕ
  same : (n : ℕ) → check n n ≡ zero
{-# REWRITE same #-}
test : check (tag (λ x y → suc x)) (tag (λ a b → suc %s)) ≡ zero
test = refl
|}
            variable
      in
      accepts ~options:rewriting (source "a");
      rejects ~options:rewriting (source "b") "!=<");
  it "should refuse rules outside the fragment it decides" (fun () ->
      let refused ?(options = rewriting) body fragment =
        rejects ~options (relation ^ body) ("unsupported: " ^ fragment)
      in
      refused
        "data D : Set where\n\
        \  d : ℕ → D\n\
         postulate at-zero : d zero ≡ d 1\n\
         {-# REWRITE at-zero #-}\n"
        "a rewrite rule with a constructor head and a non-variable pattern";
      refused
        "record R : Set where\n\
        \  constructor make\n\
        \  field value : ℕ\n\
         postulate r : (x : ℕ) → make x ≡ make zero\n\
         {-# REWRITE r #-}\n"
        "a rewrite rule for this constructor";
      refused
        "postulate\n  f : (ℕ → ℕ) → ℕ\n  f-s : f suc ≡ 0\n{-# REWRITE f-s #-}\n"
        "a rewrite rule that matches a function";
      refused
        "record P : Set where\n\
        \  field fst : ℕ\n\
         postulate\n\
        \  g : ℕ → P\n\
        \  f : P → ℕ\n\
        \  f-g : (n : ℕ) → f (g n) ≡ n\n\
         {-# REWRITE f-g #-}\n"
        "a rewrite rule that matches a record with eta by its projections";
      refused "postulate\n  f : .ℕ → ℕ\n  f-0 : f 0 ≡ 0\n{-# REWRITE f-0 #-}\n"
        "a rewrite rule that matches an irrelevant argument";
      refused
        "postulate\n\
        \  f : ℕ → ℕ\n\
        \  f-v : (g : ℕ → ℕ) → f (g 0) ≡ 0\n\
         {-# REWRITE f-v #-}\n"
        "a rewrite rule with this left-hand side pattern";
      refused
        "id : ℕ → ℕ\n\
         id n = n\n\
         {-# INLINE id #-}\n\
         postulate i : (n : ℕ) → id n ≡ n\n\
         {-# REWRITE i #-}\n"
        "a rewrite rule whose head is inlined";
      refused
        "data D (n : ℕ) : Set where\n\
        \  d : D n\n\
         get : (n : ℕ) → D n → ℕ\n\
         get n d = n\n\
         postulate g : (n : ℕ) (x : D n) → get n x ≡ 0\n\
         {-# REWRITE g #-}\n"
        "a rewrite rule whose head may be projection-like";
      let unprojected marks =
        relation
        ^ "data D (n : ℕ) : Set where\n\
          \  d : D n\n\
           get : (n : ℕ) → D n → ℕ\n\
           get n d = n\n" ^ marks
        ^ "postulate g : (n : ℕ) (x : D n) → get n x ≡ 0\n\
           {-# REWRITE g #-}\n\
           zero' : (n : ℕ) (x : D n) → get n x ≡ 0\n\
           zero' n x = refl\n"
      in
      accepts ~options:rewriting
        (unprojected "{-# NOT_PROJECTION_LIKE get #-}\n");
      accepts ~options:"{-# OPTIONS --rewriting --no-projection-like #-}\n"
        (unprojected "");
      refused
        "postulate\n\
        \  f : ℕ → ℕ\n\
        \  ax : (m : ℕ) → f m ≡ m\n\
         unused : (m n : ℕ) → f m ≡ m\n\
         unused m n = ax m\n\
         {-# REWRITE unused #-}\n"
        "a rewrite rule from a function with unused arguments";
      refused
        "postulate\n\
        \  f : ℕ → ℕ\n\
        \  f-0 : f 0 ≡ 0\n\
         data D : Set\n\
         {-# REWRITE f-0 #-}\n\
         data D where\n"
        "a rewrite rule while a definition is pending";
      refused
        "Id : ℕ → ℕ → Set\n\
         Id = _≡_\n\
         postulate\n\
        \  f : ℕ → ℕ\n\
        \  p : (n : ℕ) → Id (f n) n\n\
         {-# REWRITE p #-}\n"
        "a rewrite rule whose relation is computed")
