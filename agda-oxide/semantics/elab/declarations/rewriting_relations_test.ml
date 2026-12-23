let accepts, rejects = Source_cases.(accepts, rejects)
let rewriting, relation = Rewriting_sources_test.(rewriting, relation)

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
        "The BUILTIN pragma cannot appear inside a bound context")
