let accepts, rejects = Source_cases.(accepts, rejects)
let nat, bool = Pragmas_builtin_sources_test.(nat, bool)

let register it =
  it "should check that a builtin names the required sort of definition"
    (fun () ->
      let reject source pragma message =
        rejects ~bare:true
          (source ^ "\n{-# BUILTIN " ^ pragma ^ " #-}\n")
          message
      in
      reject nat "NATPLUS missing" "not in scope: missing";
      reject
        (nat ^ "postulate add : N → N → N\n")
        "NATPLUS add" "this builtin must be a defined function";
      reject bool "TRUE B" "expected a constructor: B";
      reject nat "CHAR Missing" "expected a type: Missing";
      reject nat "CHAR N" "CHAR needs its primitive type";
      reject nat "WORD64 N" "WORD64 needs its primitive type";
      reject nat "FROMNAT z" "expected a defined name: z";
      rejects ~bare:true
        (nat
       ^ "module Convert (n : N) where\n\
         \  conv : N\n\
         \  conv = n\n\
         \  {-# BUILTIN FROMNAT conv #-}\n")
        "a literal converter with module parameters");
  it "should check the universe and shape of each datatype builtin" (fun () ->
      rejects ~bare:true
        "data N : Set₁ where\n  z : N\n  s : N → N\n{-# BUILTIN NATURAL N #-}\n"
        "NATURAL needs zero and successor constructors of a datatype in Set";
      rejects ~bare:true
        "data T : Set where\n  tt : T\n{-# BUILTIN UNIT T #-}\n"
        "UNIT needs a record type in Set with no fields";
      accepts ~bare:true
        "record T : Set where\n  constructor tt\n{-# BUILTIN UNIT T #-}\n";
      rejects ~bare:true
        "record P (A : Set) (B : A → Set) : Set where\n\
        \  constructor _,_\n\
        \  field\n\
        \    fst : A\n\
        \    snd : B fst\n\
         {-# BUILTIN SIGMA P #-}\n"
        "SIGMA needs a record type with two fields";
      (* Agda 2.8.0: "Builtin SIGMA must be a record type with two fields". *)
      let sigma declaration fields =
        "open import Agda.Primitive\n" ^ declaration
        ^ " Σ {a b} (A : Set a) (B : A → Set b) : Set (a ⊔ b) where\n" ^ fields
        ^ "{-# BUILTIN SIGMA Σ #-}\n"
      in
      rejects ~bare:true
        (sigma "data" "  _,_ : (x : A) → B x → Σ A B\n")
        "SIGMA needs a record type with two fields";
      rejects ~bare:true
        (sigma "record" "  constructor _,_\n  field fst : A\n")
        "SIGMA needs a record type with two fields";
      accepts ~bare:true
        (sigma "record"
           "  constructor _,_\n  field\n    fst : A\n    snd : B fst\n");
      (* Agda issue 8453: primStringUncons would build an ill-typed pair. *)
      rejects ~bare:true
        (sigma "record" "  constructor _,_\n  field\n    fst : A\n    snd : A\n")
        "SIGMA needs a record type with two fields";
      List.iter
        (fun builtin ->
          let pragma = "{-# BUILTIN " ^ builtin ^ " C #-}\n" in
          accepts ~bare:true ("postulate C : Set\n" ^ pragma);
          rejects ~bare:true
            ("postulate C : Set₁\n" ^ pragma)
            "needs a postulate of type Set";
          rejects ~bare:true
            ("postulate C : Set\nmodule _ (A : Set) where\n  " ^ pragma)
            "cannot appear inside a bound context")
        [ "CHAR"; "STRING"; "WORD64" ];
      (* A small equality works for rewrite but does not change the
         required type of a built-in primitive. *)
      let relation =
        "data _≡_ {A : Set} (x : A) : A → Set where\n\
        \  refl : x ≡ x\n\
         {-# BUILTIN EQUALITY _≡_ #-}\n"
      in
      accepts ~bare:true
        (relation
       ^ "data B : Set where\n\
         \  t : B\n\
          same : (b : B) → b ≡ t → B\n\
          same b p rewrite p = t\n");
      rejects ~bare:true
        (relation
       ^ "primitive primEraseEquality : ∀ {A : Set} {x y : A} → x ≡ y → x ≡ y\n"
        )
        "needs the standard equality type";
      rejects ~bare:true
        {|
data _≡_ {A : Set} (x : A) : A → Set₁ where
  refl : x ≡ x
{-# BUILTIN EQUALITY _≡_ #-}
data B : Set where
  t : B
same : (b : B) → b ≡ t → B
same b p rewrite p = t
|}
        "unsupported: an EQUALITY builtin other than";
      rejects ~bare:true
        "data Always {A : Set} (x : A) : A → Set where\n\
        \  always : (y : A) → Always x y\n\
         {-# BUILTIN EQUALITY Always #-}\n"
        "wrong type of constructor of EQUALITY");
  it "should check constructor roles independently of declaration order"
    (fun () ->
      accepts ~bare:true
        "data N : Set where\n\
        \  s : N → N\n\
        \  z : N\n\
         {-# BUILTIN NATURAL N #-}\n\
         two : N\n\
         two = 2\n";
      rejects ~bare:true
        "data N : Set where\n  a b : N → N\n{-# BUILTIN NATURAL N #-}\n"
        "NATURAL needs zero and successor constructors";
      rejects ~bare:true
        "data NatShape (A : Set) : Set where\n\
        \  z : NatShape A\n\
        \  s : NatShape A → NatShape A\n\
         {-# BUILTIN NATURAL NatShape #-}\n"
        "NATURAL needs zero and successor constructors")
