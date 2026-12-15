let accepts, rejects = Source_cases.(accepts, rejects)
let nat, equality = Pragmas_builtin_sources_test.(nat, equality)

let register it =
  it "should ensure that natural literals need a natural number type" (fun () ->
      accepts ~bare:true (nat ^ equality ^ "a : s (s z) ≡ 2\na = refl\n");
      rejects ~bare:true
        "data U : Set where\n  u : U\n{-# BUILTIN NATURAL U #-}\n"
        "NATURAL needs exactly two constructors";
      rejects ~bare:true
        "data P : Set where\n  a b : P\n{-# BUILTIN NATURAL P #-}\n"
        "NATURAL needs zero and successor constructors";
      (* The successor must take a number, not something else. *)
      rejects ~bare:true
        "data U : Set where\n\
        \  u : U\n\
         data W : Set where\n\
        \  z : W\n\
        \  s : U → W\n\
         {-# BUILTIN NATURAL W #-}\n"
        "NATURAL needs zero and successor constructors";
      rejects ~bare:true "{-# BUILTIN NATURAL Missing #-}\n"
        "expected a datatype");
  it "should reject a LIST constructor that cannot contain a list tail"
    (fun () ->
      rejects ~bare:true
        {|open import Agda.Primitive using (Level)
data Bad {a : Level} (A : Set a) : Set a where
  nil : Bad A
  cons : A → A → Bad A
{-# BUILTIN LIST Bad #-}
|}
        "LIST needs [] : List A and _∷_ : A → List A → List A");
  it "should give LIST and MAYBE their constructors by number of fields"
    (fun () ->
      accepts ~bare:true
        "data L (A : Set) : Set where\n\
        \  cons : A → L A → L A\n\
        \  nil : L A\n\
         {-# BUILTIN LIST L #-}\n\
         data M (A : Set) : Set where\n\
        \  just : A → M A\n\
        \  nothing : M A\n\
         {-# BUILTIN MAYBE M #-}\n";
      rejects ~bare:true
        "data L (A : Set) : Set where\n  nil : L A\n{-# BUILTIN LIST L #-}\n"
        "LIST needs exactly two constructors";
      rejects ~bare:true
        "data M (A : Set) : Set₁ where\n\
        \  just : A → M A\n\
        \  nothing : M A\n\
         {-# BUILTIN MAYBE M #-}\n"
        "MAYBE needs nothing : Maybe A and just : A → Maybe A";
      let declarations =
        {|primitive
  primCharType : Set
  primStringType : Set
{-# BUILTIN CHAR primCharType #-}
{-# BUILTIN STRING primStringType #-}
data L (A : Set) : Set where
  nil : L A
  cons : A → L A → L A
{-# BUILTIN LIST L #-}
primitive
  primStringToList : primStringType → L |}
      in
      accepts ~bare:true (declarations ^ "primCharType\n");
      rejects ~bare:true
        (declarations ^ "primStringType\n")
        "does not have the type of the primitive");
  it "should resolve obsolete builtin names without changing the binding"
    (fun () ->
      List.iter
        (fun (old, owner) ->
          let source = nat ^ "{-# BUILTIN " ^ old ^ " s #-}\n" in
          accepts ~bare:true source;
          accepts ~bare:true ~options:"{-# OPTIONS -WnoOldBuiltin #-}\n" source;
          rejects ~bare:true ~options:"{-# OPTIONS --warning=error #-}\n" source
            ("[OldBuiltin] Builtin " ^ old
           ^ " no longer exists. It is now bound by BUILTIN " ^ owner))
        [
          ("REFL", "EQUALITY");
          ("ZERO", "NATURAL");
          ("SUC", "NATURAL");
          ("NIL", "LIST");
          ("CONS", "LIST");
        ];
      accepts ~bare:true
        (nat ^ "{-# BUILTIN ZERO s #-}\n" ^ equality
       ^ "{-# BUILTIN EQUALITY _≡_ #-}\n\
          {-# BUILTIN REFL s #-}\n\
          proof : 0 ≡ z\n\
          proof = refl\n");
      rejects ~bare:true "{-# BUILTIN REFL missing #-}\n"
        "not in scope: missing";
      rejects ~bare:true
        "data T : Set where\n  c : T\n{-# BUILTIN ZERO c #-}\nx : T\nx = 0\n"
        "natural literals need the NATURAL builtin");
  it "should bind each builtin once among a module and its imports" (fun () ->
      let rebind = "data N : Set where\n  z : N\n  s : N → N\n" in
      rejects ~bare:true
        ("open import Agda.Builtin.Nat\n" ^ rebind
       ^ "{-# BUILTIN NATURAL N #-}\n")
        "duplicate binding for builtin NATURAL";
      rejects ~bare:true
        (rebind ^ "{-# BUILTIN NATURAL N #-}\nopen import Agda.Builtin.Nat\n")
        "duplicate binding for builtin NATURAL through the import of \
         Agda.Builtin.Nat";
      rejects ~bare:true
        (nat ^ "{-# BUILTIN NATURAL N #-}\n")
        "duplicate binding for builtin NATURAL";
      rejects ~bare:true
        "open import Agda.Builtin.Nat\n\
         data B : Set where\n\
        \  yes no : B\n\
         {-# BUILTIN BOOL B #-}\n"
        "duplicate binding for builtin BOOL";
      rejects ~bare:true
        "open import Agda.Builtin.Equality\n\
         data _≣_ {a} {A : Set a} (x : A) : A → Set a where\n\
        \  same : x ≣ x\n\
         {-# BUILTIN EQUALITY _≣_ #-}\n"
        "duplicate binding for builtin EQUALITY";
      rejects
        "plus : ℕ → ℕ → ℕ\n\
         plus zero n = n\n\
         plus (suc m) n = suc (plus m n)\n\
         {-# BUILTIN NATPLUS plus #-}\n"
        "duplicate binding for builtin NATPLUS";
      rejects ~bare:true
        "open import Agda.Builtin.FromNat\n\
         open import Agda.Builtin.Nat\n\
         from : Nat → Nat\n\
         from n = n\n\
         {-# BUILTIN FROMNAT from #-}\n"
        "duplicate binding for builtin FROMNAT";
      (* Two imports that bind a builtin differently cannot both be used. *)
      let modules =
        [
          ("Own", "module Own where\n" ^ rebind ^ "{-# BUILTIN NATURAL N #-}\n");
        ]
      in
      rejects ~bare:true ~modules "import Own\nopen import Agda.Builtin.Nat\n"
        "duplicate binding for builtin NATURAL through the import of \
         Agda.Builtin.Nat";
      (* Importing the same binding twice is not a second binding. *)
      accepts ~bare:true
        "open import Agda.Builtin.Nat\n\
         open import Agda.Builtin.Char\n\
         open import Agda.Builtin.String\n");
  it "should bind each builtin once among the modules a session checks"
    (fun () ->
      let modules =
        [
          ( "Own",
            "module Own where\n\
             data N : Set where\n\
            \  suc : N → N\n\
            \  zero : N\n\
             {-# BUILTIN NATURAL N #-}\n" );
          ("Uses", "module Uses where\nopen import Agda.Builtin.Nat\ntwo = 2\n");
          ("Numeral", "module Numeral where\nthree = 3\n");
          ( "Converter",
            "module Converter where\n\
             open import Agda.Builtin.Nat\n\
             from : Nat → Nat\n\
             from n = n\n\
             {-# BUILTIN FROMNAT from #-}\n" );
          ( "Other_converter",
            "module Other_converter where\n\
             open import Agda.Builtin.Nat\n\
             other : Nat → Nat\n\
             other n = n\n\
             {-# BUILTIN FROMNAT other #-}\n" );
        ]
      in
      (* Neither module imports the other, but the second one checked sees
         the binding of the first, as in Agda. *)
      rejects ~bare:true ~modules "import Uses\nimport Own\n"
        "duplicate binding for builtin NATURAL";
      rejects ~bare:true ~modules "import Converter\nimport Other_converter\n"
        "duplicate binding for builtin FROMNAT";
      (* Agda's own modules are precompiled: Agda reports their binding where
         they are imported. *)
      rejects ~bare:true ~modules "import Own\nimport Uses\n"
        "duplicate binding for builtin NATURAL through the import of \
         Agda.Builtin.Nat";
      (* A numeral in a module that binds no NATURAL is one of the session's. *)
      accepts ~bare:true ~modules
        "open import Agda.Builtin.Equality\n\
         open import Own\n\
         import Numeral\n\
         three : Numeral.three ≡ suc (suc (suc zero))\n\
         three = refl\n";
      rejects ~bare:true ~modules "import Numeral\nimport Own\n"
        "natural literals need the NATURAL builtin");
  (* Conformance with LiteralViews in interface.agda (record 0483):
     `imports-agree` and `session-resolves` say that a numeral read in an
     importing module, or in the root, means what it meant in the module
     that brought the binding. Pinned Agda 2.8.0 accepts the same root. *)
  it "should read numerals through an import as the literal view model"
    (fun () ->
      let modules =
        [
          ( "Own",
            "module Own where\n\
             data N : Set where\n\
            \  suc : N → N\n\
            \  zero : N\n\
             {-# BUILTIN NATURAL N #-}\n" );
          ( "Importer",
            "module Importer where\nopen import Own\ntwo : N\ntwo = 2\n" );
        ]
      in
      accepts ~bare:true ~modules
        "open import Agda.Builtin.Equality\n\
         open import Own\n\
         import Importer\n\
         four = 4\n\
         two : Importer.two ≡ suc (suc zero)\n\
         two = refl\n\
         same : four ≡ suc (suc Importer.two)\n\
         same = refl\n")
