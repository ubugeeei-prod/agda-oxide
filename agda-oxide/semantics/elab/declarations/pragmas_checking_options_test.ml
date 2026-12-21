let accepts, prelude, rejects = Source_cases.(accepts, prelude, rejects)

let register it =
  it "should erase equality proofs only when their endpoints normalize alike"
    (fun () ->
      let erase = "open import Agda.Builtin.Equality.Erase\n" in
      accepts ~options:"{-# OPTIONS --safe --with-K #-}\n"
        (erase
       ^ "recover : (p : 1 + 1 ≡ 2) → primEraseEquality p ≡ refl\n\
          recover p = refl\n");
      rejects
        (erase
       ^ "stays : (p : 0 ≡ 1) → primEraseEquality p ≡ p\nstays p = refl\n")
        "!=<";
      rejects ~options:"{-# OPTIONS --safe --without-K #-}\n" erase
        "--without-K";
      rejects "primitive primEraseEquality : ℕ → ℕ\n"
        "does not have the type of the primitive");
  it "should respect the equality erasure warning under --without-K" (fun () ->
      let erase =
        "primitive primEraseEquality : ∀ {a} {A : Set a} {x y : A} → x ≡ y → x \
         ≡ y\n"
      in
      let options = "{-# OPTIONS --without-K #-}\n" in
      accepts ~options erase;
      rejects
        ~options:
          "{-# OPTIONS --without-K -Wignore -WWithoutKFlagPrimEraseEquality \
           -Werror #-}\n"
        erase "[WithoutKFlagPrimEraseEquality]";
      rejects
        ~options:
          "{-# OPTIONS --safe --without-K -WnoWithoutKFlagPrimEraseEquality #-}\n"
        erase "[SafeFlagWithoutKFlagPrimEraseEquality]";
      let options =
        "{-# OPTIONS --without-K -WnoWithoutKFlagPrimEraseEquality #-}\n"
      in
      accepts ~options
        (erase
       ^ "recover : (p : 1 + 1 ≡ 2) → primEraseEquality p ≡ refl\n\
          recover p = refl\n");
      rejects ~options
        (erase
       ^ "stays : (x y : ℕ) (p : x ≡ y) → primEraseEquality p ≡ p\n\
          stays x y p = refl\n")
        "!=<";
      rejects ~options "primitive primEraseEquality : ℕ → ℕ\n"
        "does not have the type of the primitive");
  it "should preserve the function eta distinction under data constructors"
    (fun () ->
      rejects
        {|open import Agda.Builtin.Equality.Erase
data Box : Set where
  box : (ℕ → ℕ) → Box
bad : (p : box (λ n → 0 + n) ≡ box (λ m → m)) → primEraseEquality p ≡ refl
bad p = refl
|}
        "!=<");
  it "should reject what --safe forbids even when agx does not implement it"
    (fun () ->
      rejects ~options:"{-# OPTIONS --safe --sized-types #-}\n" ""
        "[SafeFlagPragma] The --safe mode does not allow OPTIONS pragma \
         --sized-types";
      rejects ~options:"{-# OPTIONS --safe --cubical-compatible --with-K #-}\n"
        "" "pragmas --cubical-compatible and --with-K";
      rejects ~options:"{-# OPTIONS --safe --rewriting #-}\n" ""
        "[SafeFlagPragma]";
      rejects
        ~options:
          "{-# OPTIONS --safe --sized-types #-}\n\
           {-# OPTIONS --no-sized-types #-}\n"
        "" "[SafeFlagPragma]";
      rejects ~options:"{-# OPTIONS --without #-}\n" ""
        "[OptionError] Unrecognized option: --without";
      let safe = "{-# OPTIONS --safe #-}\n" in
      rejects ~options:safe
        "{-# TERMINATING #-}\nloop : ℕ → ℕ\nloop n = loop n\n"
        "[SafeFlagTerminating] Cannot use TERMINATING pragma with safe flag.";
      rejects ~options:safe
        "data Unit : Set where\n\
        \  unit : Unit\n\
         {-# COMPILE GHC Unit = data () (()) #-}\n"
        "[PragmaCompiled]";
      accepts ~options:safe
        "data Unit : Set where\n\
        \  unit : Unit\n\
         {-# FOREIGN GHC import Data.Bool #-}\n";
      (* Agda ignores an OPTIONS pragma after the module header. *)
      accepts "{-# OPTIONS --safe #-}\npostulate\n  A : Set\n");
  it "should check imports against the options of the imported module"
    (fun () ->
      let unsafe = ("Unsafe", "module Unsafe where\npostulate\n  A : Set\n") in
      let safe = "{-# OPTIONS --safe #-}\n" in
      rejects ~options:safe ~modules:[ unsafe ] "open import Unsafe\n"
        "[CoInfectiveImport] Importing module Unsafe not using the --safe flag \
         from a module which does.";
      (* A module checked once for one importer keeps its own options for the
         next. *)
      rejects
        ~modules:
          [
            unsafe;
            ( "Safe_user",
              "{-# OPTIONS --safe #-}\n\
               module Safe_user where\n\
               open import Unsafe\n" );
          ]
        "open import Unsafe\nopen import Safe_user\n"
        "Importing module Unsafe not using the --safe flag";
      accepts ~modules:[ unsafe ] "open import Unsafe\nB : Set\nB = A\n";
      let k =
        ( "K",
          "module K where\n\
           open import Agda.Builtin.Equality\n\
           uip : {A : Set} {x : A} (p : x ≡ x) → p ≡ refl\n\
           uip refl = refl\n" )
      in
      rejects ~options:"{-# OPTIONS --without-K #-}\n" ~modules:[ k ]
        "open import K\n" "not using the --without-K flag";
      rejects
        ~modules:
          [ ("Sized", "{-# OPTIONS --sized-types #-}\nmodule Sized where\n") ]
        "open import Sized\n" "[InfectiveImport]");
  (* Conformance with SafeImports in imports.agda (record 0461): checking
     each module's direct imports rejects exactly the programs in which a
     --safe module depends on one without --safe, and the error blames the
     --safe module whose direct import lacks the flag. Pinned Agda 2.8.0
     gives the same answers and the same blamed import. *)
  it "should blame the direct import as the safe import model does" (fun () ->
      let safe = "{-# OPTIONS --safe #-}\n" in
      let leaf = ("Leaf", "module Leaf where\npostulate\n  A : Set\n") in
      let safe_leaf =
        ( "Safe_leaf",
          safe ^ "module Safe_leaf where\ndata U : Set where\n  u : U\n" )
      in
      let middle options target =
        ( "Middle",
          options ^ "module Middle where\nopen import " ^ target ^ " public\n"
        )
      in
      rejects ~options:safe
        ~modules:[ leaf; middle "" "Leaf" ]
        "open import Middle\n"
        "Importing module Middle not using the --safe flag";
      rejects ~options:safe
        ~modules:[ leaf; middle safe "Leaf" ]
        "open import Middle\n" "Importing module Leaf not using the --safe flag";
      accepts ~options:safe
        ~modules:[ safe_leaf; middle safe "Safe_leaf" ]
        "open import Middle\n";
      accepts ~modules:[ leaf; middle "" "Leaf" ] "open import Middle\n";
      accepts
        ~modules:[ safe_leaf; middle safe "Safe_leaf" ]
        "open import Middle\n");
  it "should select projection notation without changing which terms check"
    (fun () ->
      let pack =
        {|record Pack : Set₁ where
  field
    Carrier : Set
    value : Carrier

open Pack
|}
      in
      let body = pack ^ "bad : Pack → Set\nbad p = value p\n" in
      let prefix = "{-# OPTIONS --no-postfix-projections #-}\n" in
      let postfix = "{-# OPTIONS --postfix-projections #-}\n" in
      rejects ~bare:true body "p .Carrier !=< Set";
      rejects ~bare:true ~options:(postfix ^ prefix) body "Carrier p !=< Set";
      rejects ~bare:true ~options:(prefix ^ postfix) body "p .Carrier !=< Set";
      accepts ~bare:true ~options:prefix
        (pack ^ "good : (p : Pack) → p .Carrier\ngood p = value p\n");
      let imported = prefix ^ "module Packed where\n" ^ pack in
      rejects ~bare:true
        ~modules:[ ("Packed", imported) ]
        "open import Packed\nopen Pack\nbad : Pack → Set\nbad p = value p\n"
        "p .Carrier !=< Set");
  let exact =
    "{-# OPTIONS -Wignore --exact-split -WUselessPragma \
     -WInvalidCatchallPragma -Werror #-}\n"
  in
  let mark = "{-# CATCHALL #-}\n" in
  let first = "f : Bool → Bool\nf true = false\n" in
  it "should suppress exact split warnings only on the marked clause" (fun () ->
      accepts ~options:exact (first ^ mark ^ "f _ = true\n");
      rejects ~options:exact (first ^ "f _ = true\n") "CoverageNoExactSplit";
      rejects ~options:exact
        ("f : Bool → Bool → Bool\nf true true = true\n" ^ mark
       ^ "f _ false = false\nf _ _ = true\n")
        "CoverageNoExactSplit");
  it "should flag a redundant catchall after checking the whole clause"
    (fun () ->
      accepts ~options:exact ("f : Bool → Bool\n" ^ mark ^ "f x = x\n");
      rejects ~options:exact
        (first ^ mark ^ "f false = true\n")
        "[UselessPragma] Superfluous CATCHALL pragma");
  it "should diagnose dangling and repeated catchall pragmas" (fun () ->
      rejects ~options:exact
        ("f : Bool → Bool\nf x = x\n" ^ mark)
        "InvalidCatchallPragma";
      rejects ~options:exact
        (first ^ mark ^ mark ^ "f _ = false\n")
        "InvalidCatchallPragma");
  it "should still check the body and coverage of a marked clause" (fun () ->
      rejects (first ^ mark ^ "f _ = zero\n") "!=< Bool";
      rejects
        ("f : Bool → Bool → Bool\nf true true = true\n" ^ mark
       ^ "f _ false = false\n")
        "incomplete pattern matching");
  it "should ensure that options that cannot be honoured are refused" (fun () ->
      rejects ~options:"{-# OPTIONS --type-in-type #-}\n" ""
        "unsupported: option";
      rejects ~options:"{-# OPTIONS --rewriting --confluence-check #-}\n" ""
        "unsupported: option --confluence-check";
      rejects ~options:"{-# OPTIONS --no-load-primitives #-}\n" ""
        "unsupported: option --no-load-primitives";
      (* The prelude selects every retained name explicitly. A later
         import may still raise an undecided fatal warning. *)
      let strict = "{-# OPTIONS -Werror #-}\n" in
      accepts ~options:strict "";
      rejects ~options:strict "import Agda.Builtin.Nat public\n"
        "unsupported: --warning=error, as agx does not decide the warning \
         UselessPublic";
      let exact = "{-# OPTIONS --exact-split -W error #-}\n" in
      accepts ~options:exact "";
      rejects ~options:exact
        "open import Agda.Builtin.Bool renaming (true to false)\n"
        "[ClashesViaRenaming] Name clashes introduced by `renaming': false";
      accepts
        ~options:
          "{-# OPTIONS --warning=noUserWarning -WnoUnreachableClauses #-}\n"
        "");
  it "should make the implicit primitive import optional for each module"
    (fun () ->
      let options = "{-# OPTIONS --no-import-sorts #-}\n" in
      let qualified = "x : Agda.Primitive.Set1\nx = Agda.Primitive.Set\n" in
      accepts ~bare:true qualified;
      rejects ~bare:true ~options qualified "not in scope: Agda.Primitive.Set1";
      rejects ~bare:true ~options "data A : Set where\n" "not in scope: Set";
      rejects ~bare:true ~options "data A : Set₁ where\n" "not in scope: Set₁";
      rejects ~bare:true
        ~options:"{-# OPTIONS --cubical --no-import-sorts #-}\n"
        "postulate\n  A : SSet₁\n" "not in scope: SSet₁";
      accepts ~bare:true
        ~options:(options ^ "{-# OPTIONS --import-sorts #-}\n")
        "data A : Set where\n";
      accepts ~bare:true ~options
        ~modules:[ ("Ordinary", "module Ordinary where\ndata A : Set where\n") ]
        "open import Ordinary\na : A → A\na x = x\n");
  it "should resolve universe suffixes through the spelling in scope" (fun () ->
      let options = "{-# OPTIONS --no-import-sorts #-}\n" in
      accepts ~bare:true ~options
        {|open import Agda.Primitive as P renaming (Set to Type)
data Set : Type where
  a : Set

x : Type₁
x = Type0

y : P.Set2
y = Type1

w : P.Setω2
w = P.Setω₁
|};
      accepts ~bare:true ~options
        "open import Agda.Primitive renaming (Set to _X_X_)\n\
         x : _X_X₁_\n\
         x = _X_X_\n";
      accepts ~bare:true "pass : (Set₁ : Set) → Set\npass Set₁ = Set₁\n";
      rejects ~bare:true ~options
        "open import Agda.Primitive renaming (Set to Type)\n\
         data Type₁ : Type where\n"
        "duplicate definition of Type₁";
      rejects ~bare:true ~options
        {|open import Agda.Primitive using () renaming (Set to U)
data Set₁ : U where
open import Agda.Primitive using (Set)
postulate
  A : Set₁
|}
        "ambiguous name: Set₁");
  it "should allow fixed universe suffixes but reject explicit level arguments"
    (fun () ->
      let options = "{-# OPTIONS --no-universe-polymorphism #-}\n" in
      let levels = "open import Agda.Primitive using (Level; lzero)\n" in
      accepts ~bare:true ~options
        (levels
       ^ {|data High : Set₁ where
  high : High

fixed : Set₁
fixed = Set

sameLevel : Level → Level
sameLevel l = l
|}
        );
      rejects ~bare:true ~options
        (levels ^ "postulate\n  Bad : Set lzero\n")
        "Universe polymorphism is disabled";
      rejects ~bare:true ~options
        ("open import Agda.Primitive using (lsuc; lzero) renaming (Set to Type)\n"
       ^ "bad : Set₁\nbad = Type lzero\n")
        "Universe polymorphism is disabled";
      accepts ~bare:true
        ~options:(options ^ "{-# OPTIONS --universe-polymorphism #-}\n")
        (levels ^ "postulate\n  Good : Set lzero\n"));
  it "should apply universe polymorphism options to each module" (fun () ->
      let options = "{-# OPTIONS --safe --no-universe-polymorphism #-}\n" in
      let modules =
        [
          ( "Fixed",
            options
            ^ "module Fixed where\nopen import Agda.Builtin.Nat public\n" );
          ("Default", "{-# OPTIONS --safe #-}\nmodule Default where\n");
        ]
      in
      accepts ~bare:true ~options ~modules "open import Fixed\nn : Nat\nn = 0\n";
      rejects ~bare:true ~options ~modules "open import Default\n"
        "not using the --no-universe-polymorphism flag";
      accepts ~bare:true ~modules
        "open import Fixed\n\
         open import Agda.Primitive using (lzero)\n\
         postulate\n\
        \  Good : Set lzero\n");
  it "should put Level in its own universe when requested" (fun () ->
      let options = "{-# OPTIONS --safe --level-universe #-}\n" in
      let primitive = "open import Agda.Primitive\n" in
      accepts ~options
        (primitive
       ^ {|
LevelType : LevelUniv
LevelType = Level

twice : Level → Level
twice n = n ⊔ n

Family : Setω
Family = Level → Set

identity : ∀ {a} {A : Set a} → A → A
identity x = x

identity-check : identity 2 ≡ 2
identity-check = refl
|}
        );
      rejects ~options
        (primitive ^ "toLevel : ℕ → Level\ntoLevel _ = lzero\n")
        "funSort Set LevelUniv is not a valid sort";
      rejects ~options
        (primitive ^ "data Empty : LevelUniv where\n")
        "LevelUniv does not admit data or record definitions";
      rejects ~options
        (primitive ^ "record Empty : LevelUniv where\n")
        "LevelUniv does not admit data or record definitions");
  it "should use the importing module's level universe mode" (fun () ->
      let options = "{-# OPTIONS --safe --level-universe #-}\n" in
      let modules =
        [
          ( "Dedicated",
            options
            ^ "module Dedicated where\n\
               open import Agda.Primitive\n\
               U : Set₁\n\
               U = LevelUniv\n" );
          ("Ordinary", "{-# OPTIONS --safe #-}\nmodule Ordinary where\n");
        ]
      in
      accepts ~modules
        "open import Agda.Primitive\n\
         open import Dedicated\n\
         L : U\n\
         L = Level\n\
         Plain : Set\n\
         Plain = L\n";
      accepts ~options ~modules
        "open import Agda.Primitive\nopen import Dedicated\nL : U\nL = Level\n";
      rejects ~options ~modules "open import Ordinary\n"
        "not using the --level-universe flag");
  it "should assume a TERMINATING group terminates and still reduce it"
    (fun () ->
      let half =
        "{-# TERMINATING #-}\n\
         half : ℕ → ℕ\n\
         half zero = zero\n\
         half (suc zero) = zero\n\
         half (suc (suc n)) = suc (half (n + 0))\n"
      in
      accepts (half ^ "check : half 6 ≡ 3\ncheck = refl\n");
      rejects (half ^ "bad : half 6 ≡ 2\nbad = refl\n") "!=<";
      accepts "{-# TERMINATING #-}\nloop : ℕ → ℕ\nloop n = loop n\n";
      (* A forward-declared mutual group needs the pragma only once. *)
      accepts
        "{-# TERMINATING #-}\n\
         f : ℕ → ℕ\n\
         g : ℕ → ℕ\n\
         f n = g (n + 0)\n\
         g n = f (n + 0)\n";
      rejects "f : ℕ → ℕ\nf n = f (n + 0)\n" "termination checking failed");
  it "should ensure that pragmas that weaken checking are refused" (fun () ->
      rejects
        "{-# NO_POSITIVITY_CHECK #-}\n\
         data Bad : Set where\n\
        \  bad : (Bad → ℕ) → Bad\n"
        "unsupported: pragma NO_POSITIVITY_CHECK";
      rejects "postulate x : ℕ\n{-# REWRITE x #-}\n" "[NeedOptionRewriting]";
      (* Pragmas for code generation do not affect checking. *)
      accepts
        "id : ℕ → ℕ\nid n = n\n{-# INLINE id #-}\n{-# COMPILE GHC id = id #-}\n");
  it "should warn and seal the obsolete termination pragma" (fun () ->
      let mark = "{-# NO_TERMINATION_CHECK #-}\nheld : ℕ → ℕ\n" in
      let valid = mark ^ "held n = zero\n" in
      let warning = "[PragmaNoTerminationCheck]" in
      accepts (mark ^ "held n = held n\n");
      rejects (valid ^ "bad : held 0 ≡ 0\nbad = refl\n") "!=<";
      rejects (mark ^ "held n = true\n") "Bool !=< Nat";
      rejects (mark ^ "held n = _\n") "unsolved";
      rejects (mark ^ "held zero = zero\n") "incomplete pattern matching";
      rejects ~options:"{-# OPTIONS --safe #-}\n" valid warning;
      rejects ~options:"{-# OPTIONS -Werror #-}\n" valid warning;
      accepts ~options:"{-# OPTIONS -Werror -WnoPragmaNoTerminationCheck #-}\n"
        valid);
  it "should keep a NON_TERMINATING function stuck during checking" (fun () ->
      let held = "held : ℕ → ℕ\nheld n = zero\n" in
      let marked = "{-# NON_TERMINATING #-}\n" ^ held in
      let proof = "bad : held 0 ≡ 0\nbad = refl\n" in
      accepts (held ^ proof);
      accepts (marked ^ "same : held 0 ≡ held 0\nsame = refl\n");
      rejects (marked ^ proof) "!=<";
      rejects
        (marked ^ "opaque\n  unfolding held\n  bad : held 0 ≡ 0\n  bad = refl\n")
        "!=<";
      let modules = [ ("Held", "module Held where\n" ^ prelude ^ marked) ] in
      rejects ~modules ("open import Held using (held)\n" ^ proof) "!=<");
  it "should keep nested with-functions of a NON_TERMINATING owner sealed"
    (fun () ->
      let mark = "{-# NON_TERMINATING #-}\n" in
      let body = "held : ℕ → ℕ\nheld n with n\n... | x with x\n... | y = " in
      let proof = "bad : held 0 ≡ 0\nbad = refl\n" in
      accepts (body ^ "zero\n" ^ proof);
      rejects (mark ^ body ^ "zero\n" ^ proof) "!=<";
      accepts (mark ^ body ^ "held (suc y)\n");
      rejects (body ^ "held (suc y)\n") "termination checking failed";
      rejects (mark ^ body ^ "true\n") "Bool !=< Nat";
      rejects (mark ^ body ^ "_\n") "unsolved";
      rejects ~options:"{-# OPTIONS --safe #-}\n"
        (mark ^ body ^ "zero\n")
        "[SafeFlagNonTerminating]");
  it "should seal mutually recursive helpers of a NON_TERMINATING owner"
    (fun () ->
      let mark = "{-# NON_TERMINATING #-}\n" in
      let group body =
        {|
held : ℕ → ℕ
held n = aux n
  where
    aux : ℕ → ℕ
    other : ℕ → ℕ
    aux x = other (suc x)
    other x = |}
        ^ body ^ "\n"
      in
      let loop = group "aux x" in
      accepts (mark ^ loop);
      rejects loop "termination checking failed";
      rejects (mark ^ group "true") "Bool !=< Nat";
      rejects (mark ^ group "_") "unsolved";
      rejects
        (mark ^ loop ^ "spin : ℕ → ℕ\nspin n = spin n\n")
        "termination checking failed for spin";
      let inferred =
        mark ^ "held : ℕ → ℕ\nheld n = aux\n  where\n    aux = n\n"
      in
      accepts inferred;
      rejects (inferred ^ "bad : held 0 ≡ 0\nbad = refl\n") "!=<";
      let named =
        mark
        ^ {|
held : ℕ → ℕ
held n = aux
  module Local where
    aux : ℕ
    aux = n
|}
      in
      accepts named;
      rejects (named ^ "bad : Local.aux 0 ≡ 0\nbad = refl\n") "!=<");
  it "should confine NON_TERMINATING to the marked signature" (fun () ->
      let mark = "{-# NON_TERMINATING #-}\n" in
      let loop = "spin : ℕ → ℕ\nspin n = spin n\n" in
      accepts (mark ^ loop);
      rejects loop "termination checking failed";
      rejects
        (mark ^ "held : ℕ → ℕ\nheld n = zero\n" ^ loop)
        "termination checking failed for spin";
      rejects (mark ^ "held : ℕ → ℕ\nheld n = true\n") "Bool !=< Nat";
      rejects
        (mark ^ "held : ℕ → ℕ\nheld zero = zero\n")
        "incomplete pattern matching";
      rejects (mark ^ "held : ℕ → ℕ\nheld n = _\n") "unsolved";
      accepts
        (mark
       ^ "held : ℕ → ℕ\nheld n = aux\n  where\n    aux : ℕ\n    aux = n\n");
      rejects
        (mark ^ "data Bad : Set where\n")
        "unsupported: pragma NON_TERMINATING");
  it "should seal all names on a NON_TERMINATING signature together" (fun () ->
      let mark = "{-# NON_TERMINATING #-}\n" in
      let signature = "f g : ℕ → ℕ\n" in
      let loop = signature ^ "f n = g n\ng n = f n\n" in
      let marked = mark ^ signature in
      accepts (mark ^ loop);
      accepts (marked ^ "g n = f n\nf n = g n\n");
      rejects loop "termination checking failed";
      rejects ~options:"{-# OPTIONS --safe #-}\n" (mark ^ loop)
        "[SafeFlagNonTerminating]";
      rejects (marked ^ "f n = g n\n") "missing definition of g";
      rejects (marked ^ "f n = g n\ng n = true\n") "Bool !=< Nat";
      rejects
        (marked ^ "f n = g n\ng zero = zero\n")
        "incomplete pattern matching";
      rejects (marked ^ "f n = g n\ng n = _\n") "unsolved";
      rejects
        (mark ^ loop ^ "later : ℕ → ℕ\nlater n = later n\n")
        "termination checking failed for later";
      accepts
        (marked ^ "f n = g n\ng n = aux\n  where\n    aux : ℕ\n    aux = n\n");
      rejects
        ("mutual\n  " ^ mark ^ "  f g : ℕ → ℕ\n  f n = g n\n  g n = f n\n")
        "unsupported: pragma NON_TERMINATING";
      let held = signature ^ "f n = zero\ng n = zero\n" in
      let proof name = "bad : " ^ name ^ " 0 ≡ 0\nbad = refl\n" in
      accepts (held ^ proof "g");
      accepts (mark ^ held ^ "same : g 0 ≡ g 0\nsame = refl\n");
      rejects (mark ^ held ^ proof "f") "!=<";
      rejects (mark ^ held ^ proof "g") "!=<";
      rejects (mark ^ held ^ "bad : f 0 ≡ g 0\nbad = refl\n") "!=<";
      let modules =
        [ ("Held", "module Held where\n" ^ prelude ^ mark ^ held) ]
      in
      rejects ~modules ("open import Held using (g)\n" ^ proof "g") "!=<");
  it "should seal adjacent signatures in an implicit mutual group" (fun () ->
      let mark = "{-# NON_TERMINATING #-}\n" in
      let signatures = "f g : ℕ → ℕ\nh : ℕ\n" in
      let group = signatures ^ "f n = g n\nh = zero\ng n = f n\n" in
      accepts (mark ^ group);
      rejects group "termination checking failed";
      rejects (mark ^ group ^ "bad : h ≡ zero\nbad = refl\n") "!=<";
      rejects
        (mark ^ group ^ "later : ℕ\nlater = later\n")
        "termination checking failed for later";
      rejects
        (mark ^ signatures ^ "f n = g n\nh = true\ng n = f n\n")
        "Bool !=< Nat";
      rejects
        (mark ^ signatures ^ "f n = g n\ng n = f n\n")
        "missing definition of h";
      rejects (mark ^ signatures ^ "f n = g n\nh = _\ng n = f n\n") "unsolved";
      rejects ~options:"{-# OPTIONS --safe #-}\n" (mark ^ group)
        "[SafeFlagNonTerminating]");
  it
    "should use projection eligibility from the defining module during lossy \
     comparison" (fun () ->
      let tags ?(pragma = "") flags =
        [
          ( "Tags",
            "{-# OPTIONS --safe " ^ flags ^ " #-}\n"
            ^ {|module Tags where
open import Agda.Builtin.Nat
data Tag (A : Set) : Set where
  c d : Nat → Tag A
value : {A : Set} → Tag A → Nat
value (c n) = n
value (d n) = n
|}
            ^ pragma );
        ]
      in
      let check =
        {|module Test where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Tags
test : value {Nat} (c 5) ≡ value {Nat} _
test = refl
|}
      in
      let options = "{-# OPTIONS --safe --lossy-unification #-}\n" in
      accepts ~bare:true ~options ~modules:(tags "--no-projection-like") check;
      accepts ~bare:true ~options
        ~modules:(tags ~pragma:"{-# NOT_PROJECTION_LIKE value #-}\n" "")
        check;
      rejects ~bare:true ~modules:(tags "")
        ~options:
          "{-# OPTIONS --safe --lossy-unification --no-projection-like #-}\n"
        check "unsolved");
  it "should retain the principal argument of a copied projection" (fun () ->
      let options = "{-# OPTIONS --safe --lossy-unification #-}\n" in
      let source ?(pragma = "") copy name =
        {|open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data Tag (A : Set) : Set where
  c d : Nat → Tag A
module M (A : Set) where
  value : Tag A → Nat
  value (c n) = n
  value (d n) = n
|}
        ^ pragma ^ copy ^ "\ntest : " ^ name ^ " (c 5) ≡ " ^ name
        ^ " _\ntest = refl\n"
      in
      let copy = "module N = M Nat" in
      rejects ~bare:true ~options (source copy "N.value") "unsolved";
      rejects ~bare:true ~options
        (source "module N (X : Set) = M X" "N.value Nat")
        "unsolved";
      accepts ~bare:true ~options
        (source ~pragma:"  {-# NOT_PROJECTION_LIKE value #-}\n" copy "N.value");
      accepts ~bare:true ~options
        (source "value' : Tag Nat → Nat\nvalue' = M.value Nat" "value'"));
  it "should mark a function as never projection-like" (fun () ->
      let header =
        "module test where\n\
         open import Agda.Builtin.Nat\n\
         open import Agda.Builtin.Bool\n"
      in
      let fatal body fragment =
        rejects ~bare:true ~options:"{-# OPTIONS --warning=error #-}\n"
          (header ^ body) fragment
      in
      let get =
        "record P (n : Nat) : Set where\n\
        \  field the-bool : Bool\n\
         get : (n : Nat) ⦃ p : P n ⦄ → Bool\n\
         get _ ⦃ p ⦄ = P.the-bool p\n"
      in
      accepts ~bare:true (header ^ get ^ "{-# NOT_PROJECTION_LIKE get #-}\n");
      fatal
        ("{-# NOT_PROJECTION_LIKE get #-}\n" ^ get)
        "[NotInScope] Not in scope: get";
      fatal "postulate A : Set\n{-# NOT_PROJECTION_LIKE A #-}\n"
        "[UselessPragma] NOT_PROJECTION_LIKE directive only applies to \
         functions";
      fatal "{-# NOT_PROJECTION_LIKE zero #-}\n"
        "[PragmaExpectsUnambiguousProjectionOrFunction] Target of \
         NOT_PROJECTION_LIKE pragma should be a function or projection";
      fatal "f : Nat → Nat\nf n = n\n  where\n  {-# NOT_PROJECTION_LIKE n #-}\n"
        "[PragmaExpectsUnambiguousProjectionOrFunction]";
      rejects ~bare:true
        (header ^ get ^ "{-# NOT_PROJECTION_LIKE P.the-bool #-}\n")
        "unsupported: NOT_PROJECTION_LIKE for P.the-bool";
      rejects ~bare:true
        (header ^ get ^ "open P\n{-# NOT_PROJECTION_LIKE the-bool #-}\n")
        "unsupported: NOT_PROJECTION_LIKE for a record projection";
      (* A copy of the function is not projection-like either. *)
      accepts ~bare:true
        (header
       ^ "module M (n : Nat) where\n\
         \  f : Nat\n\
         \  f = n\n\
         \  {-# NOT_PROJECTION_LIKE f #-}\n\
          module N = M 0\n"))
