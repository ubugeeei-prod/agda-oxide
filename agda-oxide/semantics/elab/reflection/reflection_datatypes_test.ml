let accepts, rejects = Source_cases.(accepts, rejects)
let generating = Metaprograms_sources_test.generating

(* [unquoteDecl data D constructor cs] with the declared type and the
   constructor list given as reflected terms. *)
let datatype ?(name = "D") ?(constructors = "z s") ~parameters ~type_ items =
  Printf.sprintf
    "item : Name → Term → Σ Name (λ _ → Σ Quantity (λ _ → Type))\n\
     item n t = n , quantity-ω , t\n\
     unquoteDecl data %s constructor %s =\n\
    \  bindTC (declareData %s %d (%s)) λ _ →\n\
    \  defineData %s (%s)\n"
    name constructors name parameters type_ name items

let set = "agda-sort (lit 0)"

let arrow domain codomain =
  "pi (vArg (" ^ domain ^ ")) (abs \"\" (" ^ codomain ^ "))"

let naturals =
  datatype ~parameters:0 ~type_:set
    ("item z (def D []) ∷ item s (" ^ arrow "def D []" "def D []" ^ ") ∷ []")

let register it =
  it "should reveal a record head and retain its parameter on reduction"
    (fun () ->
      let source expected =
        {|
module test where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
record Box (n : Nat) : Set where
  field size : Nat
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (inferType (var 0 [])) λ t → bindTC (reduce t) λ where
    (def (quote Box) (arg _ n ∷ [])) → unify h n
    _ → typeError (strErr "unexpected type" ∷ [])
test : Box 3 → Nat
test b = inspect
open import Agda.Builtin.Equality
law : (b : Box 3) → test b ≡ |}
        ^ expected ^ {|
law b = refl
|}
      in
      accepts ~bare:true (source "3");
      rejects ~bare:true (source "4") "!=<");
  it "should recover only the selected record with a function field" (fun () ->
      let source result =
        {|
module test where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool using (false)
open import Agda.Builtin.Sigma using (_,_)
record C : Set where
  constructor wrap
  field n : Nat → Nat
instance
  witness : C
  witness = wrap (λ _ → 3)
query : Term → TC (Agda.Builtin.Sigma.Σ C λ _ → Agda.Builtin.Bool.Bool)
query (meta m []) = bindTC (getInstances m) λ where
  (tm ∷ []) → bindTC (normalise tm) λ norm → bindTC (unquoteTC {A = C} norm) λ c → returnTC (|}
        ^ result
        ^ {| , false)
  _ → typeError (strErr "wrong candidates" ∷ [])
query _ = typeError (strErr "wrong hole" ∷ [])
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (runSpeculative (bindTC (checkType unknown (quoteTerm C)) query)) λ n → unify h (lit (nat (C.n n 0)))
test : Nat
test = inspect
open import Agda.Builtin.Equality
law : test ≡ 3
law = refl
|}
      in
      accepts ~bare:true (source "c");
      rejects ~bare:true
        (source "wrap (λ _ → 4)")
        "a non-data result escaping runSpeculative");
  it "should define a datatype that later clauses match and compute on"
    (fun () ->
      accepts
        (generating ^ naturals
       ^ "plus : D → D → D\n\
          plus z n = n\n\
          plus (s m) n = s (plus m n)\n\
          two : plus (s z) (s z) ≡ s (s z)\n\
          two = refl\n");
      rejects
        (generating ^ naturals ^ "partial : D → D\npartial z = z\n")
        "no clause covers (s _)";
      rejects
        (generating ^ naturals ^ "loop : D → D\nloop n = loop (s n)\n")
        "termination checking failed");
  it "should bind parameters and indices as a written family does" (fun () ->
      let family =
        "pi (vArg (" ^ set ^ ")) (abs \"A\" (" ^ arrow "natT" set ^ "))"
      in
      let vector =
        datatype ~constructors:"nil cons" ~parameters:1 ~type_:family
          "item nil (def D (vArg (var 0 []) ∷ vArg (lit (nat 0)) ∷ [])) ∷\n\
          \   item cons (pi (hArg natT) (abs \"n\"\n\
          \     (pi (vArg (var 1 [])) (abs \"x\"\n\
          \       (pi (vArg (def D (vArg (var 2 []) ∷ vArg (var 1 []) ∷ [])))\n\
          \         (abs \"xs\" (def D (vArg (var 3 []) ∷\n\
          \           vArg (con (quote suc) (vArg (var 2 []) ∷ [])) ∷ \
           [])))))))) ∷ []"
      in
      accepts
        (generating ^ vector
       ^ "head : {A : Set} {n : ℕ} → D A (suc n) → A\n\
          head (cons x _) = x\n\
          first : head (cons 1 (cons 2 nil)) ≡ 1\n\
          first = refl\n");
      rejects
        (generating ^ datatype ~constructors:"c" ~parameters:1 ~type_:set "[]")
        "Cannot shave 1 parameters off type Set");
  it "should check positivity, sorts and targets of the constructors" (fun () ->
      let one target = "item z (" ^ target ^ ") ∷ []" in
      List.iter
        (fun (items, message) ->
          rejects
            (generating
            ^ datatype ~constructors:"z" ~parameters:0 ~type_:set items)
            message)
        [
          ( one (arrow (arrow "def D []" "def D []") "def D []"),
            "not strictly positive" );
          (one (arrow set "def D []"), "does not fit in the universe");
          (one "natT", "a constructor must build D");
        ];
      rejects
        (generating
        ^ datatype ~constructors:"z" ~parameters:1
            ~type_:("pi (vArg (" ^ set ^ ")) (abs \"A\" (" ^ set ^ "))")
            "item z (def D (vArg natT ∷ [])) ∷ []")
        "applied to the declared parameters");
  it "should refuse what the declaration does not define" (fun () ->
      rejects
        (generating ^ "unquoteDecl data D = returnTC tt\n")
        "Unbound name: D";
      rejects
        (generating ^ "unquoteDecl data D =\n  declareData D 0 (" ^ set ^ ")\n")
        "a reflected datatype without constructors: D";
      rejects
        (generating
       ^ "item : Name → Term → Σ Name (λ _ → Σ Quantity (λ _ → Type))\n\
          item n t = n , quantity-ω , t\n\
          unquoteDecl data D constructor z =\n\
         \  bindTC (declareData D 0 (" ^ set
       ^ ")) λ _ →\n\
         \  bindTC (freshName \"v\") λ v → defineData D (item v (def D []) ∷ [])\n"
        )
        "a constructor that unquoteDecl data does not name";
      rejects
        (generating ^ "unquoteDecl data f = defineFun f []\n")
        "Missing declaration for f")
