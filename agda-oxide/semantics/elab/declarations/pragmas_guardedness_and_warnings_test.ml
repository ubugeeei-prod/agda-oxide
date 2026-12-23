let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should resolve GHC postulate bindings and seal nonterminating definitions"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source target =
        Printf.sprintf
          {|open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
postulate output : Nat → Nat
{-# COMPILE GHC %s = id #-}
{-# NON_TERMINATING #-}
loop : Nat → Nat
loop n = output (loop n)
|}
          target
      in
      let program = source "output" in
      accepts ~bare:true ~options program;
      rejects ~bare:true ~options (source "missing") "NotInScope";
      rejects ~bare:true ~options
        (program ^ "{-# NON_TERMINATING #-}\n")
        "InvalidTerminationCheckPragma";
      rejects ~bare:true ~options
        (program ^ "proof : loop zero ≡ output (loop zero)\nproof = refl\n")
        "!=<");
  it "should warn as Agda about an ETA pragma that does not apply" (fun () ->
      (* Each is accepted with a warning, which --warning=error makes fatal. *)
      let warns source warning =
        accepts ~bare:true source;
        rejects ~bare:true ~options:"{-# OPTIONS --warning=error #-}\n" source
          warning
      in
      let no_record = "[UselessPragma] ETA pragma is only applicable" in
      warns "data D : Set where\n{-# ETA D #-}\n" no_record;
      warns "postulate A : Set\n{-# ETA A #-}\n" no_record;
      (* Record directives leave --warning=error undecided. *)
      accepts ~bare:true
        "record R : Set where\n  inductive\n  field x : R\n{-# ETA R #-}\n";
      warns "data D : Set where\n  c : D\n{-# ETA c #-}\n"
        "[PragmaExpectsDefinedSymbol] Target of ETA pragma";
      warns "{-# ETA Nope #-}\n" "[NotInScope] Not in scope: Nope";
      (* A coinductive record gets eta without a warning, unless it was
         declared without eta. *)
      let stream eta =
        "record S : Set where\n  coinductive" ^ eta
        ^ "\n  field s : S\n{-# ETA S #-}\n"
      in
      accepts ~bare:true ~options:"{-# OPTIONS --guardedness #-}\n" (stream "");
      (* Without eta, [eta_conflicting_pragma] in the rejected fixtures
         fails as in Agda. *)
      accepts ~bare:true ~options:"{-# OPTIONS --guardedness #-}\n"
        (stream "; no-eta-equality"));
  it "should warn as Agda about an overlap pragma without an instance"
    (fun () ->
      let warns source warning =
        accepts ~bare:true source;
        rejects ~bare:true ~options:"{-# OPTIONS --warning=error #-}\n" source
          warning
      in
      warns "{-# OVERLAPPABLE nothing #-}\n"
        "[NotInScope] Not in scope: nothing";
      warns "data D : Set where\n  c : D\n{-# OVERLAPPING c #-}\n"
        "[UselessPragma] OVERLAPPING pragma can only be applied to instances");
  it "should ensure that malformed and unknown pragmas are errors" (fun () ->
      rejects "{-# BUILTIN FROBNICATE ℕ #-}\n" "unsupported: builtin FROBNICATE";
      rejects "{-# FROBNICATE #-}\n" "unsupported: pragma FROBNICATE";
      rejects "{-# #-}\n" "empty pragma");
  let guarded = "{-# OPTIONS --guardedness #-}\n" in
  let musical =
    "open import Agda.Builtin.Coinduction\n\
     data Coℕ : Set where\n\
    \  z : Coℕ\n\
    \  s : ∞ Coℕ → Coℕ\n"
  in
  it "should bind the musical builtins only to postulates, INFINITY first"
    (fun () ->
      (* Agda 2.8.0 reports "No binding for builtin thing INFINITY" and "The
         argument to BUILTIN INFINITY must be a postulated name". *)
      rejects ~bare:true
        "postulate\n\
        \  ∞ : ∀ {a} (A : Set a) → Set a\n\
        \  ♯_ : ∀ {a} {A : Set a} → A → ∞ A\n\
         {-# BUILTIN SHARP ♯_ #-}\n"
        "the builtin INFINITY must be bound before SHARP";
      rejects ~bare:true
        "data ∞ {a} (A : Set a) : Set a where\n{-# BUILTIN INFINITY ∞ #-}\n"
        "the builtin INFINITY must be a postulate");
  it "should ensure that ♯ suspends its argument and ♭ forces it" (fun () ->
      accepts ~options:guarded
        (musical
       ^ {|
inf : Coℕ
inf = s (♯ inf)
pred : Coℕ → Coℕ
pred z = z
pred (s n) = ♭ n
forced : ∀ {A : Set} (x : A) → ♭ (♯ x) ≡ x
forced x = refl
unfolded : pred inf ≡ inf
unfolded = refl
|}
        );
      (* Each ♯ is a fresh suspension, and none can be matched on. *)
      rejects ~options:guarded
        (musical ^ "p : s (♯ z) ≡ s (♯ z)\np = refl\n")
        "!=";
      rejects ~options:guarded
        (musical ^ "f : ∞ Coℕ → Coℕ\nf (♯ x) = x\n")
        "only a constructor can be applied to arguments in a pattern";
      rejects ~options:guarded
        (musical ^ "f : Coℕ\nf = ♭ (♯ f)\n")
        "termination checking failed for f";
      rejects ~options:guarded
        (musical ^ "id : Coℕ → Coℕ\nid n = n\nf : Coℕ\nf = s (♯ id f)\n")
        "termination checking failed for f");
  it "should check corecursion as the productivity model" (fun () ->
      (* [Productivity] in termination.agda (decision 0494). Pinned Agda
         2.8.0 gives the same four answers. *)
      let stream =
        "open import Agda.Builtin.Coinduction\n\
         data Stream : Set where\n\
        \  cons : ℕ → ∞ Stream → Stream\n\
         tail : Stream → Stream\n\
         tail (cons _ xs) = ♭ xs\n\
         map : (ℕ → ℕ) → Stream → Stream\n\
         map f (cons x xs) = cons (f x) (♯ map f (♭ xs))\n"
      in
      (* A call under a constructor is guarded. *)
      accepts ~options:guarded
        (stream ^ "from : ℕ → Stream\nfrom n = cons n (♯ from (suc n))\n");
      (* Under a destructor the equation has many solutions in the model. *)
      rejects ~options:guarded
        (stream ^ "bad : Stream\nbad = cons 0 (♯ tail bad)\n")
        "termination checking failed for bad";
      (* Guarded in the model, but the call is an argument of map, which the
         syntactic check does not look through. *)
      rejects ~options:guarded
        (stream ^ "nats : Stream\nnats = cons 0 (♯ map suc nats)\n")
        "termination checking failed for nats";
      (* ♯ (♭ t) is a fresh suspension, not t. *)
      rejects ~options:guarded
        (stream
       ^ "back : (t : ∞ Stream) → _≡_ {A = ∞ Stream} (♯ (♭ t)) t\n\
          back t = refl\n")
        "!=");
  it "should refuse each pragma that --safe forbids with Agda's error"
    (fun () ->
      List.iter
        (fun (pragma, message) ->
          rejects ~options:"{-# OPTIONS --safe #-}\n"
            ("data X : Set where\n{-# " ^ pragma ^ " #-}\nf : X → X\nf x = x\n")
            message)
        [
          ( "COMPILE GHC X = data X",
            "[PragmaCompiled] COMPILE pragma not allowed" );
          ("ETA X", "[SafeFlagEta] Cannot use ETA pragma");
          ("INJECTIVE X", "[SafeFlagInjective] Cannot use INJECTIVE pragma");
          ("NON_COVERING", "[SafeFlagNoCoverageCheck] Cannot use NON_COVERING");
          ( "NO_POSITIVITY_CHECK",
            "[SafeFlagNoPositivityCheck] Cannot use NO_POSITIVITY_CHECK" );
          ( "NO_UNIVERSE_CHECK",
            "[SafeFlagNoUniverseCheck] Cannot use NO_UNIVERSE_CHECK" );
          ( "NON_TERMINATING",
            "[SafeFlagNonTerminating] Cannot use NON_TERMINATING" );
          ("POLARITY X", "[SafeFlagPolarity] Cannot use POLARITY pragma");
          ("TERMINATING", "[SafeFlagTerminating] Cannot use TERMINATING pragma");
        ])
