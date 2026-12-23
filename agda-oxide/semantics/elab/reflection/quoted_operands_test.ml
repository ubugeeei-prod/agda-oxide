let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "quoted operands" @@ fun it ->
  it "should quote operands of checked and inferred mixfix macros" (fun () ->
      let source =
        {|import Agda.Builtin.Reflection as R
import Agda.Builtin.Unit as U
module Echo where
  macro
    _≈:_ : R.Term → ℕ → R.Term → R.TC U.⊤
    t ≈: k = R.unify t
    _:+_ : ℕ → R.Name → R.Term → R.TC U.⊤
    k :+ n = λ h → R.bindTC (R.quoteTC n) (R.unify h)

open Echo using (_≈:_; _:+_)
|}
      in
      accepts
        (source
       ^ {|x : ℕ
x = 1 ≈: 0
proof : x ≡ 1
proof = refl
inferred = suc 1 ≈: 0
inferred-proof : inferred ≡ 2
inferred-proof = refl
qualified : ℕ
qualified = suc 2 Echo.≈: 0
qualified-proof : qualified ≡ 3
qualified-proof = refl
named : (1 :+ suc) ≡ quote suc
named = refl
local : (ℕ → ℕ → ℕ) → ℕ
local _≈:_ = 1 ≈: 2
shadow-proof : local (λ _ n → n) ≡ 2
shadow-proof = refl
|}
        );
      rejects (source ^ "bad : ℕ\nbad = U.tt ≈: 0\n") "Nat !=< ⊤";
      rejects (source ^ "bad : ℕ\nbad = 1 ≈: U.tt\n") "⊤ !=< Nat";
      rejects
        (source ^ "bad : R.Name\nbad = 1 :+ (suc 0)\n")
        "quote needs a defined name";
      rejects (source ^ "bad : (1 ≈: 0) ≡ 2\nbad = refl\n") "!=<");
  it "should give a macro's hidden arguments by position or by name" (fun () ->
      let macros =
        Metaprograms_sources_test.operations
        ^ "open import Agda.Builtin.Equality\n\
           macro\n\
          \  hid : {n : ℕ} → Term → TC ⊤\n\
          \  hid {n} hole = unify hole (lit (nat n))\n\
          \  add : {n : ℕ} → Term → Term → TC ⊤\n\
          \  add {n} t hole = unify hole (def (quote _+_) (vArg′ (lit (nat n)) \
           ∷ vArg′ t ∷ []))\n\
          \  named : Name → Term → TC ⊤\n\
          \  named n hole = unify hole (lit (name n))\n"
      in
      accepts
        (macros
       ^ "h : hid {n = 3} ≡ 3\n\
          h = refl\n\
          a : add {n = 2} 4 ≡ 6\n\
          a = refl\n\
          b : add {2} 4 ≡ 6\n\
          b = refl\n");
      (* A name that fits no binder ends the macro's arguments. *)
      rejects (macros ^ "h : hid {k = 3} ≡ 3\nh = refl\n") "is not a function";
      rejects
        (macros ^ "a : add {n = 2} {3} 4 ≡ 6\na = refl\n")
        "Term → Term → TC lzero ⊤ !=< Term → TC lzero ⊤";
      (* A skipped hidden binder leaves its value unsolved for the tactic. *)
      rejects
        (macros ^ "a : add 4 ≡ 4\na = refl\n")
        "unsupported: a metaprogram that waits for a metavariable";
      rejects
        (macros ^ "q : named (suc zero) ≡ quote suc\nq = refl\n")
        "quote needs a defined name")
