let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should find the macro hole inside a closed tactic alias" (fun () ->
      accepts
        {|
import Agda.Builtin.Reflection as R
import Agda.Builtin.Unit as U
Tactic = R.Term → R.TC U.⊤
Echo = R.Term → Tactic
macro
  echo : Echo
  echo t h = R.unify h t
  named : R.Name → Tactic
  named n h = R.bindTC (R.quoteTC n) (R.unify h)
applied : echo suc 1 ≡ 2
applied = refl
quoted : named suc ≡ quote suc
quoted = refl
|});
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
  it "should preserve the written domain when unfolding a macro result"
    (fun () ->
      let source argument =
        {|
import Agda.Builtin.Reflection as R
import Agda.Builtin.Unit as U
Tactic = R.Term → R.TC U.⊤
Arg = R.Term
macro
  echo : Arg → Tactic
  echo t h = R.unify h t
test : ℕ
test = echo |}
        ^ argument ^ "\n"
      in
      accepts (source "(quoteTerm (suc 1))");
      rejects (source "(suc 1)") "!=<")
