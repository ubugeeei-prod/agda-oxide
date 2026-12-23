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
