let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should make the parent's final parameter the instance under a submodule"
    (fun () ->
      let nested = {|  module Deep (m : ℕ) where
    y : ℕ
    y = m
|} in
      let instantiate = "module Inst = Parent {{...}}\n" in
      rejects
        ("module Parent where\n" ^ nested ^ instantiate)
        "the module is not parameterized";
      let parent = "module Parent (n : ℕ) where\n" ^ nested in
      let instance = "instance\n  two : ℕ\n  two = 2\n" in
      let applied = parent ^ instantiate ^ instance in
      accepts (applied ^ "inner : Inst.Deep.y 7 ≡ 7\ninner = refl\n");
      rejects (applied ^ "wrong : Inst.Deep.y 7 ≡ 2\nwrong = refl\n") "!=<";
      accepts
        (parent ^ "    x : ℕ\n    x = n\n" ^ instantiate ^ instance
       ^ "outer : Inst.Deep.x 7 ≡ 2\nouter = refl\n");
      accepts
        (parent ^ "module Applied = Parent 2\nmodule Deep = Applied.Deep 7\n"
       ^ "law : Deep.y ≡ 7\nlaw = refl\n"));
  it "should copy syntax through instance application" (fun () ->
      let declarations =
        {|
module M (n : ℕ) where
  plus : ℕ → ℕ
  plus m = n + m
  syntax plus m = ⟪ m ⟫
module N = M {{...}}
|}
      in
      let use = "test : N.⟪ 3 ⟫ ≡ 5\ntest = refl\n" in
      rejects (declarations ^ use) "No instance of type";
      accepts (declarations ^ "instance\n  two : ℕ\n  two = 2\n" ^ use))
