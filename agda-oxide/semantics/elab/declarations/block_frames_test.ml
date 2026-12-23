let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should ensure that fixities apply to the whole block" (fun () ->
      accepts
        {|
a : ℕ
a = 1 ⊕ 2 ⊕ 3
  where
  infixl 6 _⊕_
  _⊕_ : ℕ → ℕ → ℕ
  m ⊕ n = m + n
six : a ≡ 6
six = refl
|};
      accepts
        {|
module M where
  infixr 5 _∙_
  _∙_ : ℕ → ℕ → ℕ
  m ∙ n = m + n
open M
b : 1 ∙ 2 ∙ 3 ≡ 6
b = refl
|});
  it "should ensure that a name takes one fixity in its block" (fun () ->
      let operator = "_⊕_ : ℕ → ℕ → ℕ\nm ⊕ n = m\n" in
      let conflict = "multiple fixity or syntax declarations for _⊕_" in
      rejects (operator ^ "infixl 5 _⊕_\ninfixr 6 _⊕_\n") conflict;
      rejects (operator ^ "infixl 5 _⊕_\ninfixl 5 _⊕_\n") conflict;
      (* Nested blocks of the same level count, and so does an undeclared
         name. *)
      rejects (operator ^ "infixl 5 _⊕_\nprivate\n  infixl 6 _⊕_\n") conflict;
      rejects "infixl 5 _⊕_\ninfixl 6 _⊕_\n" conflict;
      (* One declaration may list a name twice, and a module is another
         block. *)
      accepts (operator ^ "infixl 5 _⊕_ _⊕_\n");
      accepts
        (operator
       ^ "infixl 5 _⊕_\nmodule M where\n  infixr 6 _⊕_\n  x : ℕ\n  x = 0\n"));
  it "should ensure that syntax waits for its target in the same block"
    (fun () ->
      let notation = "syntax twice n = ⟪ n ⟫\n" in
      let signature = "twice : ℕ → ℕ\n" in
      let body = "twice n = n + n\n" in
      let use = "four : ⟪ 2 ⟫ ≡ 4\nfour = refl\n" in
      accepts (signature ^ notation ^ body ^ use);
      accepts (notation ^ signature ^ body ^ use);
      accepts ("private\n  " ^ notation ^ signature ^ body ^ use);
      rejects notation "not in scope: twice")
