let rejects = Source_cases.rejects

let register it =
  it "should check the target, parameters, and sort after generalization"
    (fun () ->
      rejects
        {|
variable n : ℕ
data Bad (m : ℕ) : ℕ → Set where
  pack : Bad n 0
|}
        "declared parameters";
      rejects {|
variable T : Set
data Small : Set where
  pack : T → Small
|}
        "does not fit in the universe of its datatype";
      rejects
        {|
variable n : ℕ
data Other : ℕ → Set where
data Bad : ℕ → Set where
  pack : Other n
|}
        "a constructor must build Bad, not");
  it "should ensure that a constructor must build its datatype" (fun () ->
      rejects "data D : Set where\n  c : ℕ\n" "a constructor must build D, not";
      rejects "data D : Set where\n  c : D → ℕ\n"
        "a constructor must build D, not";
      rejects "data D : Set where\n  c : D\n  c : D\n" "duplicate constructor c";
      rejects "data D : Set where\n  c = 0\n" "only constructor signatures")
