let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  let interleaved = "interleaved mutual\n" in
  it "should group interleaved clauses at the first clause" (fun () ->
      let signatures = "  f : ℕ → ℕ\n  g : ℕ → ℕ\n" in
      let clauses = "  f zero = 0\n  g m = f m\n" in
      let both = interleaved ^ signatures ^ clauses in
      accepts (both ^ "  f (suc n) = g n\ntest : f 2 ≡ 0\ntest = refl\n");
      rejects (both ^ "  f (suc n) = g (suc n)\n") "termination checking failed";
      rejects
        (interleaved ^ "  f zero = 0\n" ^ signatures)
        "missing type signature";
      rejects
        (interleaved
       ^ "  f : ℕ → ℕ\n\
         \  f zero = 0\n\
         \  g : ℕ → ℕ\n\
         \  g n = n\n\
         \  f (suc n) = g n\n")
        "not in scope: g");
  it "should keep ellipses with their interleaved with-clause" (fun () ->
      let block = interleaved ^ "  f : ℕ → ℕ\n  g : ℕ → ℕ\n  f zero = 0\n" in
      let g = "  g n = n\n" and split = "  f (suc n) with n\n" in
      let cases = "  ... | zero = 0\n  ... | suc k = g k\n" in
      accepts (block ^ g ^ split ^ cases ^ "test : f 3 ≡ 1\ntest = refl\n");
      rejects (block ^ split ^ g ^ cases) "an interleaved clause head";
      rejects (block ^ g ^ split ^ "  ... | zero = 0\n") "incomplete");
  it "should close signatures within the interleaved block" (fun () ->
      rejects (interleaved ^ "  f : ℕ → ℕ\nf x = x\n") "missing definition of f";
      rejects
        (interleaved ^ "  data D : Set\ndata D where\n  c : D\n")
        "missing definition of D";
      rejects
        ("f : ℕ → ℕ\n" ^ interleaved ^ "  f n = n\n")
        "cannot complete an earlier signature");
  it "should assign constructors to declared datatypes before coverage"
    (fun () ->
      let d = interleaved ^ "  data D : Set where\n    a : D\n" in
      accepts
        (d
       ^ "  data E : Set\n\
         \  data _ where\n\
         \    b : D\n\
         \    c : E\n\
         \  f : D → E\n\
         \  f a = c\n\
         \  f b = c\n");
      rejects
        (d ^ "  f : D → ℕ\n  f a = 0\n  data D where\n    b : D\n")
        "incomplete pattern matching";
      rejects (d ^ "  data D where\n    a : D\n") "duplicate constructor";
      rejects
        (d ^ "  data D where\n    bad : (D → D) → D\n")
        "not strictly positive";
      rejects (d ^ "  data _ where\n    b : ℕ\n") "no matching data signature");
  it "should bind interleaved constructors with the header parameters"
    (fun () ->
      let d = interleaved ^ "  data D (A : Set) : Set\n" in
      accepts (d ^ "  data _ where\n    c : A → D A\n");
      accepts (d ^ "  data D B where\n    c : A → D A\n");
      rejects (d ^ "  data D B where\n    c : B → D B\n") "not in scope: B")
