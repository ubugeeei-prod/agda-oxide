let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "quoted variables" @@ fun it ->
  it "should number the variables of a clause as Agda does" (fun () ->
      (* Agda 2.8.0 accepts the same equations: the argument that the
         pattern [zero] takes apart is no variable of the clause. *)
      accepts
        "open import Agda.Builtin.Reflection\n\
         h : ℕ → ℕ → Term\n\
         h y zero = quoteTerm y\n\
         h y (suc n) = quoteTerm y\n\
         ok : h 0 0 ≡ var 0 []\n\
         ok = refl\n\
         ok2 : h 0 1 ≡ var 1 []\n\
         ok2 = refl\n");
  it "should quote a field alias at its original clause index" (fun () ->
      let source =
        {|
open import Agda.Builtin.Reflection using (Term; unknown; var)

data Less (n m : ℕ) : Set where
  diff : ∀ k (eq : m ≡ suc k + n) → Less n m

proof : ∀ {n} → Less n 1 → Term
proof {zero} _ = unknown
proof {suc n} (diff k eq) = quoteTerm eq

check : ∀ n k (e : 1 ≡ suc k + suc n) → proof {suc n} (diff k e) ≡ var |}
      in
      accepts (source ^ "0 []\ncheck n k e = refl\n");
      rejects (source ^ "1 []\ncheck n k e = refl\n") "!=");
  (* Agda 2.8.0 reflects [n] as [con (quote zero) []]. *)
  rejects
    "open import Agda.Builtin.Reflection\n\
     g : ℕ → Term\n\
     g n@zero = quoteTerm n\n\
     g n@(suc m) = quoteTerm m\n"
    "unsupported: quoteTerm of a variable that a pattern defines"
