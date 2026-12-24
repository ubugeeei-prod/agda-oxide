let accepts, rejects = Source_cases.(accepts, rejects)

(* Each type uses the two before it. Written out, [T49] has more nodes than
   the step budget allows to visit even once. *)
let level i =
  Printf.sprintf "\nT%d : Set\nT%d = P T%d T%d\nx%d : T%d\nx%d = x%d , x%d\n" i
    i (i - 1) (i - 2) i i i (i - 1) (i - 2)

let chain =
  {|
open import Agda.Builtin.Equality using (_≡_; refl)

data P (A B : Set) : Set where
  _,_ : A → B → P A B

T0 T1 : Set
T0 = ℕ
T1 = P ℕ ℕ
x0 : T0
x0 = 0
x1 : T1
x1 = 0 , 0
|}
  ^ String.concat "" (List.init 48 (fun i -> level (i + 2)))

let register it =
  let stores name declarations =
    it ("should keep a large constant small in " ^ name) (fun () ->
        accepts (chain ^ declarations))
  in
  stores "a constructor and its index"
    {|
data E (a : T49) : T49 → Set where
  r : E a a
data F : T49 → Set where
  c : (a : T49) → F a
data L : Set where
  c : T49 → L → L
|};
  stores "a record and its projections"
    {|
record R : Set where
  field
    a b : T49
    e : a ≡ b
r : R
r = record { a = x49 ; b = x49 ; e = refl }
g : (r : R) → R.a r ≡ R.b r
g r = R.e r
|};
  stores "a module parameter and a let"
    {|
module N (t : T49) where
  f : T49 → T49
  f y = let u = t in u
  e : f t ≡ t
  e = refl
g : N.f x49 x49 ≡ x49
g = N.e x49
|};
  stores "a recursive function"
    {|
f : ℕ → T49 → T49
f zero t = t
f (suc n) t = f n t
e : f 3 x49 ≡ x49
e = refl
|};
  stores "a generalized signature"
    {|
variable t u : T49
swap : t ≡ u → u ≡ t
swap refl = refl
|};
  stores "code around an abstract definition"
    {|
abstract
  U : Set
  U = T49
  u : U
  u = x49
v : U
v = u
|};
  it "should compare large constants that are different" (fun () ->
      rejects (chain ^ "\np : (t : T13) → T12\np t = t\n") "!=";
      rejects
        (chain
       ^ "\n\
          data E (a : T12) : T12 → Set where\n\
         \  r : E a a\n\
          p : E x12 (x11 , x9)\n\
          p = r\n")
        "!=");
  it "should find a recursive occurrence in a chain of the same block"
    (fun () ->
      let link i =
        Printf.sprintf "A%d : Set\nA%d = P A%d A%d\n" i i (i - 1) (i - 1)
      in
      let source first =
        chain ^ "\ndata D : Set\nA0 : Set\nA0 = " ^ first ^ "\n"
        ^ String.concat "" (List.init 9 (fun i -> link (i + 1)))
        ^ "data D where\n  c : A9 → D\n"
      in
      accepts (source "P D T49");
      rejects (source "D → ℕ") "positive")
