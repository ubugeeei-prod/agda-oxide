let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should declare mutual postulates before checking earlier bodies"
    (fun () ->
      let source ty =
        "mutual\n\
        \  f : ℕ → ℕ\n\
        \  f x = later x\n\
        \  private\n\
        \    postulate later : " ^ ty ^ "\n"
      in
      accepts (source "ℕ → ℕ");
      rejects (source "ℕ → Bool") "!=<";
      rejects ~options:"{-# OPTIONS --safe #-}\n" (source "ℕ → ℕ")
        "postulates are not allowed";
      rejects
        "mutual\n  f : A\n  f = x\n  postulate A : Set\n  postulate x : A\n"
        "not in scope: A");
  it "should infer a later mutual alias before closing earlier level arguments"
    (fun () ->
      let block =
        {|
data Box {ℓ} (A : Set ℓ) : Set ℓ where
  box : A → Box A
mutual
  Boxes = Box Item
  Item = ℕ
witness : Boxes
|}
      in
      accepts (block ^ "witness = box zero\n");
      rejects (block ^ "witness = box true\n") "!=<";
      rejects "mutual\n  A = B\n  B = _\n" "unsolved";
      rejects "A = B\nB = ℕ\n" "not in scope: B");
  it "should ensure that mutual blocks declare before they define" (fun () ->
      accepts
        {|
mutual
  even : ℕ → Bool
  even zero = true
  even (suc n) = odd n
  odd : ℕ → Bool
  odd zero = false
  odd (suc n) = even n
a : even 10 ≡ true
a = refl
|};
      accepts
        {|
mutual
  data Tree : Set where
    node : Forest → Tree
  data Forest : Set where
    nil : Forest
    cons : Tree → Forest → Forest
|};
      (* Signatures in nested [abstract] and [private] blocks come first too,
         and keep their sealing. *)
      let sealed =
        {|
mutual
  abstract
    even : ℕ → Bool
    even zero = true
    even (suc n) = odd n
  private
    odd : ℕ → Bool
    odd zero = false
    odd (suc n) = even n
|}
      in
      accepts sealed;
      rejects (sealed ^ "a : even 0 ≡ true\na = refl\n") "!=<";
      rejects "mutual\n  f : ℕ → ℕ\n  g : ℕ → ℕ\n  g n = f n\n"
        "missing definition of f";
      (* Signatures themselves are still read in order. *)
      rejects "mutual\n  f : ℕ → T\n  f n = n\n  T : Set\n  T = ℕ\n"
        "not in scope: T";
      rejects
        "mutual\n\
        \  loop : ℕ → ℕ\n\
        \  loop n = spin n\n\
        \  spin : ℕ → ℕ\n\
        \  spin n = loop n\n"
        "termination checking failed";
      (* A module or a nested mutual block has no place in a mutual block. *)
      rejects "mutual\n  module M where\n    x : ℕ\n    x = 0\n"
        "module definitions in mutual blocks are not supported";
      rejects "mutual\n  mutual\n    x : ℕ\n    x = 0\n"
        "mutual blocks in mutual blocks are not supported";
      accepts
        "module N where\n\
        \  x : ℕ\n\
        \  x = 0\n\
         mutual\n\
        \  module K = N\n\
        \  y : ℕ\n\
        \  y = K.x\n")
