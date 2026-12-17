let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should discharge every earlier body when a mutual alias is solved"
    (fun () ->
      let block =
        {|
data Container {ℓ} (A : Set ℓ) : Set ℓ where
  put : A → Container A
mutual
  First = Container Element
  Second = Container Element
  Element = ℕ
copy : First → Second
copy x = x
|}
      in
      accepts (block ^ "x : Second\nx = copy (put zero)\n");
      rejects (block ^ "x : Second\nx = copy (put true)\n") "!=<");
  it "should reject an open body even when later signatures are solved"
    (fun () ->
      rejects "mutual\n  A = _\n  B = ℕ\n" "unsolved";
      rejects "mutual\n  A = B\n  B = A\n" "unsolved")
