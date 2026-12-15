let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let run () =
  describe "termination term visits" @@ fun it ->
  it "should count a shared solved argument once without losing later calls"
    (fun () ->
      let core = Core.create ~max_steps:256 () in
      let rec repeat n =
        if n = 0 then Core.Def 7
        else
          let child = repeat (n - 1) in
          Core.App (child, child)
      in
      let functions = [ (7, (), (), ()); (9, (), (), ()) ] in
      let shared = repeat 28 in
      let clause = Core.App (shared, Core.App (shared, Core.Def 9)) in
      Test.assert_eq ~expected:[ 9; 7 ]
        (Termination.mentioned_members core functions [] clause);
      Test.assert_eq ~expected:[ 7 ]
        (Termination.mentioned_members core functions [] shared));
  it "should bound table work on a tree of distinct applications" (fun () ->
      let rec tree depth start =
        if depth = 0 then Core.Def start
        else
          let half = 1 lsl (depth - 1) in
          Core.App (tree (depth - 1) start, tree (depth - 1) (start + half))
      in
      let depth = 17 in
      let last = (1 lsl depth) - 1 in
      let functions = [ (0, (), (), ()); (last, (), (), ()) ] in
      let term = tree depth 0 in
      let scan max_steps =
        let core = Core.create ~max_steps () in
        Termination.mentioned_members core functions [] term
      in
      Test.assert_eq ~expected:[ last; 0 ] (scan 4096);
      Test.raises ~expected:"step budget"
        ~matches:(function
          | Core.Resource_exhausted Core.Steps -> true | _ -> false)
        (fun () -> ignore (scan 128)));
  it "should check recursive lets inside postponed constructor arguments"
    (fun () ->
      let source recursive last =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Tree : Set where
  leaf : Tree
  node : Tree → Tree → Tree
data Other : Set where
  alt : Other
  node : Tree → Tree → Other
choose : ∀ {A : Set} → A → A → A
choose x _ = x
f : Nat → Tree
f zero = leaf
f (suc n) =
  let a : Tree
      a = %s
      b : Tree
      b = node a a
      t = choose (node b b) %s
  in t
|}
          recursive last
      in
      accepts ~bare:true (source "f n" "leaf");
      rejects ~bare:true
        (source "f (suc n)" "leaf")
        "termination checking failed";
      rejects ~bare:true (source "f n" "alt") "Other !=< Tree");
  it "should find calls in later helpers and solved implicit arguments"
    (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let header =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Box : Nat → Set where
  box : (n : Nat) → Box n
peek : {n : Nat} → Box n → Nat
peek {n} _ = n
|}
      in
      (* A where helper is declared after the function it belongs to. *)
      rejects ~bare:true ~options
        (header
       ^ "f : Nat → Nat\n\
          f zero = zero\n\
          f (suc n) = h n\n\
         \  where\n\
         \    h : Nat → Nat\n\
         \    h m = f (suc m)\n")
        "termination checking failed for f";
      let implicit argument =
        header ^ "g : Nat → Nat\ng zero = zero\ng (suc n) = peek {" ^ argument
        ^ "} (box _)\n"
      in
      accepts ~bare:true ~options (implicit "g n");
      rejects ~bare:true ~options (implicit "g (suc n)")
        "termination checking failed for g")
