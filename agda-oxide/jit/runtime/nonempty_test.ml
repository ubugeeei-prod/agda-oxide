let () =
  Test.describe "successor-indexed vector projection" @@ fun it ->
  let body =
    {|module vector where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
data Vec (A : Set) : Nat → Set where
  nil : Vec A zero
  cons : {n : Nat} → A → Vec A n → Vec A (suc n)
|}
  in
  let checked definition =
    match
      Check.run ~path:"vector.agda" (Source.of_string (body ^ definition))
    with
    | Ok checked -> checked
    | Error d -> Test.fail d.message
  in
  it "should eliminate the empty arm and keep precisely the selected head"
    (fun () ->
      let checked =
        checked
          "main : {n : Nat} → Bool → Vec Nat (suc n) → Nat\n\
           main false _ = zero\n\
           main true (cons x _) = x\n"
      in
      let entry = Check.Hir.global_count checked - 1 in
      let session = Runtime_jit.session checked in
      let prepare values =
        let vector = Option.get (Runtime_jit.nonempty_vector values) in
        Test.assert_eq ~expected:(Ok (Runtime_jit.Constant (Nat 0)))
          (Runtime_jit.specialize ~vector checked ~entry ~argument:(Some false));
        Result.get_ok (Runtime_jit.prepare ~vector session ~entry)
      in
      let first = prepare [: 7; 8 :] in
      Test.require
        (prepare [: 7 :] == first)
        "unused tail changed specialization";
      let edited = prepare [: 42 :] in
      Test.assert_eq ~expected:(Runtime_jit.Nat 7) (Runtime_jit.call first true);
      Test.assert_eq ~expected:(Runtime_jit.Nat 42)
        (Runtime_jit.call edited true);
      Test.assert_eq ~expected:(Runtime_jit.Nat 0)
        (Runtime_jit.call edited false));
  it "should rebind only the observed indices and preserve outstanding handles"
    (fun () ->
      let checked =
        checked
          {|main : {n : Nat} → Bool → Vec Nat (suc n) → Nat
main {n} false _ = n
main true (cons {k} x xs) = suc k
|}
      in
      let entry = Check.Hir.global_count checked - 1 in
      let session = Runtime_jit.session checked in
      let prepare raw =
        let vector = Option.get (Runtime_jit.nonempty_vector_of_string raw) in
        Result.get_ok (Runtime_jit.prepare ~vector session ~entry)
      in
      let first = prepare "7" in
      Test.require (first == prepare "42") "unused head changed the handle";
      let three = prepare "7,0,9" in
      Test.require (first != three) "changed index reused the old handle";
      List.iter
        (fun (handle, pred, length) ->
          Test.assert_eq ~expected:(Runtime_jit.Nat pred)
            (Runtime_jit.call handle false);
          Test.assert_eq ~expected:(Runtime_jit.Nat length)
            (Runtime_jit.call handle true))
        [ (first, 0, 1); (three, 2, 3) ];
      let xs = Option.get (Runtime_jit.nonempty_vector [: 0; max_int; 2 :]) in
      Test.require
        (three == Result.get_ok (Runtime_jit.prepare ~vector:xs session ~entry))
        "text and array inputs got different projections";
      Test.assert_eq ~expected:(Ok (Runtime_jit.Constant (Nat 2)))
        (Runtime_jit.specialize ~vector:xs checked ~entry ~argument:(Some false)));
  it
    "should specialize checked level-polymorphic helpers through inferred \
     arguments" (fun () ->
      let code =
        {|{-# OPTIONS --safe --without-K #-}
module vector where
open import Agda.Primitive using (Level)
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data V {a : Level} (A : Set a) : Nat → Set a where
  nil : V A zero
  cons : {n : Nat} → A → V A n → V A (suc n)
size : ∀ {a} {A : Set a} {n} → V A n → Nat
size {n = n} _ = n
first : ∀ {a} {A : Set a} {n} → V A (suc n) → A
first (cons x _) = x
main : {n : Nat} → Bool → V Nat (suc n) → Nat
main false xs = size xs
main true xs = first xs
length-witness : main false (cons 17 (cons 9 nil)) ≡ 2
length-witness = refl
head-witness : main true (cons 17 (cons 9 nil)) ≡ 17
head-witness = refl
|}
      in
      let checked =
        Result.get_ok (Check.run ~path:"vector.agda" (Source.of_string code))
      in
      let rec main id =
        if id < 0 then Test.fail "missing main"
        else if Check.Hir.global_name checked id = "vector.main" then id
        else main (id - 1)
      in
      let entry = main (Check.Hir.global_count checked - 1) in
      let session = Runtime_jit.session checked in
      List.iter
        (fun (raw, length, head) ->
          let vector = Option.get (Runtime_jit.nonempty_vector raw) in
          let handle =
            Result.get_ok (Runtime_jit.prepare ~vector session ~entry)
          in
          Test.assert_eq ~expected:(Runtime_jit.Nat length)
            (Runtime_jit.call handle false);
          Test.assert_eq ~expected:(Runtime_jit.Nat head)
            (Runtime_jit.call handle true))
        [ ([: 17; 9 :], 2, 17); ([: 17 :], 1, 17); ([: 0 :], 1, 0) ]);
  it "should refuse an unsupported helper even in the unselected arm" (fun () ->
      let checked =
        checked
          {|postulate missing : Nat
bad : Nat → Nat
bad _ = missing
main : {n : Nat} → Bool → Vec Nat (suc n) → Nat
main false (cons x _) = bad x
main true (cons x _) = x
|}
      in
      let vector = Option.get (Runtime_jit.nonempty_vector [: 7 :]) in
      let entry = Check.Hir.global_count checked - 1 in
      match
        Runtime_jit.specialize ~vector checked ~entry ~argument:(Some true)
      with
      | Error (Scalar.Unsupported_entry _) -> ()
      | _ -> Test.fail "an unselected helper bypassed admission");
  it "should charge helper expansion to the shared admission budget" (fun () ->
      let helpers =
        List.init 100 (fun i ->
            Printf.sprintf "f%d : Nat → Nat\nf%d x = f%d x\n" (i + 1) (i + 1) i)
        |> String.concat ""
      in
      let checked =
        checked
          ("f0 : Nat → Nat\nf0 x = x\n" ^ helpers
         ^ "main : {n : Nat} → Bool → Vec Nat (suc n) → Nat\n\
            main false (cons x _) = f100 x\n\
            main true (cons x _) = x\n")
      in
      let entry = Check.Hir.global_count checked - 1 in
      let vector = Option.get (Runtime_jit.nonempty_vector [: 7 :]) in
      let session = Runtime_jit.session checked in
      List.iter
        (fun () ->
          match Runtime_jit.prepare ~vector session ~entry with
          | Error (Scalar.Limit _) -> ()
          | _ -> Test.fail "an incomplete vector plan was reused")
        [ (); () ]);
  it "should validate decimal tails and representable bounds before selection"
    (fun () ->
      let limit = string_of_int max_int in
      let overflow = Int64.to_string (Int64.succ (Int64.of_int max_int)) in
      let checked =
        checked
          "main : {n : Nat} → Bool → Vec Nat (suc n) → Nat\n\
           main false _ = zero\n\
           main true (cons x _) = x\n"
      in
      let entry = Check.Hir.global_count checked - 1 in
      let vector =
        Option.get
          (Runtime_jit.nonempty_vector_of_string ("000" ^ limit ^ ",0000"))
      in
      Test.assert_eq ~expected:(Ok (Runtime_jit.Constant (Nat max_int)))
        (Runtime_jit.specialize ~vector checked ~entry ~argument:(Some true));
      List.iter
        (fun raw ->
          Test.assert_eq ~expected:None
            (Runtime_jit.nonempty_vector_of_string raw))
        [
          "";
          ",0";
          "0,";
          "0,,1";
          "0,+1";
          "0,-1";
          "0, 1";
          "0,1_2";
          "0,0xff";
          overflow;
          "1," ^ overflow;
          "0,１";
        ]);
  it "should reject empty inputs, negative elements and an unconstrained index"
    (fun () ->
      Test.assert_eq ~expected:None (Runtime_jit.nonempty_vector [::]);
      Test.assert_eq ~expected:None (Runtime_jit.nonempty_vector [: 2; -1 :]);
      let checked =
        checked
          "main : {n : Nat} → Bool → Vec Nat n → Nat\n\
           main b nil = 0\n\
           main b (cons x _) = x\n"
      in
      let vector = Option.get (Runtime_jit.nonempty_vector [: 7 :]) in
      let entry = Check.Hir.global_count checked - 1 in
      Test.require
        (Result.is_error
           (Runtime_jit.prepare ~vector (Runtime_jit.session checked) ~entry))
        "a possibly empty vector was admitted as successor-indexed")
