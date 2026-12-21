let describe = Test.describe

let () =
  describe "applied_modules" @@ fun it ->
  Applied_arguments_test.register it;
  Applied_copies_test.register it;
  it "should retain a checked local builder when opening a record module"
    (fun () ->
      let check mode steps n body =
        let source =
          Printf.sprintf
            {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Tree : Set where
  tip : Nat → Tree
  fork : Tree → Tree → Tree
grow : Nat → Nat → Tree
grow zero x = tip x
grow (suc n) x = fork (grow n x) (grow n (suc x))
data Witness (t : Tree) : Set where proof : Witness t
record Container : Set where
  field render : Nat → Tree
        count : Nat
  check : (n : Nat) → Witness (render n) → Nat
  check _ _ = count
builder : Nat → Container
builder k = record { render = grow %d ; count = k }
module Outer (x : Nat) where
  module Local (k : Nat) = Container (builder k)
  module Applied = Local x
  answer : Nat
  answer = %s
|}
            n body
        in
        Check.run ~eval_mode:mode ~max_steps:steps ~path:"Demo.agda"
          (Source.of_string source)
      in
      List.iter
        (fun mode ->
          let verify = check mode 6500 in
          Test.assert_eq ~expected:19
            (Check.declarations (Result.get_ok (verify 12 "Applied.count")));
          ignore (Result.get_ok (verify 3 "Applied.check 0 proof"));
          Test.assert_eq ~expected:Check.Typing
            (Result.get_error (verify 3 "Applied.check 0 1")).kind;
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check mode 100 12 "Applied.count")).kind)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should unfold a copied name only in the block that requests it" (fun () ->
      let source grant body =
        Printf.sprintf
          {|
module Origin (A : Set) (a : A) where
  opaque
    f : A → A
    f x = x
opaque
  outer : (A : Set) (a : A) → a ≡ a
  outer A a = %s
    where
    open Origin A a renaming (f to g)
    opaque
      %s
      q : g a ≡ a
      q = refl
|}
          body grant
      in
      Source_cases.accepts (source "unfolding g" "refl");
      Source_cases.rejects (source "" "refl") "!=<";
      Source_cases.rejects (source "unfolding g" "q") "!=<");
  it "should preserve the original opaque block through downstream copies"
    (fun () ->
      let source grant lhs =
        Printf.sprintf
          {|
module Origin (A : Set) (a : A) where
  opaque
    f : A → A
    f x = x
module Forward (A : Set) (a : A) where
  opaque
    module Copy = Origin A a
    other : A
    other = a
opaque
  outer : (A : Set) (a : A) → a ≡ a
  outer A a = refl
    where
    module Local = Forward A a
    opaque
      unfolding Local.%s
      q : Local.%s ≡ a
      q = refl
|}
          grant lhs
      in
      Source_cases.accepts (source "Copy.f" "Copy.f a");
      Source_cases.rejects (source "Copy.f" "other") "!=<";
      Source_cases.rejects (source "other" "Copy.f a") "!=<");
  it "should keep completed calls while specializing a bound section" (fun () ->
      let source depth arg index =
        Source.of_string
          (Printf.sprintf
             {|{-# OPTIONS --safe #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
  later : (Nat → Tree) → Tree
grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc n) x = later (λ y → fork (grow n x) (grow n y))
build : Nat → Nat → Tree
build n = λ z → fork (leaf n) (grow %d z)
data Box (v : Nat → Tree) : Set where
  box : Box v
module Family (n : Nat) where
  proof : Box (build n)
  proof = box
module Applied (m : Nat) where
  open Family %s
  result : Box (build %s)
  result = proof
|}
             depth arg index)
      in
      List.iter
        (fun eval_mode ->
          let check max_steps depth arg index =
            Check.run ~eval_mode ~max_steps ~path:"Demo.agda"
              (source depth arg index)
          in
          let index = "(suc m)" in
          Test.require
            (Result.is_ok (check 3_500 12 index index))
            "unfolded the member's index";
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check 100 12 index index)).kind;
          let reject argument result expected =
            let error = Result.get_error (check 3_500 3 argument result) in
            Test.assert_eq ~expected:Check.Typing error.kind;
            Test.require (Test.contains error.message expected) error.message
          in
          reject index "m" "!=<";
          reject "_" index "unsolved metavariable";
          reject "(suc missing)" index "not in scope: missing")
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should retain the tree index of a projection opened in a local block"
    (fun () ->
      let check depth index =
        let source =
          Printf.sprintf
            {|{-# OPTIONS --cubical --lossy-unification #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Cubical.Path using (_≡_)

data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
  branch : (Nat → Tree) → Tree

grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc n) x = branch (λ _ → fork (grow n x) (grow n (suc x)))

data Ix {A : Set} (t : A) : Set where
  hit : Ix t

At : {A : Set} → A → Set
At t = Ix t

record Box : Set where
  constructor pack
  field
    tree : Tree
    proof : At tree

make : Nat → Box
make n = pack (grow %d n) hit

example : (n : Nat) → At (%s)
example n = proof
  where open Box (make n)
|}
            depth index
        in
        Check.run ~max_steps:3000 ~path:"Demo.agda" (Source.of_string source)
      in
      Test.require
        (Result.is_ok (check 12 "grow 12 n"))
        "opening the proof field expanded the tree";
      let error = Result.get_error (check 2 "leaf n") in
      Test.assert_eq ~expected:Check.Typing error.kind;
      Test.require (Test.contains error.message "!=<") error.message);
  it "should keep predicate arguments under applied explicit members" (fun () ->
      let source argument receiver =
        {|{-# OPTIONS --cubical --lossy-unification #-}
module Test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

Pred : Set₁
Pred = Nat → Σ Set (λ _ → Nat)
member : Nat → Pred → Set
member n A = fst (A n)
Rel : Pred → Pred → Set
Rel A B = (n : Nat) → member n A → member n B
cut : (A B C : Pred) → Rel A B → Rel B C → Rel A C
cut A B C f g n x = g n (f n x)
Carrier : Set₁
Carrier = Σ Pred (λ _ → Nat)
incl : Carrier → Carrier → Set
incl I J = Rel (fst I) (fst J)
module Rules (base : Nat) where
  pass : (A B : Carrier) → incl A A
  pass A B n x = x

module _ (d : Nat) (A B C : Carrier) where
  open Rules |}
        ^ argument
        ^ {|
  result : incl A A
  result = cut _ _ _ (pass A B) (pass |}
        ^ receiver ^ {| C)
|}
      in
      List.iter
        (fun argument ->
          Source_cases.accepts ~bare:true (source argument "A");
          Source_cases.rejects ~bare:true (source argument "B") "!=<")
        [ "d"; "(suc d)" ]);
  it "should keep the arguments of a foreign submodule under a public open"
    (fun () ->
      let source member expected =
        Printf.sprintf
          {|
module Test where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
module Base where
%s
  module At (n : Nat) where
    value : Nat
    value = n
module Export (m : Nat) where
  open Base public
  module Own (n : Nat) where
    first : Nat
    first = m
    second : Nat
    second = n
module Applied = Export 1
module Chosen = Applied.At 2
module Local = Applied.Own 3
first : Local.first ≡ 1
first = refl
second : Local.second ≡ 3
second = refl
check : Chosen.value ≡ %d
check = refl
|}
          member expected
      in
      List.iter
        (fun member ->
          Source_cases.accepts ~bare:true (source member 2);
          Source_cases.rejects ~bare:true (source member 1) "!=<")
        [ ""; "  a : Nat\n  a = 4" ]);
  it "should specialize the declared field type of a reexported variable"
    (fun () ->
      let source argument =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Bool using (true; Bool)
open import Agda.Builtin.Equality using (_≡_; refl)
record R : Set₁ where
  constructor mk
  field Carrier : Set
module M (r : R) where
  open R r
  variable
    u : Carrier
  touch : Carrier → Carrier
  touch x = x
module N (r : R) where
  open M r public
Carrier : Set
Carrier = Agda.Builtin.Bool.Bool
open N (mk Nat)
p : u ≡ u
p = refl
check : p {u = %s} ≡ refl
check = refl
|}
          argument
      in
      Source_cases.accepts ~bare:true (source "zero");
      Source_cases.rejects ~bare:true (source "true") "Bool !=< Nat");
  it "should carry an instance receiver to reexported constructors" (fun () ->
      let source =
        {|
module Test where
open import Agda.Builtin.Nat using (Nat; zero)

module Inner (A : Set) where
  data D : Set where
    mk : A → D

record R (V : Set) : Set₁ where
  field
    val : V
  open Inner Nat public
  field
    stored : D
open R {{...}}
|}
      in
      Source_cases.accepts ~bare:true
        (source ^ {|
example : {V : Set} {{r : R V}} → D
example = mk zero
|});
      Source_cases.rejects ~bare:true
        (source ^ "missing : Inner.D Nat\nmissing = mk zero\n")
        "No instance");
  it "should preserve member seals through abstract application" (fun () ->
      let check member =
        "module Ops (n : ℕ) where\n\
        \  x : ℕ\n\
        \  x = n\n\
        \  abstract\n\
        \    y : ℕ\n\
        \    y = n\n\
         abstract\n\
        \  open Ops zero using (x; y)\n\
        \  secret : ℕ\n\
        \  secret = zero\n\
         check : " ^ member ^ " ≡ zero\ncheck = refl\n"
      in
      Source_cases.accepts (check "x");
      Source_cases.rejects (check "y") "!=<";
      Source_cases.rejects (check "secret") "!=<");
  it "should compute let-open fields in a public abstract signature" (fun () ->
      let accepts, rejects = Source_cases.(accepts, rejects) in
      let source carrier =
        Printf.sprintf
          {|
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
record R : Set₁ where
  field
    E : Set
    F : Set
    e : E → E

abstract
  test : (r : R) → let open R r in (m : E) → Σ %s (λ u → e m ≡ e u)
  test r m = m , refl

|}
          carrier
      in
      accepts ~bare:true (source "E");
      rejects ~bare:true (source "F") "r .F !=< r .E";
      rejects ~bare:true
        (source "E"
       ^ {|
hidden : (r : R) (m : R.E r) → test r m ≡ (m , refl)
hidden r m = refl
|}
        )
        "!=<");
  it "should close an imported record alias over its enclosing module"
    (fun () ->
      let modules =
        [
          ( "Origin",
            {|module Origin (A : Set) where
record Box (x : A) : Set where
  field value : A
|}
          );
          ( "Alias",
            {|module Alias (T : Set) where
import Origin as O
module Get = O.Box
|}
          );
        ]
      in
      let source alias result =
        Printf.sprintf
          {|import Origin
%s
test : {n : ℕ} → Origin.Box ℕ n → %s
test x = M.Get.value x
|}
          alias result
      in
      let applied = "import Alias Bool as M" in
      Source_cases.accepts ~modules (source applied "ℕ");
      Source_cases.rejects ~modules (source applied "Bool") "!=<";
      Source_cases.rejects ~modules (source "import Alias as M" "ℕ") "unsolved";
      let partial =
        {|module Both (T U : Set) where
  module Get = Origin.Box
module M = Both Bool|}
      in
      Source_cases.rejects ~modules (source partial "ℕ") "unsolved");
  it "should specialize a record alias declared below a shared parameter"
    (fun () ->
      let source expected =
        Printf.sprintf
          {|
module Outer (A : Set) where
  record Box (T : Set) : Set where
    field value : A
  module Alias (T : Set) where
    module Get = Box
module M = Outer.Alias Bool ℕ
test : Outer.Box %s Bool → %s
test x = M.Get.value x
|}
          expected expected
      in
      Source_cases.accepts (source "Bool");
      Source_cases.rejects (source "ℕ") "!=<");
  it "should preserve a foreign record parameter under a public open" (fun () ->
      let source result =
        {|
module Base where
  record R (A : Set) : Set where
    field get : A
module Outer (B : Set) where
  open Base public
module Inner (X Y : Set) where
  open Outer X
  use : R Y → |}
        ^ result ^ {|
  use = R.get
|}
      in
      Source_cases.accepts (source "Y");
      Source_cases.rejects (source "X") "!=<");
  it "should recover a re-exported record's own receiver" (fun () ->
      let accepts, rejects = Source_cases.(accepts, rejects) in
      let source receiver name =
        {|module Foreign where
open import Agda.Builtin.Nat using (Nat)
module Def where
  record R : Set where
    field x : Nat
    y : Nat
    y = x
  open R public using (x; y)
module A (r : Def.R) where
  open Def using (R) public
  private open module Here = R r
  v : Nat
  v = x
open A using (R)
module B (p : R) where
  private open module There = R |}
        ^ receiver ^ "\n  w : Nat\n  w = " ^ name ^ "\n"
      in
      accepts ~bare:true (source "p" "x");
      accepts ~bare:true (source "p" "y");
      rejects ~bare:true (source "0" "y") "Nat !=< R";
      rejects ~bare:true (source "p p" "x") "the module takes 1 argument";
      rejects ~bare:true (source "p using (x)" "y") "not in scope")

(* Generated module applications, opens, and re-exports, compared with
   pinned Agda 2.8.0. A wrong acceptance here is a scope leak. *)
let () =
  describe "module system differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  (* Each template sits in its own module [W<d>] so that its opens stay
     local, and comes right or, one time in four, with one mistake: a
     private, hidden, renamed-away, or not re-exported name, an ambiguous
     defined name, or a parameter left unapplied. *)
  let generate state =
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    for d = 0 to pick state 3 do
      let wrong = pick state 4 = 0 in
      let pick2 a b = if wrong then b else a in
      let n = 1 + pick state 3 in
      let w lines =
        add (Printf.sprintf "module W%d where\n" d);
        List.iter
          (fun line -> Buffer.add_string buffer ("  " ^ line ^ "\n"))
          lines
      in
      let t body = [ "t : ℕ"; "t = " ^ body ] in
      match pick state 18 with
      | 0 ->
          w (("module A = M " ^ string_of_int n) :: t (pick2 "A.k" "A.hidden"))
      | 1 ->
          w
            (Printf.sprintf "open M %d using (k%s)" n (pick2 "" "; mk")
            :: t (pick2 "k" "deep"))
      | 2 ->
          w
            (Printf.sprintf "open M %d hiding (k)" n
            :: t (pick2 "Inner.deep" "k"))
      | 3 ->
          w (Printf.sprintf "open M %d renaming (k to j)" n :: t (pick2 "j" "k"))
      | 4 ->
          w
            ([
               "module P where";
               Printf.sprintf "  open M %d %susing (k)" n (pick2 "public " "");
             ]
            @ t "P.k")
      | 5 ->
          w
            (Printf.sprintf "module B = M.Inner%s"
               (pick2 (" " ^ string_of_int n) "")
            :: t "B.deep")
      | 6 ->
          w
            ([
               Printf.sprintf "open M %d using (k)" n;
               Printf.sprintf "open M %d %s" (n + 1)
                 (pick2 "renaming (k to k2)" "using (k)");
             ]
            @ t "k")
      | 7 ->
          w
            [
              Printf.sprintf "open M %d using (mk)" n;
              Printf.sprintf "open M %d using (mk)" (n + 1);
              Printf.sprintf "u : M.T %d" (if wrong then n + 2 else n);
              "u = mk";
            ]
      | 8 -> w (t (pick2 (Printf.sprintf "M.k %d" n) "M.k"))
      | 9 ->
          w [ Printf.sprintf "open M %d %s" n (pick2 "public" "") ];
          add (Printf.sprintf "u%d : ℕ\nu%d = W%d.k\n" d d d)
      | 10 ->
          w
            [
              "private"; "  p : ℕ"; "  p = " ^ string_of_int n; "q : ℕ"; "q = p";
            ];
          add (Printf.sprintf "u%d : ℕ\nu%d = W%d.%s\n" d d d (pick2 "q" "p"))
      | 11 ->
          w
            [
              Printf.sprintf "module A = M %d" (if wrong then n + 1 else n);
              Printf.sprintf "u : M.T %d → ℕ" n;
              "u A.mk = 0";
            ]
      | 12 ->
          w
            (Printf.sprintf "open M %d renaming (Inner to I)" n
            :: t (pick2 "I.deep" "Inner.deep"))
      | 13 ->
          w
            ([
               "k : ℕ";
               "k = 0";
               Printf.sprintf "open M %d %s" n
                 (pick2 "renaming (k to k1)" "using (k)");
             ]
            @ t "k")
      | 14 ->
          w
            ([ "module _ (m : ℕ) where"; "  g : ℕ"; "  g = m" ]
            @ t (pick2 (Printf.sprintf "g %d" n) "g"))
      | 15 ->
          w
            ([ "open R" ]
            @ t (pick2 (Printf.sprintf "f (record { f = %d })" n) "f"))
      | 16 ->
          w
            ([
               "module P where";
               Printf.sprintf "  open M %d public renaming (k to j)" n;
             ]
            @ t (pick2 "P.j" "P.k"))
      | _ ->
          w
            ([
               Printf.sprintf "module A = M %d using (Inner)" n; "open A.Inner";
             ]
            @ t (pick2 "deep" "A.k"))
    done;
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude
    ^ "module M (n : ℕ) where\n\
      \  k : ℕ\n\
      \  k = n\n\
      \  data T : Set where\n\
      \    mk : T\n\
      \  private\n\
      \    hidden : ℕ\n\
      \    hidden = n\n\
      \  module Inner where\n\
      \    deep : ℕ\n\
      \    deep = suc n\n\
       record R : Set where\n\
      \  field\n\
      \    f : ℕ\n" ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "S%d" i, generate state))
  in
  match Sys.getenv_opt "AGX_MODULES_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_MODULES_SEED") in
          let count = int_of_string (Sys.getenv "AGX_MODULES_COUNT") in
          List.iter
            (fun (name, body) ->
              let channel =
                open_out_bin (Filename.concat directory (name ^ ".agda"))
              in
              output_string channel (source name body);
              close_out channel;
              Printf.printf "%s %c\n" name (verdict name body))
            (cases seed count))
  | None ->
      (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 1, in order:
         [A]ccepted or [R]ejected. *)
      let agda =
        "RRRRRRRRAARARRRARARRRRRRRARRARRARRRARRARARARRARARRRAAAARARAAAAAAARRRAAAAAARARAAAAARAARRARRARARARARRRAARRRRRRARAARRRARRAAARAARRRARAAARRAAAARAARRRRRARRRAARRRRARAARRARRRARARARARAAAAAARRAAARRRARARARARARARRARRARRRRRARRRARRAARRAARRARARAARRRAAAAARARARARAAARRRAARRRARARRARRRRRRARRAARRAAARRRRRAARRRRRRRRRAARARARRRRRRARRRARAARARARRAARARRAARRARAARARARRAAARRARARAAAAAAARRRRAARRRAAAARAARARRRRRRRARRRRRARRAAAAARAAARARRRAAARAARRARRRAARRAARRAAARRRARRRRRAAARARARRRRRRARRARRRRARRARAARRARRARARARAARARARRRAAAAARRRAARRAARRRRRRRRRRARARRRAARRRARRARRRRRAARARRRARRAAAAARAARRARARAAAARAARAARRRRRRAARRRRRRRRARRARARRRRARARRRRARARARRARARRARRAARRAAARARARAAAAARAAAAARAAAAARRRAARRRRRAARARRRARRRRARARAAAARRAARRRAARRRAAARRAARRRAAARRARARRRARRARRRARRRARRARAARRRRRRRARRRRARARRRAARARRARRARRRARAAAARAAARARAARRARRAARARRAARARRARARAAAAARRARARARRARRRARRARRAARRRRRRARRARARRRRRARAAARARRARRRRAAAARARRRARRRARRAARRRAARRRAARRAARAAAAARRRRAARRRRRAARRRARARRRARRRAAARAARRARRRARARRARAAAAARAARRARRRRRAARRRRRRRRARARAARRRARRRRARAAAAARRRRRARRRRRRARAAARARRAARARAARRRAAARRRRRRAARARARRARARRARARAAARRRRARARRARRARRARARRARRARRRRAAARRARAARRAAARARAARAARRRRRRRARARRARARRRARARRRARRRRRAARRARRARARRRAAARARAAARARARRRARAARRAAARAARRARRARRRARRARRAARRRAAAAARRAARRARRRRAARARARARAARRRRAARRAARRRARRAAAARRRRARARAAAARRRRAAAARAAARRARRRARRAAAAAAARARAARAAARAARRRARAAARRARRRRRAARAARARRRRARRRARRRAAARRRARRARRRAARRRRRRRRRRAAAARRRARRRAAARRAARAARRRRRRRARARRRARRRRAAARAARRAARAAARARARRARRRARRARRAAARRRRARRARRRRARAAARAARRRRARRRRRRRRARARARAARRAARAARAARAARRRRRAARRARRARRARRRRARRRARRRRAARRAAARRARARAARAAAAARRRAARAARRRRAARARAARRARRARRRRARARRRRRAAARRAARRAAAARRRAARRARARRARRRAARARAARRARARAAARARAAARRRARAARAARRRARAAARAAAARRRAARRRRRRRARRRARARARARAAARARAAARRRRRARRRRAARRARRARRRRRRAAAAAAARRRRRRARARARRRAARRARARRRRAARAAAARRAAARRRRRRAARRRARRRRAAARARRAARRRAARARARRRRRRAAAARARARARARARRARAARRRRRARRRARAARRAARRAARAARRARAARAARARRAAARRAARRARRRARRARARARARARAAAAARRAAAARRARRRRRAAAARRARRAARRRARARAARRAARRRRRRAAARAARARRARRRRARRRAARRAAAARARRAAARRRARARRRARRARAARARRARRRARRARRRRAARRAARRARRARRARAARAARRRARARARARRAARRARAARRAAARARRRARARRRRARARARRARAAAAARRAARRRAAAARRRARRRARAAAARRRARAARRRRARRRARARARRRRRRRAARRRRAAARRAARAARAAARRRRARAARARRRRRRRRRARRARRRRARRRAAARARRRARAAAAAAARRRARARARAARARAAARRRARRRRARRRAARARAAARRRAAARRRRAAAARAARRARRAAARRRRRRRRARARARARAAAARAAAAARRRRRAARAARARARRRRAAARAAAARAAARRRARRRRAAARRAARRARAAARARRRARRRRRAAARRRRRRAARARARARRARARARRRARARRAARRRAAARRRRRAARRRRRRRRRARRARRAARRARAAAAARRARRARRAARARRARRARAAARRRAAAAAARARAARARARRRARRAARARRAARRRAARARRAARRAAARRAAAAAARRRRAAAARRRAARARRRARRRRRARRRARRARAAARRAARAARRRRARARRRRRRRRAAARRRAARRRAARRARRRRRRRAAARAAAARRAARAARRRRARARRRARAARRRAAARAARRARARRRARAAARARRRRRRRRRARRARARAARRRRRARARRRRRRARRRRRAAARARRARRARRRRRAAARRRAAARRRAARRRAAARARAAAAAAARAAAARRARRAARRARARAARARRRARRAAAAAAARRRARRARRAARRAARARRRRARARRAARRARAARRAARRRRARRAAARARAAARRRRRARRRRRAAAAARAARRARAARAARRARRAAAARARRAAARRRRRARAAARRARRRRRRAARAAARRAAARRARARRARARRARRRARAARAAAAAARRRARRARRRARRRRRRAARARAAAAAARRARARRARRARAARRARAAARRARARARRARRARARARAAAARRRRRRRRRARRAAAARARRAARARRRARRRARRRARAARAARRAARRRRAARRRRRARRRRRRAAR"
      in
      it "should scope generated module applications as pinned Agda does"
        (fun () ->
          let cases = cases 1 3000 in
          Test.equal_string ~expected:"0334355722ea0871266f1784de80b73e"
            (Digest.to_hex
               (Digest.string (String.concat "\000" (List.map snd cases))));
          let disagree = ref [] in
          List.iteri
            (fun i (name, body) ->
              let actual = verdict name body in
              if actual <> agda.[i] then
                disagree :=
                  Printf.sprintf "S%d: agx %c, Agda %c\n%s" i actual agda.[i]
                    body
                  :: !disagree)
            cases;
          match List.rev !disagree with
          | [] -> ()
          | first :: _ as all ->
              Test.failf "%d cases disagree; the first:\n%s" (List.length all)
                first)
