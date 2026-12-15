(* Generated sized data, codata, and size-preserving functions, compared with
   pinned Agda 2.8.0. *)
let run () =
  Test.describe "sized types differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  let rec minus n k = if n = 0 || k = 0 then n else minus (n - 1) (k - 1) in
  let rec divide n k = if n = 0 then 0 else 1 + divide (minus (n - 1) k) k in
  let rec numeral n =
    if n = 0 then "zero" else "suc (" ^ numeral (n - 1) ^ ")"
  in
  (* Each template comes right or, one time in four, with one mistake: a size
     bound that does not hold, subtyping in the wrong direction, a call
     whose size does not decrease, or an equation the computation does not
     meet. *)
  let generate state =
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    for d = 0 to pick state 3 do
      let wrong = pick state 4 = 0 in
      let pick2 a b = if wrong then b else a in
      let p left right =
        add (Printf.sprintf "p%d : %s ≡ %s\np%d = refl\n" d left right d)
      in
      match pick state 18 with
      | 0 ->
          add
            (Printf.sprintf
               "m%d : ∀ {i} → SNat i → ℕ → SNat %s\n\
                m%d sz _ = sz\n\
                m%d (ss x) zero = ss x\n\
                m%d (ss x) (suc y) = m%d x y\n\
                v%d : ∀ {i} → SNat i → ℕ → SNat i\n\
                v%d sz _ = sz\n\
                v%d (ss x) y = ss (v%d (m%d x y) y)\n"
               d (pick2 "i" "∞") d d d d d d d d d)
      | 1 ->
          let n = pick state 9 and k = pick state 3 in
          let value = divide n k in
          p
            (Printf.sprintf "toN (div0 (fromN %d) %d)" n k)
            (string_of_int (pick2 value (value + 1)))
      | 2 ->
          add
            (Printf.sprintf "b%d : (i : Size) → Size< (↑ ↑ i)\nb%d i = %s\n" d d
               (pick2 (if pick state 2 = 0 then "i" else "↑ i") "↑ ↑ i"))
      | 3 ->
          add
            (Printf.sprintf
               "t%d : (i : Size) (j : Size< i) (k : Size< j) → Size< i\n\
                t%d i j k = %s\n"
               d d
               (pick2 (if pick state 2 = 0 then "j" else "k") "i"))
      | 4 ->
          add
            (Printf.sprintf "z%d : ∀ {i} → SNat %s\nz%d = sz\n" d
               (pick2 "(↑ i)" "i") d)
      | 5 ->
          let domain, codomain =
            match (pick state 2, wrong) with
            | 0, false -> ("SNat i", "SNat ∞")
            | 0, true -> ("SNat ∞", "SNat i")
            | _, false -> ("SNat i", "SNat (↑ i)")
            | _, true -> ("SNat (↑ i)", "SNat i")
          in
          add
            (Printf.sprintf "u%d : ∀ {i} → %s → %s\nu%d x = x\n" d domain
               codomain d)
      | 6 ->
          let domain, codomain =
            pick2 ("Stream ∞ ℕ", "Stream i ℕ") ("Stream i ℕ", "Stream ∞ ℕ")
          in
          add
            (Printf.sprintf "w%d : ∀ {i} → %s → %s\nw%d s = s\n" d domain
               codomain d)
      | 7 ->
          let n = 1 + pick state 3 and k = pick state 4 in
          let element = string_of_int (pick2 (k + 1) k) in
          p
            (Printf.sprintf "take %d (smap suc (repeat %d))" n k)
            (String.concat " ∷ " (List.init n (fun _ -> element)) ^ " ∷ []")
      | 8 ->
          let k = pick state 4 and m = pick state 4 in
          p
            (Printf.sprintf "hd (tl (tl (smap (λ x → x + %d) (repeat %d))))" k m)
            (string_of_int (pick2 (k + m) (k + m + 1)))
      | 9 ->
          add
            (Printf.sprintf
               "l%d : ∀ {i} → SNat i → ℕ\nl%d sz = zero\nl%d (ss x) = l%d %s\n"
               d d d d (pick2 "x" "(ss x)"))
      | 10 ->
          add
            (Printf.sprintf
               "h%d : ∀ {i} → SNat i → ℕ\n\
                h%d sz = zero\n\
                h%d (ss x) = suc (h%d %s)\n"
               d d d d
               (pick2 "(minus x 1)" "(fromN (toN x))"))
      | 11 ->
          add
            (Printf.sprintf "c%d : ∀ {i} → Conat i\nc%d {i} = %s\n" d d
               (match (pick state 2, wrong) with
               | _, false -> Printf.sprintf "csuc λ where .force → c%d" d
               | 0, true -> Printf.sprintf "c%d {i}" d
               | _, true -> Printf.sprintf "csuc λ where .force → c%d {i}" d))
      | 12 ->
          add
            (Printf.sprintf
               "s%d : (i : Size) → Size< i → Size< i\ns%d i j = %s\n" d d
               (pick2 "j" "↑ j"))
      | 13 ->
          add
            (Printf.sprintf
               "r%d : ∀ {i} → ℕ → Stream i ℕ\nhd (r%d n) = n\ntl (r%d n) = %s\n"
               d d d
               (pick2 (Printf.sprintf "r%d n" d)
                  (Printf.sprintf "tl (r%d n)" d)))
      | 14 ->
          let n = pick state 5 in
          p
            (Printf.sprintf "toN (pr (fromN %d))" n)
            (string_of_int (pick2 (max 0 (n - 1)) n))
      | 15 ->
          add
            (Printf.sprintf "q%d : SNat ∞\nq%d = sz {%s}\n" d d
               (pick2 (if pick state 2 = 0 then "∞" else "↑ ∞") "1"))
      | 16 ->
          add
            (Printf.sprintf "e%d : Size< ∞\ne%d = %s\n" d d
               (match pick state 3 with 0 -> "∞" | 1 -> "↑ ∞" | _ -> "↑ ↑ ∞"));
          if wrong then
            add (Printf.sprintf "e%d′ : Size< e%d\ne%d′ = e%d\n" d d d d)
      | _ ->
          let n = pick state 5 in
          p
            (Printf.sprintf "toN (fromN (%s))" (numeral n))
            (string_of_int (pick2 n (n + 2)))
    done;
    Buffer.contents buffer
  in
  let source name body =
    "{-# OPTIONS --sized-types #-}\nmodule " ^ name ^ " where\n"
    ^ Source_cases.prelude
    ^ {|open import Agda.Builtin.Size
data SNat : Size → Set where
  sz : {i : Size} → SNat (↑ i)
  ss : {i : Size} → SNat i → SNat (↑ i)
toN : ∀ {i} → SNat i → ℕ
toN sz = zero
toN (ss n) = suc (toN n)
fromN : ℕ → SNat ∞
fromN zero = sz
fromN (suc n) = ss (fromN n)
minus : ∀ {i} → SNat i → ℕ → SNat i
minus sz _ = sz
minus (ss x) zero = ss x
minus (ss x) (suc y) = minus x y
div0 : ∀ {i} → SNat i → ℕ → SNat i
div0 sz _ = sz
div0 (ss x) y = ss (div0 (minus x y) y)
pr : SNat ∞ → SNat ∞
pr sz = sz
pr (ss x) = x
record Stream (i : Size) (A : Set) : Set where
  coinductive
  field
    hd : A
    tl : {j : Size< i} → Stream j A
open Stream
repeat : ∀ {i} → ℕ → Stream i ℕ
hd (repeat n) = n
tl (repeat n) = repeat n
smap : ∀ {i} → (ℕ → ℕ) → Stream i ℕ → Stream i ℕ
hd (smap f s) = f (hd s)
tl (smap f s) = smap f (tl s)
take : ℕ → Stream ∞ ℕ → List ℕ
take zero s = []
take (suc n) s = hd s ∷ take n (tl s)
record Thunk (F : Size → Set) (i : Size) : Set where
  coinductive
  field force : {j : Size< i} → F j
open Thunk
data Conat (i : Size) : Set where
  czero : Conat i
  csuc : Thunk Conat i → Conat i
|}
    ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "Z%d" i, generate state))
  in
  match Sys.getenv_opt "AGX_SIZES_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_SIZES_SEED") in
          let count = int_of_string (Sys.getenv "AGX_SIZES_COUNT") in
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
         [A]ccepted or [R]ejected. agx agrees on every case. *)
      let agda =
        "RRARAAAARAARAARRRRARAAARRRRARARAAAAAARAAAAARARRARRARRRAAAAARAAAAAAAARAAAAARARRAARAARRARAARAAAARARAAAAAAARAARARRAAAAARAARAAAAAARRAAAAAAAAAARRAAARRAAAARRRRARRAAARARARAAARAARARRAAAAARRRARARAARARAAAARAARRRAAARRARAARAARRAARAAARRRAARRAAAARRRAARAAARARAAAAAARRRAAAAARRARAARAAARARAAARRAAARAARAARRRRAAARRRARRARAARAAAARARAARARRARARARAAARARRAARARAARARRARARAARARRARAAAARRAARARAAAARAAARAAAAAARAAAAAARAARRRRARARRARAAAAAAAARARARARRRAAARRAAARARRAAAARAARARAAAAARRAAAARARARARRAAAAAAAAAAAARARARRRAARAARRARARRAAARRAARRRRRRAAARRAARRARARARRAAAAAAAAAAAAARARRAAAAARRRARRARRRARAAARAAAAARARAAAAAARARARRRAAAAAARAAAAAAAAARARARARRARARARAAARRRARARARAARRARARAAARAARRAAARAAARRAAARAAARAARRRRARARRRAARARRAAAAARAARAAAAAARRAAAAAARRRRRAAAAARAAAARARARAAAAAAAARRRARARARAAAARAAAAAAAAAARRAARAARRAARRAAAAAARAAAAAARARRAARARAARRRAARRARRAAAARRAAAARRAAAAARAARRRAARRAAAAARRARRAAAAAARRARAAARAARRRAARRARAAARRARRAARRRAAAARAARARRRAAAAARARAARRAARAARAAARRRAAAARRARARRARAAAARARRRRRAARAAARARARRRRAAARARRARRRARAARAARAAAAAAARRRRAARRAARAAARARRAARARRAARRAAAAAARARAAARAARAAARAAARAAARRAAAAARARAARRAAARARARAARAAARARRARARAARARRRRRRAAAARAARRARARRARARRAAARRARAARRARRARARRARRRAARAAAAAARRAARAAARAARRRAAAAAARARARAAAARRRAAARRAAAARRRRARAARAAARAAARAAAARARRARRAARRAAAAARRARAARRARRARRAARRRRARRRAAAAARRRRRAARAARARARRRARRRRRARAAARARAAAARAAARRARRAARAARRRAAARAAARARRAAAAAARAARRARAARAAAARRRRRAARRRARARRARARAAAAAARAAAARAAAAARAAAARARAAAAAAAAAAARRARARRAAAAAARRAAARRAAARRARRRRRAAARARRRAARRRRRRAARARRAARRARARARRARRRAARRAARARAAAARARRRRAAAAARAAAAAAARAARAAARAAAARRARRRARRRAAAAAAAARAARRRRRRRAAAARAARAARARAAARAARRRARRRRAAAAAAAAAAAARRARRAARARRAAAARARRRRAAARAAARAARAAARAARRRAAARAAAAAARAARAARAAARARAAARAAAAAAAAAARAAAAARRRAAAAAARRARARARARARAAAAARAARRRRAAARARAAAAAARARRARRARRAAAARAAARAAAAAARRRRAAAARAAARAARAARAAAARRRAARARARRAARRRRARAARAAARAAAARAARRRRARAAAAARARAAAAARAARARAARARAARAAAAAAARARARAAARAAAARAAARRAAARARRARRRRAAAARAAARAAARAAAAARRAAAAARAAAAARRARAARARRRARRRARRAARARARRAAARRRAARAAARARRRRRRARRAAAARAARRRRRRAARRARARAAAAAARAAAAAARAAAAAAARRARRARRRRARRAAAARAAARAARARRAARRAARAAARAAAAARAAAAAARRAAAAARRAAAARRARRAAAARARAAAAARRRARARRRRAAAAAAARARAARARRAARAAARAARARARAAAAAARARARARAARARAARARARAAAAAAARRARAARAARRRAAARRRAARAAAAARAARRRRAAARRARAARRARARARARAAAAAARRARRAARARARRRARAAAAAAAARRRRARARAAAARAAARAARRAARRARRRRARARRARAARAARARAAAARAAAARRRRAAAARAARARARAAARRAAARAAAARRRAARAAARRAARAAARAAAARAARRRRAAAARARRRARAAARAAAAAARAAAAARAAARRRRAAARAARAAARAAAARAAARRRAARARARAARRRARRRARRAAARRARARAARAAAAARAARAAARAAARAARAARAARARRARRRARARAAARAAAAAARARRARRRAAAAAAAARAARAARAAARAAAARRRRAAAARAAAARAAAAARRARRRRARAARRARAAARRARARAARRAAAAARAAAARRRRRRRARARRRRAAAARARRRARAAARAARRAARAAAAAAAAAAARAAARAAARARRARARRAARAARRAAAARARAAAAARARARAARRAARAARAARARRRAARRAAAARARRARAARAAARARRAAAARRAARARARAAARRARRRRRAARRARAARRAAAAAARRAAARARRRRRAAAAAARAAAARAARAAAAARRARRARRRAAARARAAARAAAAAARAARARRAAARARAAARRARARAARRAAAAAAARARRAAARAARAARARRRARARAAARRARAARAARAARARAAAAAAAAARRRAARAAAAAAARARAAARAAAAAAARAARRRAAARAAAARAAARRAAAAARRRAAAARRRARRAARRARAAAARAARRRARARAAARAAARARAARRRRARARAAAARARARRAAARRAAAAARARRRRAARAAAAAAAARARRRAAAARARARAARAARARRRAARAARARAAA"
      in
      it "should check generated sized types as pinned Agda does" (fun () ->
          let cases = cases 1 3000 in
          Test.equal_string ~expected:"5be5a1e3216fbda45df8b0170ed59abb"
            (Digest.to_hex
               (Digest.string (String.concat "\000" (List.map snd cases))));
          let disagree = ref [] in
          List.iteri
            (fun i (name, body) ->
              let actual = verdict name body in
              if actual <> agda.[i] then
                disagree :=
                  Printf.sprintf "Z%d: agx %c, Agda %c\n%s" i actual agda.[i]
                    body
                  :: !disagree)
            cases;
          match List.rev !disagree with
          | [] -> ()
          | first :: _ as all ->
              Test.failf "%d cases disagree; the first:\n%s" (List.length all)
                first)
