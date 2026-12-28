(* Checked source cases that exercise both unary execution and object emission. *)
let check body =
  let source =
    Source.of_string
      ("module sample where\nimport Agda.Builtin.Nat as N\n" ^ body)
  in
  match Check.run ~path:"sample.agda" source with
  | Ok checked -> checked
  | Error diagnostic -> Test.fail diagnostic.message

let main expr = "main : N.Nat → N.Nat\nmain x = " ^ expr ^ "\n"

let arena_loop () =
  let fields = List.init 61 (fun i -> "a" ^ string_of_int i) in
  let formals = String.concat " " fields in
  let types = String.concat "" (List.map (fun _ -> "N.Nat → ") fields) in
  let arguments = String.concat " " ("7" :: List.init 60 (fun _ -> "0")) in
  let body =
    Printf.sprintf
      {|data Box : Set where
  box : N.Nat → Box

unbox : Box → N.Nat
unbox (box n) = n

loop : N.Nat → %sBox → N.Nat
loop N.zero %s b = N._+_ a0 (unbox b)
loop (N.suc k) %s b = loop k %s (box (N.suc k))
|}
      types formals formals formals
    ^ main ("loop x " ^ arguments ^ " (box 0)")
  in
  check body

let wide_loops () =
  let fields = List.init 62 (fun i -> "a" ^ string_of_int i) in
  let arguments = String.concat " " ("x" :: List.init 61 (fun _ -> "0")) in
  let state = ref ("state " ^ arguments) in
  for _ = 1 to 8 do
    state := "keep x (" ^ !state ^ ")"
  done;
  let body =
    Printf.sprintf
      {|record State : Set where
  constructor state
  field %s : N.Nat

keep : N.Nat → State → State
keep N.zero r = r
keep (N.suc k) r = keep k r

|}
      (String.concat " " fields)
    ^ main ("State.a0 (" ^ !state ^ ")")
  in
  check body

let wide_branch () =
  let fields = List.init 28 (fun i -> "f" ^ string_of_int i) in
  let pack first =
    "pack " ^ String.concat " " (first :: List.init 27 (fun _ -> "0"))
  in
  let state = ref "a" in
  for _ = 1 to 7 do
    state := "choose n false (" ^ !state ^ ") b"
  done;
  check
    (Printf.sprintf
       {|open import Agda.Builtin.Bool using (Bool; false; true)

record State : Set where
  constructor pack
  field %s : N.Nat

choose : N.Nat → Bool → State → State → State
choose N.zero q a b = a
choose (N.suc k) false a b = choose k true b a
choose (N.suc k) true a b = choose k false a b

walk : N.Nat → State → State → State
walk n a b = %s

|}
       (String.concat " " fields) !state
    ^ main ("State.f0 (walk x (" ^ pack "x" ^ ") (" ^ pack "42" ^ "))"))

let full_state () =
  let fields = List.init 30 (fun i -> "f" ^ string_of_int i) in
  let pack first =
    "pack " ^ String.concat " " (first :: List.init 29 (fun _ -> "0"))
  in
  let state = ref "a" in
  for _ = 1 to 8 do
    state := "choose n false 0 (" ^ !state ^ ") b"
  done;
  check
    (Printf.sprintf
       {|open import Agda.Builtin.Bool using (Bool; false; true)

record State : Set where
  constructor pack
  field %s : N.Nat

choose : N.Nat → Bool → N.Nat → State → State → State
choose N.zero q count a b = a
choose (N.suc k) false count a b = choose k true (N.suc count) b a
choose (N.suc k) true count a b = choose k false count a b

walk : N.Nat → State → State → State
walk n a b = %s

|}
       (String.concat " " fields) !state
    ^ main ("State.f0 (walk x (" ^ pack "x" ^ ") (" ^ pack "42" ^ "))"))

let iter_aliases ~natural ~boolean visit =
  let aliases = {|Word : Set
Word = N.Nat

Result : Set
Result = Word
|} in
  let check_entry body = visit (aliases ^ body) in
  check_entry {|main : Word → Result
main n = N.suc n
|} natural [| 1; 3; 8 |];
  check_entry
    {|open import Agda.Builtin.Bool using (Bool; false; true)

Flag : Set
Flag = Bool

main : Word → Flag
main N.zero = false
main (N.suc _) = true
|}
    boolean [| 0; 1; 1 |];
  check_entry
    {|Operation : Set
Operation = Word → Result

Entry : Set
Entry = Operation

main : Entry
main n = N.suc (N.suc n)
|}
    natural [| 2; 4; 9 |];
  check_entry
    {|open import Agda.Builtin.Bool using (Bool; false; true)

Flag : Set
Flag = Bool

Operation : Set
Operation = Word → Flag

main : Operation
main N.zero = false
main (N.suc _) = true
|}
    boolean [| 0; 1; 1 |];
  check_entry
    {|Ty : Set → Set
Ty A = A

main : Ty N.Nat → Ty Word
main n = N.suc n
|}
    natural [| 1; 3; 8 |];
  check_entry
    {|open import Agda.Builtin.Bool using (Bool; false; true)

Unary : Set → Set → Set
Unary A B = A → B

main : Unary Word Bool
main N.zero = false
main (N.suc _) = true
|}
    boolean [| 0; 1; 1 |]

let bounded_distance () =
  {|series : N.Nat → N.Nat → N.Nat → N.Nat
series a d N.zero = 0
series a d (N.suc k) = N._+_ (N._*_ a d) (series (N._+_ a d) d k)
|}
  ^ main "series 0 x 2"
