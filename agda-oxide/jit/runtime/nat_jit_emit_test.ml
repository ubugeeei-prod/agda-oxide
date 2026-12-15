let describe, assert_eq, require = Test.(describe, assert_eq, require)

module Nat_jit = Nat_jit_support_test.Nat_jit

let run () =
  describe "natural arenas" @@ fun it ->
  let check, prepare, main, both =
    Nat_jit_support_test.(check, prepare, main, both)
  in
  it "should lower enumerations to odd words" (fun () ->
      let prelude =
        {|data Light : Set where
  red amber green : Light
next : Light → Light
next red = green
next green = amber
next amber = red
duration : Light → N.Nat
duration red = 30
duration amber = 5
duration green = 25
-- The last arm takes the remaining word.
data Two : Set where
  one two : Two
weight : Two → N.Nat
weight one = 1
weight two = 2
pick : N.Nat → Two
pick N.zero = one
pick (N.suc _) = two
cycle : Light → N.Nat → N.Nat → N.Nat
cycle l acc N.zero = N._+_ acc (duration l)
cycle l acc (N.suc n) = cycle (next l) (N._+_ acc (duration l)) n
|}
      in
      let light n =
        let durations = [| 30; 25; 5 |] in
        let total = ref 0 in
        for k = 0 to n - 1 do
          total := !total + durations.(k mod 3)
        done;
        !total + durations.(n mod 3)
      in
      List.iter
        (fun (body, reference) ->
          both (prelude ^ body) (fun code ->
              for n = 0 to 300 do
                assert_eq ~expected:(Ok (reference n)) (Nat_jit.call code n)
              done))
        [
          (main "cycle red 0 x", light);
          ( main "N._+_ (weight (pick x)) (duration (next (next red)))",
            fun n -> (if n = 0 then 1 else 2) + 5 );
        ];
      (* A fold over a list spine needs the explicit stack of decision
         1338's third slice. *)
      match
        prepare true
          (prelude
         ^ "data L : Set where\n\
           \  nil : L\n\
           \  cons : N.Nat → L → L\n\
            size : L → N.Nat\n\
            size nil = 0\n\
            size (cons _ l) = N.suc (size l)\n" ^ main "size (cons x nil)")
      with
      | Error (Scalar.Unsupported_entry _) -> ()
      | _ -> Test.fail "compiled a constructor with fields");
  it "should allocate data in an arena and walk it in loops" (fun () ->
      let prelude =
        {|open import Agda.Builtin.List using (List; []; _∷_)
build : N.Nat → List N.Nat → List N.Nat
build N.zero acc = acc
build (N.suc k) acc = build k (k ∷ acc)
total : N.Nat → List N.Nat → N.Nat
total acc [] = acc
total acc (x ∷ xs) = total (N._+_ acc x) xs
-- Only the arm of an odd element allocates.
keep : N.Nat → N.Nat → List N.Nat → List N.Nat
keep N.zero x acc = acc
keep (N.suc _) x acc = x ∷ acc
odds : List N.Nat → List N.Nat → List N.Nat
odds acc [] = acc
odds acc (x ∷ xs) = odds (keep (N.mod-helper 0 1 x 1) x acc) xs
length : N.Nat → List N.Nat → N.Nat
length acc [] = acc
length acc (_ ∷ xs) = length (N.suc acc) xs
data Shape : Set where
  point : Shape
  square : N.Nat → Shape
  box : N.Nat → N.Nat → Shape
area : Shape → N.Nat
area point = 0
area (square s) = N._*_ s s
area (box w h) = N._*_ w h
shape : N.Nat → Shape
shape N.zero = point
shape (N.suc N.zero) = square 7
shape (N.suc (N.suc k)) = box k 3
|}
      in
      let checked body = prelude ^ body in
      List.iter
        (fun (body, reference, limit) ->
          both (checked body) (fun code ->
              for n = 0 to limit do
                assert_eq ~expected:(Ok (reference n)) (Nat_jit.call code n)
              done;
              require
                (Result.is_ok (Nat_jit.batch code (Array.init 64 Fun.id)))
                "batch over one arena"))
        [
          (main "total 0 (build x [])", (fun n -> n * (n - 1) / 2), 2000);
          (main "length 0 (odds [] (build x []))", (fun n -> n / 2), 1300);
          ( main "area (shape x)",
            (fun n -> if n = 0 then 0 else if n = 1 then 49 else (n - 2) * 3),
            300 );
        ];
      (* A small arena runs out on the selected path, in both evaluators. *)
      let program native =
        let source = check (checked (main "total 0 (build x [])")) in
        Result.get_ok
          (Nat_jit.prepare ~native ~arena:1024 source
             ~entry:(Check.Hir.global_count source - 1))
      in
      List.iter
        (fun native ->
          let code = program native in
          assert_eq ~expected:(Ok 435) (Nat_jit.call code 30);
          assert_eq ~expected:(Error (Scalar.Limit "natural arena exhausted"))
            (Nat_jit.call code 100))
        [ false; true ];
      require
        (Result.is_error
           (Nat_jit.prepare ~arena:1000
              (check (main "x"))
              ~entry:(Check.Hir.global_count (check (main "x")) - 1)))
        "accepted an arena that is not a power of two");
  it "should carry 63 loop words alongside fuel and the arena top" (fun () ->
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
      let checked = check body in
      let entry = Check.Hir.global_count checked - 1 in
      let run native =
        let code =
          Result.get_ok (Nat_jit.prepare ~native ~arena:128 checked ~entry)
        in
        assert_eq
          ~expected:(Ok [| 7; 8; 8 |])
          (Nat_jit.batch code [| 0; 1; 4 |]);
        assert_eq ~expected:(Error (Scalar.Limit "natural arena exhausted"))
          (Nat_jit.call code 20);
        Nat_jit.code_size code > 0
      in
      assert_eq ~expected:false (run false);
      let identity = Result.get_ok (prepare true (main "x")) in
      assert_eq ~expected:(Nat_jit.code_size identity > 0) (run true);
      let object_code = Nat_jit.object_code ~max_bytes:max_int checked ~entry in
      require (Result.is_ok object_code) "could not emit the wide-loop object");
  it "should compile eight wide loops with one shared fuel budget" (fun () ->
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
      let checked = check body in
      let entry = Check.Hir.global_count checked - 1 in
      let run native =
        let code =
          match Nat_jit.prepare ~native checked ~entry with
          | Ok code -> code
          | Error
              ( Scalar.Unsupported_entry message
              | Limit message
              | Backend_error message ) ->
              Test.fail message
        in
        let inputs = [| 0; 1; 5; 512 |] in
        assert_eq ~expected:(Ok inputs) (Nat_jit.batch code inputs);
        assert_eq
          ~expected:(Error (Scalar.Limit "natural recursion budget exhausted"))
          (Nat_jit.batch code [| 0; 513 |]);
        Nat_jit.code_size code > 0
      in
      assert_eq ~expected:false (run false);
      let identity = Result.get_ok (prepare true (main "x")) in
      assert_eq ~expected:(Nat_jit.code_size identity > 0) (run true);
      let object_code = Nat_jit.object_code ~max_bytes:max_int checked ~entry in
      require (Result.is_ok object_code) "could not emit the eight-loop object");
  it "should emit a wide branch schedule with the object input guard" (fun () ->
      let fields = List.init 28 (fun i -> "f" ^ string_of_int i) in
      let pack first =
        "pack " ^ String.concat " " (first :: List.init 27 (fun _ -> "0"))
      in
      let state = ref "a" in
      for _ = 1 to 7 do
        state := "choose n false (" ^ !state ^ ") b"
      done;
      let checked =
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
      in
      let entry = Check.Hir.global_count checked - 1 in
      List.iter
        (fun native ->
          let code = Result.get_ok (Nat_jit.prepare ~native checked ~entry) in
          assert_eq
            ~expected:(Ok [| 0; 42; 42; 3; 4; 42 |])
            (Nat_jit.batch code [| 0; 1; 2; 3; 4; 585 |]);
          assert_eq
            ~expected:
              (Error (Scalar.Limit "natural recursion budget exhausted"))
            (Nat_jit.batch code [| 0; 586 |]))
        [ false; true ];
      let object_code = Nat_jit.object_code ~max_bytes:max_int checked ~entry in
      require (Result.is_ok object_code) "could not emit the guarded object");
  it "should select all 63 state words across eight tail loops" (fun () ->
      let fields = List.init 30 (fun i -> "f" ^ string_of_int i) in
      let pack first =
        "pack " ^ String.concat " " (first :: List.init 29 (fun _ -> "0"))
      in
      let state = ref "a" in
      for _ = 1 to 8 do
        state := "choose n false 0 (" ^ !state ^ ") b"
      done;
      let checked =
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
      in
      let entry = Check.Hir.global_count checked - 1 in
      List.iter
        (fun native ->
          let code =
            match Nat_jit.prepare ~native checked ~entry with
            | Ok code -> code
            | Error
                ( Scalar.Unsupported_entry message
                | Limit message
                | Backend_error message ) ->
                Test.fail message
          in
          assert_eq
            ~expected:(Ok [| 0; 42; 42; 3; 4; 512 |])
            (Nat_jit.batch code [| 0; 1; 2; 3; 4; 512 |]);
          assert_eq
            ~expected:
              (Error (Scalar.Limit "natural recursion budget exhausted"))
            (Nat_jit.batch code [| 0; 513 |]))
        [ false; true ];
      let object_code = Nat_jit.object_code ~max_bytes:max_int checked ~entry in
      require (Result.is_ok object_code) "could not emit the full-width object")
