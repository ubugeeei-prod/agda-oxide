(* Generated interval expressions under a path, compared with pinned Agda
   2.8.0. *)
let run () =
  Test.describe "interval differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  let module E = struct
    type t =
      | Zero
      | One
      | Var of string
      | Neg of t
      | Min of t * t
      | Max of t * t
  end in
  let rec render : E.t -> string = function
    | Zero -> "i0"
    | One -> "i1"
    | Var v -> v
    | Neg a -> "(~ " ^ render a ^ ")"
    | Min (a, b) -> "(" ^ render a ^ " ∧ " ^ render b ^ ")"
    | Max (a, b) -> "(" ^ render a ^ " ∨ " ^ render b ^ ")"
  in
  let rec random state variables depth : E.t =
    match if depth = 0 then pick state 2 else pick state 6 with
    | 0 -> Var (List.nth variables (pick state (List.length variables)))
    | 1 ->
        if pick state 3 = 0 then if pick state 2 = 0 then Zero else One
        else Var (List.nth variables (pick state (List.length variables)))
    | 2 | 3 -> Neg (random state variables (depth - 1))
    | 4 ->
        Min
          ( random state variables (depth - 1),
            random state variables (depth - 1) )
    | _ ->
        Max
          ( random state variables (depth - 1),
            random state variables (depth - 1) )
  in
  (* One law of De Morgan algebras applied at the root, or, when [sound] is
     false, one step that is not a law: ∧ for ∨, a dropped negation, a
     variable renamed, or a ∧ ~ a = i0 and a ∨ ~ a = i1. *)
  let step state variables sound (a : E.t) : E.t =
    let other () = random state variables 1 in
    if sound then
      match (pick state 12, a) with
      | 0, Min (b, c) -> Min (c, b)
      | 0, Max (b, c) -> Max (c, b)
      | 1, _ -> Neg (Neg a)
      | 2, Neg (Min (b, c)) -> Max (Neg b, Neg c)
      | 2, Neg (Max (b, c)) -> Min (Neg b, Neg c)
      | 3, _ -> Min (a, a)
      | 4, _ -> Max (a, a)
      | 5, _ -> Max (a, Min (a, other ()))
      | 6, _ -> Min (a, Max (a, other ()))
      | 7, Min (b, Max (c, d)) -> Max (Min (b, c), Min (b, d))
      | 7, Max (b, Min (c, d)) -> Min (Max (b, c), Max (b, d))
      | 8, _ -> Min (a, One)
      | 9, _ -> Max (Zero, a)
      | 10, Zero -> Min (other (), Zero)
      | 10, One -> Max (One, other ())
      | 11, Neg Zero -> One
      | 11, Neg One -> Zero
      | 11, Neg (Neg b) -> b
      | _ -> Min (a, a)
    else
      match (pick state 6, a) with
      | 0, Min (b, c) -> Max (b, c)
      | 0, Max (b, c) -> Min (b, c)
      | 1, Neg b -> b
      | 2, Var v -> Var (List.find (fun w -> w <> v) (List.rev variables))
      | 3, _ -> Min (a, Neg a)
      | 4, Min (b, Neg c) when b = c -> Zero
      | 4, Max (b, Neg c) when b = c -> One
      | 5, _ -> Max (a, Neg a)
      | _ -> Neg a
  in
  let rec value env : E.t -> bool = function
    | Zero -> false
    | One -> true
    | Var v -> List.assoc v env
    | Neg a -> not (value env a)
    | Min (a, b) -> value env a && value env b
    | Max (a, b) -> value env a || value env b
  in
  let variables = [ "i"; "j"; "k" ] in
  let generate state =
    let buffer = Buffer.create 512 in
    for d = 0 to pick state 4 do
      let line format =
        Printf.ksprintf (fun s -> Buffer.add_string buffer (s ^ "\n")) format
      in
      match pick state 4 with
      | 0 | 1 ->
          (* An equation between two expressions, the second obtained by
             up to three steps, one of them unsound one time in three. *)
          let a = random state variables 3 in
          let unsound = pick state 3 = 0 in
          let steps = 1 + pick state 3 in
          let bad = pick state steps in
          let b = ref a in
          for s = 0 to steps - 1 do
            b := step state variables (not (unsound && s = bad)) !b
          done;
          line "e%d : (i j k : I) → p %s ≣ p %s" d (render a) (render !b);
          line "e%d i j k = refl" d
      | 2 ->
          (* A closed expression at an endpoint. *)
          let a = random state [ "i0" ] 3 in
          let a = if a = Var "i0" then E.Zero else a in
          let at_one = value [ ("i0", false) ] a in
          let endpoint = if pick state 4 = 0 then not at_one else at_one in
          line "c%d : p %s ≣ %s" d (render a) (if endpoint then "y" else "x");
          line "c%d = refl" d
      | _ ->
          (* A path whose boundary Agda checks: p (e i) is a path from x to
             y when e is i0 at i0 and i1 at i1. *)
          let a = random state [ "i" ] 3 in
          let forward = pick state 2 = 0 in
          line "q%d : %s" d (if forward then "x ≡ y" else "y ≡ x");
          line "q%d i = p %s" d (render a)
    done;
    Buffer.contents buffer
  in
  let source name body =
    "{-# OPTIONS --cubical #-}\nmodule " ^ name ^ " where\n"
    ^ {|open import Agda.Primitive.Cubical
  renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Equality renaming (_≡_ to _≣_)
module _ {A : Set} {x y : A} (p : x ≡ y) where
|}
    ^ String.concat ""
        (List.map
           (fun l -> if l = "" then "" else "  " ^ l ^ "\n")
           (String.split_on_char '\n' body))
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "C%d" i, generate state))
  in
  match Sys.getenv_opt "AGX_INTERVAL_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_INTERVAL_SEED") in
          let count = int_of_string (Sys.getenv "AGX_INTERVAL_COUNT") in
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
        "RARRARAAAAAARARRARRRARARRARARRRRRRARARRARRARARRRAAARRARAAAARRAARARARAARRRAARRARRRARRRARRARRRRAAARRAARAAARRARRRAARAARRARAARRAARRARRRRRRARRRRAARARRARRRARRRRRARAARRRRRRRRRRRRRRRRARRRARRARRRRARRARRRARARAARRARRRAARAAARRAAAARRRARRRRAARRAARARRRARARARRARRRRRRRRARAARRRRAAARAARARRARRARAAARAARRARRRRARARAARAARARRRAARRRRRARRARRRRRRAAARRRAARRARRRRRRAAAARRRRRRAARRAARAARRARRAAAARRRRARRRARRARARARRRRARRRRRRARRRRARRAAARAARRRAARRAARRRRAAARRARARRAAARRARARRARRRAARRRARRRRAARRRARAARRARRRRRRARAARRARARRAARRRRRARRAARRRARRRRRARRRARRARARARRAARAAARRARRRRRRRRRRAARRRRRARARRRARRRRARRRRRRRRARARAAAARRAAAARARAAAAARRRARRRRRRRRAARAARRRRRRARAAARARARRRRARRARARRAARRARRARRRARAARRRARRAARARARRRARAARAARRARRRRRRRAARARRRAAARARRRRRRRRRRAARARRRRRRARARRRARRRRAAARAAARRRARRRRRRARRARRRARRARRRRAARRRRRRRARARRRRRRRRRAAARRARARRAARARARARRAARRRRARARAARRRRARRARRRRRRRARRARAARRRRRARARRRRRARRRRRRRARARRARRRRAAARARRRRARRRAARARARRRRARRRARRRRARRRRRAARAARRRRRRRRRRRRARRRARRRRARRRRRRRRRRARRRRARARRRAARRRRRRAAARRRARARAARARAARRRRRAARAARRAARRRRARAARRRRRRAAAARRAARRRARARAARRARAARRRRARARRAARRAARRAARRRARARARRAARRRAAAAARRRRRARRRAAAARRRRRRRRRARARRARRAARAARRRARRARRARRRARRRRRRAARRRRARAARRAARARRRRARARAARRRRRARRRARARRARRAARARRARRAARARRRRRARARRRRRRRARRRARARRARRARARRRAARRRRRAARRRRRRARRAARARRARRRRRRRRRRRRRRRARRAARRRRARRRAARRARRAARRARAAARAAAARARRRRRRAARRRARARRARRAARRAARRARRRRAAARRRRAAARARARARRRARRRRRARRRRAARRRARARRRARARRAAARRARRRRARRRAARRARRRRRRRRAARAAAARRAARRRRRARARRRARRARARARARRRARRRRAARARRRARRRARRARRAARRRRRRRRAARAARRRRARRAARRRRRARRRARARRAAAARRARARAARRARRRRRRAAAAARRRRRRRAARARRRRRAAARRRARRARRARRRRRRRRAAARARAARRARAAAARARRAARARRARARARRRRRRRARRARRARRRRRRRRRRARRRRRRRRARRAARRRAARRRRRRARRRRRRRRRRRARAARARAARRRARARRARRAARARAAAARRRRRAARRAAARRRRRAAARARRRRARARARRRRARRAARRRAARRAARRRRRRARRAARAARAAAARRAARRRRRARAARAAAARRARARRRRRRAAARRAARARRARAAARRARARRAARRAARRRARRRRARRARRRRRRRAAARRRRRRRRARRRRAAARAAARRARRARRRRARRRRRRRRRRAARARAAAAARARRRARRRRRRRRAARRRAARRRRRARAARRRARRAARARARRRRARRRRRRRRRRRRRRRARRRRARRRRARARRRRRRRAAARRARAARRRAARARARRAAARAARRRRARRARRRRARRRARAARRAAARRAAARRARAARRRAAARRARRRRRRRRRRRRAARRRRARRRARRRRRRARRRARARAAARRRRRRRRRRRRRRARARRRRRRRARRARRRARARARRRRAARAARRRRAARRAARRRRARRRRARRRRRRRARRRRRRARARARRRAARARAARRAAARRRRAARAAAARARAAARARRARRRAARRRAAARAARRRRRRRRRRRARRRARARAAARRRRARAAARRAARAAARRARARRRARRRRARAARRRRRARRRRAAARRRRAARRRARRRRRARRAAARAAARRRARRRRRRARRRRRRARARRRRRARRRARRRRRARRRAAAAARRARRRRARRARRRARRRRRRRRRRRARAAAAARRARAAAARRRRARRRRRRRRRRRARRRARRAARRRARARRAARRRARRARRARRARAARRAARAAARRRAARARARRRRAAARRRRRARRARARARRRRRRRARRRAAARAARAARARARRAAARRAARARRARRRAAAAAARRRRRRARARRRRRARRRRRRRRRRRRRRRRARRRARAARARRARARRRRRRRAAARRRARAARRARARRRRARARAARARAAARRRRARRRRRRARARRAAAAARRRARARRARRARAARARARARRARRRARRRRRARARRAARRRARRAAARRARRRARRARARAARARRARRRRRRAAARRRRRRRRRARRRRRARAARRRRRRAARARRARRARRRRARRRRAAARRRRRRAAARAAARRRARARRARRARARRARRAARARAARRRRRARRARRRRARRARRARRRRAAARRRRRRARRRRARRRRARAARAAAAARRRRAAAARARRRRRAARARAARRRRRRRRARAAAARRARRRRRRRRRRRARRAAARRRRRAARARRRRARARRRARRAARRRARRARRAAARRRAAARARARARARRRRARRRRARARAAARRRAARRARARAAAARRRRRRRRRARRRRRRRRAARRRRARARRARAAARRAR"
      in
      it "should compare generated interval expressions as pinned Agda does"
        (fun () ->
          let cases = cases 1 3000 in
          Test.equal_string ~expected:"4195f54f5369ddf2dbf7d2a5ff42d0ec"
            (Digest.to_hex
               (Digest.string (String.concat "\000" (List.map snd cases))));
          let disagree = ref [] in
          List.iteri
            (fun i (name, body) ->
              let actual = verdict name body in
              if actual <> agda.[i] then
                disagree :=
                  Printf.sprintf "C%d: agx %c, Agda %c\n%s" i actual agda.[i]
                    body
                  :: !disagree)
            cases;
          match List.rev !disagree with
          | [] -> ()
          | first :: _ as all ->
              Test.failf "%d cases disagree; the first:\n%s" (List.length all)
                first)
