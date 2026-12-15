(* Generated level equations and bounds compared with pinned Agda 2.8.0. *)
let run () =
  Test.describe "level differential" @@ fun it ->
  (* A linear congruential generator, so the cases do not depend on the
     standard library's [Random]. *)
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  let module Level = struct
    type t = Zero | Var of string | Suc of t | Max of t * t
  end in
  let rec print = function
    | Level.Zero -> "lzero"
    | Level.Var name -> name
    | Level.Suc level -> "(lsuc " ^ print level ^ ")"
    | Level.Max (left, right) -> "(" ^ print left ^ " ⊔ " ^ print right ^ ")"
  in
  (* A level over the variables in scope, built from lzero, lsuc, and ⊔. *)
  let rec level state variables depth =
    let atom () =
      match pick state (List.length variables + 1) with
      | 0 -> Level.Zero
      | k -> Level.Var (List.nth variables (k - 1))
    in
    if depth = 0 then atom ()
    else
      match pick state 5 with
      | 0 -> atom ()
      | 1 | 2 -> Level.Suc (level state variables (depth - 1))
      | _ ->
          Level.Max
            ( level state variables (depth - 1),
              level state variables (depth - 1) )
  in
  (* An equal level: commute, reassociate, distribute lsuc over ⊔, and add
     lzero or a copy of a part below it. *)
  let rec rewrite state level =
    match (pick state 6, level) with
    | 0, Level.Max (left, right) ->
        Level.Max (rewrite state right, rewrite state left)
    | 1, Level.Max (Level.Max (a, b), c) ->
        Level.Max (rewrite state a, Level.Max (rewrite state b, rewrite state c))
    | 2, Level.Suc (Level.Max (left, right)) ->
        Level.Max
          (Level.Suc (rewrite state left), Level.Suc (rewrite state right))
    | 3, _ -> Level.Max (rewrite state level, Level.Zero)
    | 4, Level.Suc inner -> Level.Max (rewrite state level, inner)
    | 5, _ -> Level.Max (level, level)
    | _, Level.Suc inner -> Level.Suc (rewrite state inner)
    | _, Level.Max (left, right) ->
        Level.Max (rewrite state left, rewrite state right)
    | _, (Level.Zero | Level.Var _) -> level
  in
  (* Sometimes a different level: one more lsuc, or another variable. *)
  let rec perturb state = function
    | Level.Var _ as level when pick state 2 = 0 -> Level.Suc level
    | Level.Var name -> Level.Var (if name = "a" then "b" else "a")
    | Level.Zero -> Level.Suc Level.Zero
    | Level.Suc inner ->
        if pick state 2 = 0 then inner else Level.Suc (perturb state inner)
    | Level.Max (left, right) ->
        if pick state 2 = 0 then Level.Max (perturb state left, right)
        else Level.Max (left, perturb state right)
  in
  let related state level =
    let equal = rewrite state (rewrite state level) in
    if pick state 3 = 0 then perturb state equal else equal
  in
  (* One declaration under the module parameters a, b, and c: a conversion
     between two universes, a data type or record whose fields must fit its
     sort, or an application that solves one or two level metavariables. *)
  let generate state =
    let closed () = level state [ "a"; "b"; "c" ] (1 + pick state 3) in
    let first = closed () in
    match pick state 6 with
    | 0 | 1 ->
        Printf.sprintf "  t : Set %s → Set %s\n  t X = X\n" (print first)
          (print (related state first))
    | 2 ->
        Printf.sprintf "  data W : Set %s where\n    w : Set %s → W\n"
          (print (related state (Level.Suc first)))
          (print first)
    | 3 ->
        Printf.sprintf "  data W (A : Set %s) : Set %s where\n    w : A → W A\n"
          (print first)
          (print (related state first))
    | 4 ->
        Printf.sprintf "  record W : Set %s where\n    field f : Set %s\n"
          (print (related state (Level.Max (Level.Suc first, closed ()))))
          (print first)
    | _ ->
        let two = pick state 2 = 0 in
        let metas = if two then [ "m"; "n" ] else [ "m" ] in
        let pattern =
          level state (metas @ [ "a"; "b"; "c" ]) (1 + pick state 3)
        in
        (* The pattern at closed levels, so that a solution exists. *)
        let second = closed () in
        let rec instance = function
          | Level.Var "m" -> first
          | Level.Var "n" -> second
          | (Level.Zero | Level.Var _) as level -> level
          | Level.Suc inner -> Level.Suc (instance inner)
          | Level.Max (left, right) -> Level.Max (instance left, instance right)
        in
        Printf.sprintf
          "  K : ∀ {%s : Level} → Set %s → Set\n\
          \  K _ = ⊤\n\
          \  t : Set %s → Set\n\
          \  t X = K X\n"
          (String.concat " " metas) (print pattern)
          (print (related state (instance pattern)))
  in
  let source name body =
    "module " ^ name
    ^ " where\n\
       open import Agda.Primitive\n\
       record ⊤ : Set where\n\
      \  constructor tt\n\
       module _ (a b c : Level) where\n" ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "L%d" i, generate state))
  in
  (* Pinned Agda 2.8.0's verdicts on the 1,500 cases from seed 1, in order:
     [A]ccepted or [R]ejected. *)
  let agda =
    "AAAAAAAAAAAAAAAARRRRARARARAAARRAAAAAAAAARARAAARAAAAAAAARAAAARRAAAAAARAAARRAAAARRAAARARARAAAAAAAARAAAARAAAAAAAAARARARAAAAARAAARARAARAAAARAARAAAAAAAARAARARARAAAAARAAAAARAAARAAAAAAAAAAAAAAAAARRARRARAARAAAAAAAAAAAARAAARAAARAAAAARAAARARRAARAAAARAARAARAAARRRAAAARAAAAARAAARAARRAAARRAARARAAAARRAAAARARAAAAARAARAAARAAAAARAAAAAAAAAAAAAAAAAAAAAARAAAAAARAAAAARAAARARAAAARAARAAAAAAAAAAARRAAAAAAAAARRARAAARAAAARARAAAAAAAAAAAAARAAARAAAAAAARARAAAAAAAAARAAAAARAAARAAAARAARAARRAAAAAARAAAAARAAAAAAAAARAAARAAAAAAAAAARAAAAAAAAAAAAAAARARAARAARAAAAAARAAARARAAAAAAAAAAARARAAAAAAAAAAARRAAAAAAAAAAAAAAARAAARAAAARAAAAARARRARARAAAAAAAAAAAAAARAAAAARAAAAAAARAAARARARARAAAAAAAAAAAAAAAAAAAAAAAARRARAAAARAAAAAAARAAAARARRAAAAAARARRAAAAARAARAAARARARAARRAARAAAAAAAAARRRAAAARARAARAAARAAAARAAAAAAARAAARAARARAAAAAAAAAAAARARRRAAAAAARARRARRAAAAARAARARARAARRAAAAAAAAAAAAAARAAAARAAARARAAARAAAAARAAAAARAAAAAARARAAAARAARAARARRAAAAAARRAAAARARRARRRARAARAAAAAARAARRAAAAAAAAAAAAAAARRAAARAARRAAAAAAAAAAARRAARARAAAAAARAAAAARAAAAAAAAAARRAAAARAARRARAAARARRRAAAAARRARAAAAAAAAARRAAAAAAAAARARAAARARAARRRARRAARRRAAAAAAAAAAAAARAAAAAAARAAARAAAAAAAAARRARRAARRRAAAAAARARAAAAAAARAAAAAAAAAAAAARAAAAAARAAAARAAAAAAAARAAAARAARAAAARRAARAARRAAAAAARAAAAAAAAAAAAAAAARARAAARARAARAARAAAARAAAARAAAAAAAAAAAAAAARARARAAAARARRRAAARRRRRARAAAAAAAAAAAAARRAAAARAARRAARRAARAARAAAAAAAAAAARAAARAAARAAAAAARAAAAAAAARRARAAARAAAARAARAAAARAAAAARAAAAARAAAAARAAAAAARAAAAAAAAAAAARARAAAARARAARRAAARAARAAAAAAAAAARARAARAAARRRARRRAARARRAAAAARAARRRAAAARRAAAAAAAAAARAAAAAAAAARAARARAAAAAAAAARAAARRR"
  in
  it "should decide generated level constraints as pinned Agda does" (fun () ->
      let cases = cases 1 1500 in
      Test.equal_string ~expected:"62024c9f77a45e27248ebf4ba038dba9"
        (Digest.to_hex
           (Digest.string (String.concat "\000" (List.map snd cases))));
      let disagree = ref [] in
      List.iteri
        (fun i (name, body) ->
          let expected = agda.[i] in
          let actual = verdict name body in
          if actual <> expected then
            disagree :=
              Printf.sprintf "L%d: agx %c, expected %c (Agda %c)\n%s" i actual
                expected agda.[i] body
              :: !disagree)
        cases;
      match List.rev !disagree with
      | [] -> ()
      | first :: _ as all ->
          Test.failf "%d cases changed; the first:\n%s" (List.length all) first);
  match Sys.getenv_opt "AGX_LEVEL_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_LEVEL_SEED") in
          let count = int_of_string (Sys.getenv "AGX_LEVEL_COUNT") in
          List.iter
            (fun (name, body) ->
              let channel =
                open_out_bin (Filename.concat directory (name ^ ".agda"))
              in
              output_string channel (source name body);
              close_out channel;
              Printf.printf "%s %c\n" name (verdict name body))
            (cases seed count))
  | None -> ()
