let describe = Test.describe

(* Generated call graphs compared with pinned Agda 2.8.0. *)
let run_differential () =
  describe "termination differential" @@ fun it ->
  (* A linear congruential generator, so the cases do not depend on the
     standard library's [Random]. *)
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  (* One to three functions f0… over ℕ of one or two arguments, defined in
     one mutual block. Each splits its arguments by one of a few covering
     shapes, and each right-hand side calls functions of the block with
     arguments built from the pattern variables. *)
  let generate state =
    let functions = 1 + pick state 3 in
    let arity = Array.init functions (fun _ -> 1 + pick state 2) in
    (* The clause shapes of a function: each clause is its patterns and the
       variables they bind. *)
    let shapes f =
      let rest = if arity.(f) = 2 then [ ("y", [ "y" ]) ] else [] in
      let with_rest patterns =
        List.map
          (fun (pattern, bound) ->
            let tail = List.map fst rest in
            (pattern :: tail, bound @ List.concat_map snd rest))
          patterns
      in
      match pick state (if arity.(f) = 2 then 5 else 3) with
      | 0 -> with_rest [ ("x", [ "x" ]) ]
      | 1 -> with_rest [ ("zero", []); ("(suc x)", [ "x" ]) ]
      | 2 ->
          with_rest
            [ ("zero", []); ("(suc zero)", []); ("(suc (suc x))", [ "x" ]) ]
      | 3 -> [ ([ "x"; "zero" ], [ "x" ]); ([ "x"; "(suc y)" ], [ "x"; "y" ]) ]
      | _ ->
          [
            ([ "zero"; "y" ], [ "y" ]);
            ([ "(suc x)"; "zero" ], [ "x" ]);
            ([ "(suc x)"; "(suc y)" ], [ "x"; "y" ]);
          ]
    in
    let rec expression bound depth =
      let variable () =
        match bound with
        | [] -> "zero"
        | _ -> List.nth bound (pick state (List.length bound))
      in
      if depth = 0 then match pick state 4 with 0 -> "zero" | _ -> variable ()
      else
        match pick state 8 with
        | 0 -> variable ()
        | 1 -> "zero"
        | 2 -> "(suc " ^ expression bound (depth - 1) ^ ")"
        | 3 ->
            "("
            ^ expression bound (depth - 1)
            ^ " + "
            ^ expression bound (depth - 1)
            ^ ")"
        | _ ->
            let g = pick state functions in
            (* Mostly pattern variables, so that many calls decrease. *)
            let argument () =
              match pick state 10 with
              | 0 | 1 | 2 | 3 | 4 | 5 -> variable ()
              | 6 -> "zero"
              | 7 -> "(suc " ^ variable () ^ ")"
              | _ -> expression bound (depth - 1)
            in
            let arguments = List.init arity.(g) (fun _ -> argument ()) in
            "(f" ^ string_of_int g ^ " " ^ String.concat " " arguments ^ ")"
    in
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    let mutual = pick state 2 = 0 in
    let indent = if mutual then "  " else "" in
    if mutual then add "mutual\n";
    let signature f =
      Printf.sprintf "%sf%d : %sℕ\n" indent f
        (String.concat "" (List.init arity.(f) (fun _ -> "ℕ → ")))
    in
    if not mutual then
      for f = 0 to functions - 1 do
        add (signature f)
      done;
    for f = 0 to functions - 1 do
      if mutual then add (signature f);
      let rec clauses = function
        | [] -> ()
        | (patterns, bound) :: rest ->
            add
              (Printf.sprintf "%sf%d %s = %s\n" indent f
                 (String.concat " " patterns)
                 (expression bound (1 + pick state 3)));
            clauses rest
      in
      clauses (shapes f)
    done;
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude ^ body
  in
  (* [A]ccepted, rejected for [T]ermination, or rejected for an [O]ther
     reason. *)
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error (diagnostic : Check.diagnostic) ->
        if Test.contains diagnostic.message "termination checking failed" then
          'T'
        else 'O'
  in
  it "should check two decreasing positions across a large mutual block"
    (fun () ->
      let block loop =
        let source = Buffer.create 8192 in
        let add fmt = Printf.bprintf source fmt in
        add
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Tag : Set where
  t₀ t₁ t₂ t₃ : Tag
mutual
|};
        for i = 0 to 31 do
          add "  f%d : Nat → Nat → Tag → Nat\n" i
        done;
        for i = 0 to 31 do
          add "  f%d zero _ _ = zero\n" i;
          add "  f%d (suc n) zero _ = zero\n" i;
          List.iteri
            (fun j t ->
              let target, args =
                if loop && i = 0 && j = 0 then (0, "(suc n) (suc m)")
                else
                  ( (i + j + 1) mod 32,
                    if j = 0 then "n (suc (suc m))" else "(suc n) m" )
              in
              add "  f%d (suc n) (suc m) %s = f%d %s %s\n" i t target args t)
            [ "t₀"; "t₁"; "t₂"; "t₃" ]
        done;
        Buffer.contents source
      in
      Source_cases.accepts ~bare:true (block false);
      Source_cases.rejects ~bare:true (block true)
        "termination checking failed for f0");
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "T%d" i, generate state))
  in
  (* Pinned Agda 2.8.0's verdicts on the 1,500 cases from seed 1, in order:
     [A]ccepted or rejected for [T]ermination. No case is rejected for another
     reason. *)
  let agda =
    "TTATATATTTTTATTTATTTTTATTTTTATTTTTATATTTTTTTTTTATAATTTAAAATTATTTATATAATATTATTTAATTTATTTAATATTTTTATATTTTTATATTATAAATATTTTATAATTTATTTTTAAATTATTATATTAATTTTATATTTTTTTTTTTTTTTATTTATTTTTTATTATTTTTTTTTTTATATATTTTAAATTATTTTTTTATTTTATTTTTATTTTTATTATTTAATAAAATTATTATATTTATTATATATAAAATATTTTATTATAAATAATAATTAAAAAATTTTTTTAAATTAATTATTAATATATATTATTTTTAAATAATAATTATAATTATTTTTTTTTTATTATTTTTTTTATATTATTTTATTTTTATTTTATTATTTTTTATATATATATATTTTTATATATATATTTAATTAATTATTTTTTTATTTTATTTTTTATATAATAAATAATTATATTTTTTTTTAAATTTTTTTTTTTTTTTTATTTAATATTTTTAATATTTTAATTATTTTTAATTTTTATTTTTATATTATAAATTATTAAATTAATTTATATTATTTATTTTAATTTTTATATAAAAAATTTTTTTTTTTTTTTAATAAATTAATTTATTTTTTTTTTTTATTTTATTTTTTTTAATATTTTTTATAATAATTTTATAATTTTTTTATTTTTATATTTTTTTTTTTTATAAATAATTTTTTATTTTTTAATTTTTTATTTTAATATATTTTAATTTTTTATTTATATTTTAATTTTATAATTATATTTTTTTAATATTATTTTTATAAAATTTATATTTAATTATAATATAAATTAAAAATTTTTTATTTTTTATAATATTATATTATTAAATTTATTTTATATATTTTTATTTTTTTATTTTTTTTTATAATAAATAATTATTTATTTTATTTTTTATATATTATTTTTAATTTTATTTTATATATTAATTATTATTTTATTTAATATTTTTATTTTTTTTATTTTTATATATAATTTTTTTATTTTATATTTTTAATTTTTAATAAATTATAATTTATATATTTTTTAATTTTTAATTTTTTTATTTTTTATAAATATTTTTTTTTAAAATATTATTTATTATTTTATTTTTTTAATTTTTTATAAATATTTATTTTTTTTAATTTTTAATTTATTTTATTTTATAATTTTTTTTTTTTTAATTTTTTATAATATTTTTTATTTTTAATTATATTATTAATATTTATTTATTATTTATTTTTTAAATTTATAAATTTTTTTATTTATATTATATTTTTTTATTATTATTATTTATTAAATTATTTTTAAAAATTTTTATATTTTTAATTTTTTTTTATATTTTAATTAATTTTATATTTTTTTTATATTATAATATTATATATTTAAATTATTTTTATATTTTATTTTAAATTATTTTTAATTTATATATTATTTTATAATATTTTTTATTTTTTTTTTTATTTTTAT"
  in
  (* Cases agx decides differently: none. *)
  let accepted_by_agx = [] and rejected_by_agx = [] in
  it "should decide generated call graphs as pinned Agda does" (fun () ->
      let cases = cases 1 1500 in
      Test.equal_string ~expected:"e5c2ecc59d0598828a979aa6024ed7b1"
        (Digest.to_hex
           (Digest.string (String.concat "\000" (List.map snd cases))));
      (* The cases where agx differs from Agda, by the verdict agx gives. *)
      let differing verdict =
        List.concat
          (List.mapi
             (fun i (name, body) ->
               let actual = verdict name body in
               if actual <> agda.[i] then [ (i, actual, body) ] else [])
             cases)
      in
      let found = differing verdict in
      let indices wanted =
        List.filter_map
          (fun (i, actual, _) -> if actual = wanted then Some i else None)
          found
      in
      let show list = String.concat "; " (List.map string_of_int list) in
      if
        indices 'A' <> accepted_by_agx
        || indices 'T' <> rejected_by_agx
        || List.length found
           <> List.length accepted_by_agx + List.length rejected_by_agx
      then
        Test.failf
          "agx now accepts [%s] and rejects [%s] against Agda; the first case:\n\
           %s"
          (show (indices 'A'))
          (show (indices 'T'))
          (match found with (_, _, body) :: _ -> body | [] -> ""));
  match Sys.getenv_opt "AGX_TERMINATION_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_TERMINATION_SEED") in
          let count = int_of_string (Sys.getenv "AGX_TERMINATION_COUNT") in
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

let () =
  Termination_compare_test.run ();
  Termination_matrix_test.run ();
  Termination_inline_test.run ();
  Termination_terms_test.run ();
  Shared_visits_test.run ();
  Termination_reachability_test.run ();
  Termination_members_test.run ();
  Termination_guard_test.run ();
  Termination_group_test.run ();
  Termination_projections_test.run ();
  Termination_paths_test.run ();
  Termination_expansion_test.run ();
  Termination_shape_test.run ();
  Termination_reduction_test.run ();
  Termination_calls_test.run ();
  Termination_branches_test.run ();
  run_differential ()
