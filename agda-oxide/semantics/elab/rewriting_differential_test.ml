(* Generated rewrite rules and uses, compared with pinned Agda 2.8.0. A term
   is a variable, [zero], a successor, a literal, or a symbol applied to
   arguments. *)
type term =
  | Var of string
  | Zero
  | Suc of term
  | Lit of int
  | App of string * term list

let run () =
  Test.describe "rewriting differential" @@ fun it ->
  (* A linear congruential generator, so the cases do not depend on the
     standard library's [Random]. *)
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  (* Postulates [f], [h], and [c]; functions [g] and [k] that split their
     first argument; the builtin [_+_]; and [suc], whose rules agx refuses. *)
  let symbols =
    [| ("f", 2); ("h", 1); ("c", 0); ("g", 2); ("k", 1); ("+", 2) |]
  in
  let arity name =
    snd
      (Array.get symbols
         (Array.find_index (fun (s, _) -> s = name) symbols |> Option.get))
  in
  let rec show = function
    | Var name -> name
    | Zero -> "zero"
    | Lit n -> string_of_int n
    | Suc t -> "(suc " ^ show t ^ ")"
    | App ("+", [ l; r ]) -> "(" ^ show l ^ " + " ^ show r ^ ")"
    | App (name, []) -> name
    | App (name, arguments) ->
        "(" ^ name ^ " " ^ String.concat " " (List.map show arguments) ^ ")"
  in
  let top = function
    | (Suc _ | App (_, _ :: _)) as t ->
        let s = show t in
        String.sub s 1 (String.length s - 2)
    | t -> show t
  in
  (* A reference reducer: clauses first, then the rules of the head, newest
     first, matched by syntax. It only chooses plausible right-hand sides;
     Agda decides each case. *)
  let rec canonical = function
    | Lit 0 -> Zero
    | Lit n -> Suc (canonical (Lit (n - 1)))
    | Suc t -> Suc (canonical t)
    | App (s, ts) -> App (s, List.map canonical ts)
    | t -> t
  in
  let normalise rules term =
    let fuel = ref 200 in
    let rec matches bound pattern t =
      match (pattern, t) with
      | Var x, _ -> (
          match List.assoc_opt x !bound with
          | Some u -> u = t
          | None ->
              bound := (x, t) :: !bound;
              true)
      | Zero, Zero -> true
      | Suc p, Suc t -> matches bound p t
      | App (s, ps), App (s', ts) when s = s' && List.length ps = List.length ts
        ->
          List.for_all2 (matches bound) ps ts
      | _ -> false
    in
    let rec subst bound = function
      | Var x -> (
          match List.assoc_opt x bound with Some t -> t | None -> Var x)
      | Suc t -> Suc (subst bound t)
      | App (s, ts) -> App (s, List.map (subst bound) ts)
      | t -> t
    in
    let rec size = function
      | Suc t -> 1 + size t
      | App (_, ts) -> List.fold_left (fun n t -> n + size t) 1 ts
      | _ -> 1
    in
    let rec norm t =
      decr fuel;
      if !fuel <= 0 then t
      else
        match t with
        | Suc t -> Suc (norm t)
        | App (s, ts) -> step s (List.map norm ts)
        | t -> t
    and step s ts =
      decr fuel;
      match (s, ts) with
      | _ when !fuel <= 0 -> App (s, ts)
      | ("g" | "+"), [ Zero; y ] -> y
      | ("g" | "+"), [ Suc x; y ] -> Suc (step s [ x; y ])
      | "k", [ Zero ] -> Zero
      | "k", [ Suc x ] -> Suc (Suc (step s [ x ]))
      | _ ->
          let t = App (s, ts) in
          let rec try_rules = function
            | [] -> t
            | (lhs, rhs) :: rest ->
                let bound = ref [] in
                if matches bound lhs t then
                  let reduct = subst !bound rhs in
                  (* Rules that copy variables can grow a term
                     exponentially; stop at a small size. *)
                  if size reduct > 40 then (
                    fuel := 0;
                    t)
                  else norm reduct
                else try_rules rest
          in
          if !fuel <= 0 then t else try_rules rules
    in
    norm (canonical term)
  in
  let generate state =
    let buffer = Buffer.create 1024 in
    let add = Buffer.add_string buffer in
    let rules = ref [] in
    let rule_count = 1 + pick state 3 in
    (* One pragma for all the rules, which Agda checks before adding any. *)
    let together = pick state 3 = 0 in
    for r = 0 to rule_count - 1 do
      (* Under a module parameter [p], a variable of the rule's context that
         its telescope does not list. *)
      let parameter = pick state 8 = 0 && not together in
      let fresh = ref 0 and bound = ref [] in
      let variable () =
        if parameter && pick state 4 = 0 then Var "p"
        else if !bound <> [] && pick state 6 = 0 then
          Var (List.nth !bound (pick state (List.length !bound)))
        else
          let name = "x" ^ string_of_int !fresh in
          incr fresh;
          bound := !bound @ [ name ];
          Var name
      in
      let rec pattern depth =
        match pick state 10 with
        | 0 | 1 | 2 | 3 | 4 -> variable ()
        | 5 -> Zero
        | 6 -> Lit (pick state 3)
        | 7 when depth > 0 -> Suc (pattern (depth - 1))
        | (8 | 9) when depth > 0 ->
            let name, n = symbols.(pick state (Array.length symbols)) in
            App (name, List.init n (fun _ -> pattern (depth - 1)))
        | _ -> variable ()
      in
      let lhs =
        match pick state 40 with
        | 0 -> variable ()
        | 1 -> Suc (pattern 1)
        | _ ->
            let name, n = symbols.(pick state (Array.length symbols)) in
            App (name, List.init n (fun _ -> pattern 1))
      in
      let telescope = ref !bound in
      if pick state 8 = 0 then telescope := !telescope @ [ "u" ];
      let rec rhs depth =
        let variables =
          (if parameter then [ "p" ] else [])
          @ !telescope
          @ if pick state 10 = 0 then [ "u" ] else []
        in
        match pick state 6 with
        | (0 | 1) when variables <> [] ->
            Var (List.nth variables (pick state (List.length variables)))
        | 2 -> Lit (pick state 3)
        | 3 when depth > 0 -> Suc (rhs (depth - 1))
        | (4 | 5) when depth > 0 ->
            let name, n = symbols.(pick state (Array.length symbols)) in
            App (name, List.init n (fun _ -> rhs (depth - 1)))
        | _ -> Zero
      in
      let right = rhs 2 in
      let rec mentions = function
        | Var x -> x = "u"
        | Suc t -> mentions t
        | App (_, ts) -> List.exists mentions ts
        | _ -> false
      in
      if mentions right && not (List.mem "u" !telescope) then
        telescope := !telescope @ [ "u" ];
      let name = "r" ^ string_of_int r in
      let binders =
        match !telescope with
        | [] -> ""
        | names -> "(" ^ String.concat " " names ^ " : Nat) → "
      in
      let indent = if parameter then "  " else "" in
      if parameter then add (Printf.sprintf "module M%d (p : Nat) where\n" r);
      add
        (Printf.sprintf "%spostulate %s : %s%s ≡ %s\n" indent name binders
           (top lhs) (top right));
      if not together then
        add (Printf.sprintf "%s{-# REWRITE %s #-}\n" indent name);
      (* The reference reducer uses only rules that bind their right-hand
         side's variables. *)
      let rec variables = function
        | Var x -> [ x ]
        | Suc t -> variables t
        | App (_, ts) -> List.concat_map variables ts
        | _ -> []
      in
      if List.for_all (fun x -> List.mem x (variables lhs)) (variables right)
      then rules := (canonical lhs, canonical right) :: !rules
    done;
    if together then
      add
        ("{-# REWRITE "
        ^ String.concat " " (List.init rule_count (Printf.sprintf "r%d"))
        ^ " #-}\n");
    let rec term depth =
      match pick state 9 with
      | 0 -> Var "a"
      | 1 -> Var "b"
      | 2 -> Zero
      | 3 -> Lit (pick state 4)
      | 4 when depth > 0 -> Suc (term (depth - 1))
      | (5 | 6 | 7 | 8) when depth > 0 ->
          let name, n = symbols.(pick state (Array.length symbols)) in
          App (name, List.init n (fun _ -> term (depth - 1)))
      | _ -> Var "a"
    in
    let left = term 3 in
    let right =
      match pick state 10 with
      | 0 | 1 | 2 | 3 | 4 -> normalise !rules left
      | 5 | 6 -> Suc (normalise !rules left)
      | _ -> term 2
    in
    add
      (Printf.sprintf "t : (a b : Nat) → %s ≡ %s\nt a b = refl\n" (top left)
         (top right));
    ignore arity;
    Buffer.contents buffer
  in
  let source name body =
    "{-# OPTIONS --rewriting #-}\nmodule " ^ name
    ^ " where\n\
       open import Agda.Builtin.Nat\n\
       open import Agda.Builtin.Equality\n\
       open import Agda.Builtin.Equality.Rewrite\n\
       postulate\n\
      \  f : Nat → Nat → Nat\n\
      \  h : Nat → Nat\n\
      \  c : Nat\n\
       g : Nat → Nat → Nat\n\
       g zero y = y\n\
       g (suc x) y = suc (g x y)\n\
       k : Nat → Nat\n\
       k zero = zero\n\
       k (suc n) = suc (suc (k n))\n" ^ body
  in
  let check text =
    Check.run ~load:(fun _ -> Check.Missing) (Source.of_string text)
  in
  (* [R]ejected, refused as [U]nsupported, or accepted with the warnings
     that the digit sums, as in [agda] below. Another warning is [W]. *)
  let verdict name body =
    match check (source name body) with
    | Ok checked ->
        let mask =
          List.fold_left
            (fun mask (d : Check.diagnostic) ->
              let named warning =
                Test.contains d.message ("[" ^ warning ^ "]")
              in
              if named "RewriteLHSNotDefinitionOrConstructor" then mask lor 4
              else if named "RewriteLHSReduces" then mask lor 2
              else if named "RewriteVariablesNotBoundByLHS" then mask lor 1
              else 8)
            0 (Check.warnings checked)
        in
        if mask >= 8 then 'W' else Char.chr (Char.code '0' + mask)
    | Error (diagnostic : Check.diagnostic) ->
        if Test.contains diagnostic.message "unsupported" then 'U' else 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "R%d" i, generate state))
  in
  (* Pinned Agda 2.8.0's verdicts on the 2,000 cases from seed 1, in order:
     [R]ejected, [L]ooping past ten seconds, or accepted with the warnings
     that the digit sums: 4 for RewriteLHSNotDefinitionOrConstructor, 2 for
     RewriteLHSReduces, and 1 for RewriteVariablesNotBoundByLHS. *)
  let agda =
    "R020RRR10122214R12RRRR0R3R00R32241202RR1RRR222100R21RR2002R01R002026RRR13RRRR003RR0RR02R00R02210R3R00RRRR1R1402RRRRR0R2RRR1RR22R141R2R130000R2R2R1RR6RR1RR2RRRR00R04RRRR324RR02RR2RRR2R0RR2RR1R002R0RRRR2632RRRRR20RRRRRRRL10RR100R00RRRR002RR0RRRR01RR2000R1RRR2RRRRR0RR0021R4RRRR2RR001RR1R02R000R022RRRR2RR0R001R0RRR0RRR1RR0RRR2RRR13210R211RR3R0R3RR0032000R0R00R02101RRR00R201RRR0100RRR0R1R0RR02RR1RR0001RRR22013R3R0RLR310100R2R000000RRRRR0R0R1R1RR00R0112R0RR000R3RR0R0RRLR0RR0R0RRRR2RRRRR0RRR0201RLR2010R22R2RR212RR22R121320R2RRRRRRR12R01RL2LR01R3RRR200RRRR02RRR2RRRR021R2RR12RR00RRRR302642RRRR00R32R2R0R3R2RR0200RR2602RR300RR21RR2RR02R2R0020R2R2R3R11R04R1R000R1R2212RRRR3R0RRRRR140RRRRRR000R00RRRRR0R11310RR02RRR12R22RR0R12R10R010R10R01RR0RR10222R2R1RR2R1L00RRRRRRRR1RR1R20R220RRR0200R1231R00RR0R3RR00RRL21RRLR00R2RR0RR0R3R442RR4R2RRR0RR200R2R60R1R2R1RR01RRRRR0RR1621022201RRR0R00R20R0R2RRRR22R00R3RRRR12RR2R1R2R2200RRRR0RRR001RR33R1L2RR0R210R1R010R1011R1R2R0R2240021R00RRRRRR1000RRR11RRR2RR0632R2121300RR1R0R2R112R122R00410RRRR21RRR22RR122R15RR0002RRRRRRR011RR1RR100RRR23RRR2R010RRRR1RRR100RRR0000RRRRR10R02RR110RR120R01RRRR0R6RR11RRR1R1010R0RRR1RRRR24RR300R0R0R2011RR20R0200R20R2RR10R2200R0RRRR21RRRR2120RR2RRRRRRRR2RRR422RRRRRRR0RLRR4RRRL01RRR2R21R2R2321RRRRRR20R02R2R2R6R41R2RR1200L2RRR0RRRR0R501RRR3RRRR02RRL02000R00RR0RR1RRRR1RRRR1RL2R1RL200RRR2R12R100RRR0R22RRRR02RR00RRR2R021R20R00R0R000R10204RR2210RR101R20LR10R22R2R0R2RR1R1RRR026RR0R100R1552201R00RR0R2013RR013R1R3R1R0022212R0R201R01RRR1RRR1RRR0R2RR30R0RRR0R2RRRLR020R1R0RRR22RR0R0RRRRR0RRRR0R102242R3R0R10R0RR1R000LRR32RRRRR02R200R12210RRR010R2R030RRR02R2R03R0RRR0RR1RRR1R0RRR0R322RRRRRR020RR00R10R10R0RR1R2RR03RR22R2R000R0041202RRR0RR1R0RR01RR12RRRR10R022R12RRRR1200RR0RR20RR2RR10R11R2R01RRR0230RRR0RR22R00R1R2031R21200150R061RRR2R02R2RRRRRRR222RR1RR2RR021R0R0100R1RR00221RRRR512RR211RR0R1R1RRRR0RRR0R10R1RR0RR2202R2R204RR10RR3L3R000000R02122402RRR00R210R1R0R110R221L0R10R2R2RRRRRR0RR1RR01RR12R2R3RRR0202R02R0R104RRRR001R0RRRRRR2323321LR00R"
  in
  (* Cases Agda accepts and agx stops as a resource error: a rule that
     applies its own head, such as [c ↦ h c], loops when agx evaluates an
     argument that Agda's lazy reduction never forces. *)
  let exhausted = [ 1604; 1611 ] in
  match Sys.getenv_opt "AGX_REWRITING_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_REWRITING_SEED") in
          let count = int_of_string (Sys.getenv "AGX_REWRITING_COUNT") in
          List.iter
            (fun (name, body) ->
              let text = source name body in
              Out_channel.with_open_bin
                (Filename.concat directory (name ^ ".agda"))
                (fun channel -> output_string channel text);
              match check text with
              | Ok _ -> Printf.printf "%s A\n" name
              | Error d ->
                  let reason =
                    String.map
                      (function '\n' | '\r' -> ' ' | c -> c)
                      d.message
                  in
                  Printf.printf "%s R\t%s\n" name reason)
            (cases seed count))
  | None ->
      it "should decide generated rules and uses as pinned Agda does" (fun () ->
          let cases = cases 1 2000 in
          Test.equal_string ~expected:"2882cb9b0c0521ec72bbdec5c2f853aa"
            (Digest.to_hex
               (Digest.string (String.concat "\000" (List.map snd cases))));
          let disagree = ref [] in
          List.iteri
            (fun i (name, body) ->
              let expected =
                if List.mem i exhausted || agda.[i] = 'L' then 'R' else agda.[i]
              in
              let actual = verdict name body in
              if actual <> expected then
                disagree :=
                  Printf.sprintf "R%d: agx %c, expected %c (Agda %c)\n%s" i
                    actual expected agda.[i] body
                  :: !disagree)
            cases;
          match List.rev !disagree with
          | [] -> ()
          | first :: _ as all ->
              Test.failf "%d cases changed; the first:\n%s" (List.length all)
                first)
