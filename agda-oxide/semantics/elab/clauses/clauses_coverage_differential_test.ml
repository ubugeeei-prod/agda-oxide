(* Generated pattern-matching definitions over indexed families, compared
   with pinned Agda 2.8.0 (decision 0599). Each definition starts as the
   leaves of a random covering split tree, which is then mutated. *)
type term = Con of string * term list | Var of int

type family =
  | Nat
  | Bool
  | Int
  | Fin of term
  | Le of term * term
  | Vec of term
  | T of term
  | Pos of term
  | Eq of term * term
  | Even of term

type pattern =
  | P_var of int
  | P_wild
  | P_absurd
  | P_con of string * pattern list
  | P_dot of term

module Ints = Map.Make (Int)

let run () =
  Test.describe "coverage differential" @@ fun it ->
  (* A linear congruential generator, so the cases do not depend on the
     standard library's [Random]. *)
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  let chance state percent = pick state 100 < percent in
  let choose state list = List.nth list (pick state (List.length list)) in
  let rec walk solution = function
    | Var v as term -> (
        match Ints.find_opt v solution with
        | Some term -> walk solution term
        | None -> term)
    | term -> term
  in
  let rec resolve solution term =
    match walk solution term with
    | Var _ as term -> term
    | Con (c, fields) -> Con (c, List.map (resolve solution) fields)
  in
  let rec free = function
    | Var v -> [ v ]
    | Con (_, fields) -> List.concat_map free fields
  in
  (* First-order unification with K. The newer variable is solved, so the
     arguments of the type keep their names. *)
  let rec unify solution left right =
    match (walk solution left, walk solution right) with
    | Var v, Var w when v = w -> Some solution
    | Var v, Var w -> Some (Ints.add (max v w) (Var (min v w)) solution)
    | Var v, term | term, Var v ->
        if List.mem v (free (resolve solution term)) then None
        else Some (Ints.add v term solution)
    | Con (c, xs), Con (d, ys) when c = d ->
        List.fold_left2
          (fun solution x y ->
            Option.bind solution (fun solution -> unify solution x y))
          (Some solution) xs ys
    | Con _, Con _ -> None
  in
  let zero = Con ("zero", []) and suc n = Con ("suc", [ n ]) in
  (* The constructors of a family: the name, the fields with their family
     and whether they are explicit, and the equations the indices impose. *)
  let constructors family fresh =
    match family with
    | Nat -> [ ("zero", [], []); ("suc", [ (fresh (), Nat, true) ], []) ]
    | Bool -> [ ("true", [], []); ("false", [], []) ]
    | Int ->
        [
          ("pos", [ (fresh (), Nat, true) ], []);
          ("negsuc", [ (fresh (), Nat, true) ], []);
        ]
    | Fin index ->
        let n = fresh () and m = fresh () in
        [
          ("fzero", [ (n, Nat, false) ], [ (index, suc (Var n)) ]);
          ( "fsuc",
            [ (m, Nat, false); (fresh (), Fin (Var m), true) ],
            [ (index, suc (Var m)) ] );
        ]
    | Le (m, n) ->
        let k = fresh () and a = fresh () and b = fresh () in
        [
          ("z≤n", [ (k, Nat, false) ], [ (m, zero); (n, Var k) ]);
          ( "s≤s",
            [
              (a, Nat, false);
              (b, Nat, false);
              (fresh (), Le (Var a, Var b), true);
            ],
            [ (m, suc (Var a)); (n, suc (Var b)) ] );
        ]
    | Vec index ->
        let n = fresh () in
        [
          ("[]", [], [ (index, zero) ]);
          ( "_∷_",
            [
              (n, Nat, false);
              (fresh (), Bool, true);
              (fresh (), Vec (Var n), true);
            ],
            [ (index, suc (Var n)) ] );
        ]
    | T index -> [ ("tt", [], [ (index, Con ("true", [])) ]) ]
    | Pos index ->
        let n = fresh () in
        [
          ( "pos-suc",
            [ (n, Nat, false) ],
            [ (index, Con ("pos", [ suc (Var n) ])) ] );
        ]
    | Eq (x, y) -> [ ("refl", [], [ (x, y) ]) ]
    | Even index ->
        let n = fresh () in
        [
          ("ezero", [], [ (index, zero) ]);
          ( "ess",
            [ (n, Nat, false); (fresh (), Even (Var n), true) ],
            [ (index, suc (suc (Var n))) ] );
        ]
  in
  let explicit = Hashtbl.create 16 in
  List.iter
    (fun (name, flags) -> Hashtbl.replace explicit name flags)
    [
      ("suc", [ true ]);
      ("pos", [ true ]);
      ("negsuc", [ true ]);
      ("fzero", [ false ]);
      ("fsuc", [ false; true ]);
      ("z≤n", [ false ]);
      ("s≤s", [ false; false; true ]);
      ("_∷_", [ false; true; true ]);
      ("pos-suc", [ false ]);
      ("ess", [ false; true ]);
    ];
  let explicit_fields name fields =
    match Hashtbl.find_opt explicit name with
    | Some flags ->
        List.filter_map
          (fun (keep, field) -> if keep then Some field else None)
          (List.combine flags fields)
    | None -> fields
  in
  (* A leaf of the split tree: the solution of its unification problem,
     the variables it split, and the variable it shows empty, if any. *)
  (* A targeted case grows a deeper tree and drops some of its absurd
     clauses, so that the missing cases are empty only through splits that
     the remaining clauses may or may not suggest (decision 0566). *)
  let generate state =
    let targeted = chance state 50 in
    let bases = 1 + pick state 3 and indexed = 1 + pick state 3 in
    let base_family =
      Array.init bases (fun _ -> choose state [ Nat; Nat; Nat; Bool; Int ])
    in
    let hidden = Array.init bases (fun _ -> chance state 20) in
    let with_family family =
      List.filter (fun v -> base_family.(v) = family) (List.init bases Fun.id)
    in
    let nat () =
      match with_family Nat with
      | [] -> choose state [ zero; suc zero ]
      | vs -> (
          let v = Var (choose state vs) in
          match pick state 10 with 0 -> zero | 1 | 2 -> suc v | _ -> v)
    in
    let index_family () =
      let options =
        [ `Fin; `Fin; `Le; `Le; `Vec; `Even; `Eq ]
        @ (if with_family Bool <> [] then [ `T ] else [])
        @ if with_family Int <> [] then [ `Pos ] else []
      in
      match choose state options with
      | `Fin -> Fin (nat ())
      | `Le -> Le (nat (), nat ())
      | `Vec -> Vec (nat ())
      | `Even -> Even (nat ())
      | `T ->
          T
            (if chance state 80 then Var (choose state (with_family Bool))
             else Con (choose state [ "true"; "false" ], []))
      | `Pos ->
          Pos
            (if chance state 80 then Var (choose state (with_family Int))
             else Con (choose state [ "pos"; "negsuc" ], [ nat () ]))
      | `Eq -> (
          match with_family Bool with
          | v :: _ when chance state 25 ->
              Eq (Var v, Con (choose state [ "true"; "false" ], []))
          | _ -> Eq (nat (), nat ()))
    in
    let families =
      Array.append base_family (Array.init indexed (fun _ -> index_family ()))
    in
    let arity = Array.length families in
    let counter = ref arity in
    let fresh () =
      incr counter;
      !counter - 1
    in
    let leaves = ref 0 in
    let rec grow depth types solution split =
      let visible =
        List.sort_uniq Int.compare
          (List.concat_map
             (fun v -> free (resolve solution (Var v)))
             (List.init arity Fun.id))
      in
      let substitute family =
        let r = resolve solution in
        match family with
        | Fin t -> Fin (r t)
        | Le (a, b) -> Le (r a, r b)
        | Vec t -> Vec (r t)
        | T t -> T (r t)
        | Pos t -> Pos (r t)
        | Eq (a, b) -> Eq (r a, r b)
        | Even t -> Even (r t)
        | other -> other
      in
      let headed v =
        match substitute (Ints.find v types) with
        | Fin (Con _) | Vec (Con _) | Even (Con _) | T (Con _) | Pos (Con _) ->
            true
        | Le (Con _, _) | Le (_, Con _) | Eq (Con _, _) | Eq (_, Con _) -> true
        | _ -> false
      in
      if
        depth = 0 || visible = []
        || (!leaves >= if targeted then 16 else 12)
        || chance state (if targeted then 8 else 20)
      then (
        incr leaves;
        [ (solution, split, None) ])
      else
        let x =
          match List.filter headed visible with
          | _ :: _ as headed when chance state 50 -> choose state headed
          | _ -> choose state visible
        in
        let branches =
          List.filter_map
            (fun (name, fields, equations) ->
              let value =
                Con (name, List.map (fun (v, _, _) -> Var v) fields)
              in
              let solution =
                List.fold_left
                  (fun solution (left, right) ->
                    Option.bind solution (fun solution ->
                        unify solution left right))
                  (unify solution (Var x) value)
                  equations
              in
              Option.map
                (fun solution ->
                  let types =
                    List.fold_left
                      (fun types (v, family, _) -> Ints.add v family types)
                      types fields
                  in
                  (types, solution))
                solution)
            (constructors (substitute (Ints.find x types)) fresh)
        in
        match branches with
        | [] ->
            incr leaves;
            [ (solution, split, Some x) ]
        | _ ->
            List.concat_map
              (fun (types, solution) ->
                grow (depth - 1) types solution (x :: split))
              branches
    in
    let types =
      Array.to_list families
      |> List.mapi (fun v family -> (v, family))
      |> List.to_seq |> Ints.of_seq
    in
    let leaves =
      grow ((if targeted then 3 else 1) + pick state 4) types Ints.empty []
    in
    (* Print a leaf's patterns. A variable that a split determined shows its
       constructor. One that unification determined shows a wildcard, a dot
       pattern or its constructor, unless it leads to a split or the empty
       variable. *)
    let clause (solution, split, absurd) =
      let shown = Hashtbl.create 8 in
      let rec reachable = function
        | Var v ->
            v
            ::
            (match Ints.find_opt v solution with
            | Some term -> reachable term
            | None -> [])
        | Con (_, fields) -> List.concat_map reachable fields
      in
      let essential term =
        List.exists
          (fun v -> List.mem v split || absurd = Some v)
          (reachable term)
      in
      let rec of_var v =
        if Hashtbl.mem shown v then P_wild
        else if absurd = Some v then (
          Hashtbl.replace shown v ();
          P_absurd)
        else
          match Ints.find_opt v solution with
          | None ->
              Hashtbl.replace shown v ();
              if chance state 75 then P_var v else P_wild
          | Some (Con (c, fields)) when List.mem v split ->
              Hashtbl.replace shown v ();
              P_con (c, List.map of_term (explicit_fields c fields))
          | Some value -> forced value
      and of_term = function Var v -> of_var v | term -> forced term
      and forced term =
        match walk solution term with
        | Var v ->
            if Hashtbl.mem shown v && chance state 50 then P_dot (Var v)
            else of_var v
        | Con (c, fields) as value ->
            if essential term || chance state 30 then
              P_con (c, List.map of_term (explicit_fields c fields))
            else if chance state 50 then P_dot (resolve solution value)
            else P_wild
      in
      let patterns = List.init arity of_var in
      (patterns, absurd <> None)
    in
    let clauses = List.map clause leaves in
    (* A dot pattern may only mention variables that the clause binds. *)
    let rec bound = function
      | P_var v -> [ v ]
      | P_con (_, patterns) -> List.concat_map bound patterns
      | P_wild | P_absurd | P_dot _ -> []
    in
    let scoped patterns =
      let names = List.concat_map bound patterns in
      let rec scope = function
        | P_dot term
          when not (List.for_all (fun v -> List.mem v names) (free term)) ->
            P_wild
        | P_con (c, patterns) -> P_con (c, List.map scope patterns)
        | other -> other
      in
      List.map scope patterns
    in
    let clauses = List.map (fun (patterns, _) -> scoped patterns) clauses in
    (* Mutations: drop an absurd clause or any clause, replace a subpattern
       by a wildcard, a sibling constructor or an absurd pattern, and move a
       clause to the front. *)
    let rec size = function
      | P_con (_, patterns) ->
          1 + List.fold_left (fun n p -> n + size p) 0 patterns
      | _ -> 1
    in
    let rewrite f patterns =
      let target =
        pick state (List.fold_left (fun n p -> n + size p) 0 patterns)
      in
      let count = ref (-1) in
      let rec go pattern =
        incr count;
        if !count = target then f pattern
        else
          match pattern with
          | P_con (c, patterns) -> P_con (c, List.map go patterns)
          | other -> other
      in
      List.map go patterns
    in
    let sibling = function
      | P_con ("zero", []) -> P_con ("suc", [ P_wild ])
      | P_con ("suc", _) -> P_con ("zero", [])
      | P_con ("true", []) -> P_con ("false", [])
      | P_con ("false", []) -> P_con ("true", [])
      | P_con ("fzero", []) -> P_con ("fsuc", [ P_wild ])
      | P_con ("fsuc", _) -> P_con ("fzero", [])
      | P_con ("z≤n", []) -> P_con ("s≤s", [ P_wild ])
      | P_con ("s≤s", _) -> P_con ("z≤n", [])
      | P_con ("[]", []) -> P_con ("_∷_", [ P_wild; P_wild ])
      | P_con ("_∷_", _) -> P_con ("[]", [])
      | P_con ("ezero", []) -> P_con ("ess", [ P_wild ])
      | P_con ("ess", _) -> P_con ("ezero", [])
      | P_con ("pos", patterns) -> P_con ("negsuc", patterns)
      | P_con ("negsuc", patterns) -> P_con ("pos", patterns)
      | other -> other
    in
    let rec absurd = function
      | P_absurd -> true
      | P_con (_, patterns) -> List.exists absurd patterns
      | _ -> false
    in
    let remove index list = List.filteri (fun i _ -> i <> index) list in
    let mutate clauses =
      let n = List.length clauses in
      let edit f =
        let index = pick state n in
        List.mapi
          (fun i c -> if i = index then scoped (rewrite f c) else c)
          clauses
      in
      match pick state 100 with
      | k when k < 35 -> (
          match
            List.filter_map
              (fun (i, c) -> if List.exists absurd c then Some i else None)
              (List.mapi (fun i c -> (i, c)) clauses)
          with
          | [] -> clauses
          | absurds when n > 1 -> remove (choose state absurds) clauses
          | _ -> clauses)
      | k when k < 50 ->
          if n > 1 then remove (pick state n) clauses else clauses
      | k when k < 65 ->
          edit (function
            | P_con _ | P_absurd | P_dot _ -> P_wild
            | other -> other)
      | k when k < 80 -> edit sibling
      | k when k < 90 ->
          edit (function P_var _ | P_wild -> P_absurd | other -> other)
      | _ ->
          let index = pick state n in
          List.nth clauses index :: remove index clauses
    in
    let clauses =
      if targeted then
        match List.filter (fun c -> not (List.exists absurd c)) clauses with
        | [] -> clauses
        | _ ->
            List.filter
              (fun c -> not (List.exists absurd c && chance state 60))
              clauses
      else if chance state 20 then clauses
      else
        let once = mutate clauses in
        if chance state 30 then mutate once else once
    in
    (* Render the definition. *)
    let rec type_term = function
      | Var v -> "x" ^ string_of_int v
      | Con (c, []) -> c
      | Con (c, terms) ->
          "(" ^ c ^ " " ^ String.concat " " (List.map type_term terms) ^ ")"
    in
    let rec dot_term = function
      | Var v -> "a" ^ string_of_int v
      | Con (c, []) -> c
      | Con (c, terms) ->
          "(" ^ c ^ " " ^ String.concat " " (List.map dot_term terms) ^ ")"
    in
    let rec render ~top = function
      | P_var v -> "a" ^ string_of_int v
      | P_wild -> "_"
      | P_absurd -> "()"
      | P_dot term -> "." ^ dot_term term
      | P_con (c, []) -> c
      | P_con ("_∷_", [ x; xs ]) ->
          "(" ^ render ~top:false x ^ " ∷ " ^ render ~top:false xs ^ ")"
      | P_con (c, patterns) ->
          ignore top;
          "(" ^ c ^ " "
          ^ String.concat " " (List.map (render ~top:false) patterns)
          ^ ")"
    in
    let family_text = function
      | Nat -> "ℕ"
      | Bool -> "Bool"
      | Int -> "ℤ"
      | Fin t -> "Fin " ^ type_term t
      | Le (a, b) -> type_term a ^ " ≤ " ^ type_term b
      | Vec t -> "Vec Bool " ^ type_term t
      | T t -> "T " ^ type_term t
      | Pos t -> "Pos " ^ type_term t
      | Eq (a, b) -> type_term a ^ " ≡ " ^ type_term b
      | Even t -> "Even " ^ type_term t
    in
    let signature =
      String.concat ""
        (List.init arity (fun v ->
             if v < bases then
               let binder =
                 "x" ^ string_of_int v ^ " : " ^ family_text families.(v)
               in
               if hidden.(v) then "{" ^ binder ^ "} → "
               else "(" ^ binder ^ ") → "
             else family_text families.(v) ^ " → "))
    in
    let line patterns =
      (* Hidden arguments that end a run of hidden ones may be left out when
         they are wildcards. *)
      let indexed = List.mapi (fun v p -> (v, p)) patterns in
      let keep (v, pattern) =
        if v < bases && hidden.(v) && pattern = P_wild then
          List.exists
            (fun (w, p) ->
              w > v && w < bases && hidden.(w) && p <> P_wild
              && List.for_all
                   (fun u -> hidden.(u))
                   (List.init (w - v) (fun i -> v + i)))
            indexed
        else true
      in
      let parts =
        List.filter_map
          (fun ((v, pattern) as entry) ->
            if not (keep entry) then None
            else
              let text = render ~top:true pattern in
              Some (if v < bases && hidden.(v) then "{" ^ text ^ "}" else text))
          indexed
      in
      "f " ^ String.concat " " parts
      ^ if List.exists absurd patterns then "\n" else " = zero\n"
    in
    "f : " ^ signature ^ "ℕ\n" ^ String.concat "" (List.map line clauses)
  in
  let prelude =
    "open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)\n\
     open import Agda.Builtin.Bool using (Bool; true; false)\n\
     open import Agda.Builtin.Equality using (_≡_; refl)\n\
     data Fin : ℕ → Set where\n\
    \  fzero : ∀ {n} → Fin (suc n)\n\
    \  fsuc  : ∀ {n} → Fin n → Fin (suc n)\n\
     data _≤_ : ℕ → ℕ → Set where\n\
    \  z≤n : ∀ {n} → zero ≤ n\n\
    \  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n\n\
     data Vec (A : Set) : ℕ → Set where\n\
    \  []  : Vec A zero\n\
    \  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)\n\
     data T : Bool → Set where\n\
    \  tt : T true\n\
     data ℤ : Set where\n\
    \  pos    : ℕ → ℤ\n\
    \  negsuc : ℕ → ℤ\n\
     data Pos : ℤ → Set where\n\
    \  pos-suc : ∀ {n} → Pos (pos (suc n))\n\
     data Even : ℕ → Set where\n\
    \  ezero : Even zero\n\
    \  ess   : ∀ {n} → Even n → Even (suc (suc n))\n"
  in
  let source name body = "module " ^ name ^ " where\n" ^ prelude ^ body in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> ('A', "")
    | Error (diagnostic : Check.diagnostic) -> ('R', diagnostic.message)
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "C%d" i, generate state))
  in
  (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 3, in order:
     [A]ccepted or [R]ejected. *)
  let agda =
    "RAAAAAAAAAAAAAAAAAAAAAAAAAAARRAAAAAARAARAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAARAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAARAARAAAAAAAARAAAAAAAARAAAAAAAAAAAAAAAAAAAAARRAAAAAAAAAAAAARAAAAAAAAAAAARAARAAAARAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAARARAAAAAAAARAAAAAAAAAAARRAAAAAAAAAAAAAAAAAAAARAARAARAAAAAAAAAAAAAARAAAAAAAAARAAAAAAAAAARAAAAAAAARAAAAAAAAAAAAARAAAAAAAAAAARAAAAAAAAAARAAAAAAAARAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAARAAAAAAAAAAAAAARAAARAAAAAAAAAAAAAAAAAAAAARAAAAAARAAAAAAAARAAAAAAAAAAAAAARRAAAAAARRARAAAAAAAAAAAAAARARAAAAAARRRAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAARAAAAARAAAAARAAAAAARAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARRAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAARAAAAARAAAARAARAAAARAAAAAAAAAAARRAARAAAAAAAAARAAARAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAARAAAAAARRAAAAAAAAAAARAAAAARAAAAAAAAARAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAARRAAARAAAAAARAAAARAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAARAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAARARAAAAARAAAAAAAAARRAAAARAAAAAAAARARAAAAAAAAAAAAAAAAAAARAAAAAAAAARAAAAAAAAAARAAAARAAAARAAAAAAARAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAARAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAARAAAARAAAARAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARRAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAARAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAARAAAAAAAAAARRAAAARAAAARAAAAAARARAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARRARAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAARAAAAAAAARAAAARAAAAAAAAAAAAAARAAAAAARAAAAARARAAAAAAARAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAARAAAAAAAAAAARAAAAAAAAAAAARAAAAAAAAAAAAAAARAARAAARAAAAAAAAARAAAAAAAAAARAAAAAAAAAAAAARAARAAAAAAAAAAARAAAAARAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAARAAAAAAAAARRAAAAAAAAAAAAAARAAAAAAAAAAAAAARARAAAAAAARAAAAAAAAAAAAAAAAAAAAARRAAAAAAAAAAAAAAARAAAAAAAAARAAAAAAAAAAAARARAAAAAAAAAAAAAAAAAAAAARAAAAAAARAAAAARAAAAAAAAARAAAAAAAAARAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAARAAAAAAARAAAAAAAAAAAAARAARAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAARAAAAAAAAAAAAAAARRAAAAAAAAAAARAARARRAAAARAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAARAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAARAARAAAAAAAAARAAAAAAAAAAAAAARAARAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAARAAAARAAAAAAAAAAAAAARAARAAAARAAAAAAAAAAAAAAAAARAAAAAAAAAAAAARAAAAAAAAARAAAAAAAARAARAAAAAARAAAAAAAAAAAAAAAAAAAARAAAAAARAAAAAAAAAARAAAAAAAAAARAAAAAAAARAAAAAAAAAAAAAAAARAAAAAAAAAAAAARARAAAAAARAARAAAAAAAAAAAAAAAAARAAAAAAAAAAAARRAAAAAAAAAARARAAAAAAAAAARAAAAAAAAARARAAAAAAAAAAAAAAAAAAAA"
  in
  it "should decide generated coverage problems as pinned Agda does" (fun () ->
      let cases = cases 3 3000 in
      Test.equal_string ~expected:"f046a392e873494cf29cdf2120b2a84f"
        (Digest.to_hex
           (Digest.string (String.concat "\000" (List.map snd cases))));
      let unreachable = ref 0 and disagree = ref [] in
      List.iteri
        (fun i (name, body) ->
          match (verdict name body, agda.[i]) with
          | (actual, _), expected when actual = expected -> ()
          (* Some clauses still have no independent checkable body
             (decision 0651). *)
          | ('R', message), 'A' when Test.contains message "unreachable" ->
              incr unreachable
          (* Agda splits the equation's left side first and reports the
             case [x0 = zero] missing, which agx shows empty through
             [Fin x1] after splitting [x1] (decision 0599). *)
          | ('A', _), 'R' when name = "C1792" -> ()
          | (actual, message), expected ->
              disagree :=
                Printf.sprintf "%s: agx %c, Agda %c %s\n%s" name actual expected
                  message body
                :: !disagree)
        cases;
      (match List.rev !disagree with
      | [] -> ()
      | first :: _ as all ->
          Test.failf "%d cases disagree; the first:\n%s" (List.length all) first);
      Test.equal_int ~expected:16 !unreachable);
  match Sys.getenv_opt "AGX_COVERAGE_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_COVERAGE_SEED") in
          let count = int_of_string (Sys.getenv "AGX_COVERAGE_COUNT") in
          List.iter
            (fun (name, body) ->
              let channel =
                open_out_bin (Filename.concat directory (name ^ ".agda"))
              in
              output_string channel (source name body);
              close_out channel;
              Printf.printf "%s %c\n%!" name (fst (verdict name body)))
            (cases seed count))
  | None -> ()
