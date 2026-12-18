let fixity associativity level = { Mixfix.associativity; level }

let operators =
  [
    ("_+_", fixity Mixfix.Left 6.0);
    ("_*_", fixity Mixfix.Left 7.0);
    ("_∷_", fixity Mixfix.Right 5.0);
    ("_≡_", fixity Mixfix.Non 4.0);
    ("_∨_", fixity Mixfix.Non 4.0);
    ("_∩_", fixity Mixfix.Left 3.0);
    ("_≡_by_", fixity Mixfix.Left 0.0);
    ("_~_by_", fixity Mixfix.Left 0.0);
    ("begin_", fixity Mixfix.Left 1.0);
    ("¬_", fixity Mixfix.Non 3.0);
    ("-_", fixity Mixfix.Non 8.0);
    ("if_then_else_", fixity Mixfix.Non 0.0);
    ("bind_ _in_", fixity Mixfix.Non 0.0);
    ("bind_ _ _in_", fixity Mixfix.Non 0.0);
    ("each_in_end with_", fixity Mixfix.Non 0.0);
    ("if_then_", fixity Mixfix.Non 0.0);
    ("[_]", Mixfix.default_fixity);
    ("⟦_⟧", Mixfix.default_fixity);
    ("⟦_⟧_≈⟦_⟧_∈_", fixity Mixfix.Non 4.0);
    ("∣_∣", Mixfix.default_fixity);
    ("⟨_,_⟩", Mixfix.default_fixity);
    ("_!", fixity Mixfix.Non 9.0);
    ("_[_]≔_", fixity Mixfix.Left 6.0);
    ("_,_↦_", fixity Mixfix.Right 5.0);
    ("_↦_", Mixfix.default_fixity);
    ("_step_more_", fixity Mixfix.Right 2.0);
    ("_∙∙_∙∙_", fixity Mixfix.Non 3.0);
    ("_more_ok_", fixity Mixfix.Non 5.0);
    ("_⊢_≃_", fixity Mixfix.Non 4.0);
    ("_⊢_≃_∶_", fixity Mixfix.Non 4.0);
    ("_×_", fixity Mixfix.Right 2.0);
    ("_∶_∈_", Mixfix.default_fixity);
    ("_⟦_≈_⟧", fixity Mixfix.Left 6.0);
  ]

let notations =
  List.filter_map (fun (name, fixity) -> Mixfix.notation name fixity) operators

(* A word [p_q] or [p_q_r] is parts joined when some operator has them
   follow each other in that order. An empty piece at an end opens the
   operator's outer hole there. *)
let joined word =
  let pieces = String.split_on_char '_' word in
  let leading = List.hd pieces = "" in
  let trailing = List.nth pieces (List.length pieces - 1) = "" in
  let parts = List.filter (fun piece -> piece <> "") pieces in
  let expected =
    List.length parts + (if leading then 1 else 0) + if trailing then 1 else 0
  in
  match parts with
  | _ :: _ :: _ when List.length pieces = expected -> (
      let size = List.length parts in
      let follows (notation : Mixfix.notation) =
        let count = Array.length notation.parts in
        let rec prefix parts index =
          match parts with
          | [] -> true
          | part :: rest ->
              index < count
              && notation.parts.(index) = part
              && prefix rest (index + 1)
        in
        let fits index =
          ((not leading) || (index = 0 && notation.leading))
          && ((not trailing) || (index + size = count && notation.trailing))
          && prefix parts index
        in
        let rec at index = index < count && (fits index || at (index + 1)) in
        at 0
      in
      match List.filter follows notations with
      | [] -> None
      | candidates -> Some (pieces, candidates))
  | _ -> None

(* A word is a part when some operator has it as a name part. *)
let tokens ?(bound = []) words =
  Array.of_list
    (List.map
       (fun word ->
         let candidates =
           List.filter
             (fun (notation : Mixfix.notation) ->
               Array.exists (String.equal word) notation.parts)
             notations
         in
         if List.mem word bound then Mixfix.Atom word
         else if candidates <> [] then Mixfix.Part (word, word, candidates)
         else
           match joined word with
           | Some (parts, candidates) -> Mixfix.Joined (word, parts, candidates)
           | None -> Mixfix.Atom word)
       words)

let rec show = function
  | Mixfix.Leaf atom -> atom
  | Mixfix.Section_operand (origin, _) -> origin
  | Mixfix.Apply (head, arguments) ->
      "(" ^ String.concat " " (show head :: List.map show arguments) ^ ")"
  | Mixfix.Operator (name, _, arguments) ->
      "[" ^ String.concat " " (name :: List.map show arguments) ^ "]"
  | Mixfix.Section (side, name, _, arguments) ->
      "<"
      ^ String.concat " "
          ((match side with
           | Mixfix.Before -> "before"
           | Mixfix.After -> "after"
           | Mixfix.Within hole -> "within " ^ string_of_int hole)
          :: name :: List.map show arguments)
      ^ ">"
  | Mixfix.Section_ends (name, left, right, arguments) ->
      "<"
      ^ String.concat " " (name :: left :: right :: List.map show arguments)
      ^ ">"
  | Mixfix.Section_holes (name, _, holes, arguments) ->
      "<"
      ^ String.concat " "
          (("within " ^ String.concat "," (List.map string_of_int holes))
          :: name :: List.map show arguments)
      ^ ">"

let resolve ?bound text =
  match Mixfix.resolve (tokens ?bound (String.split_on_char ' ' text)) with
  | Ok tree -> show tree
  | Error position -> "error at " ^ string_of_int position

(* Operators of one level in every shape: [⊖_] prefix, [_‼] postfix, [_⊕_]
 left, [_⊗_] right, [_≈_] not associative, all at level 6, and [_∘_] right
 at level 9. A word [_p] or [p_] is the part [p] with that hole left open. *)
let one_level =
  List.filter_map
    (fun (name, fixity) -> Mixfix.notation name fixity)
    [
      ("⊖_", fixity Mixfix.Non 6.0);
      ("_‼", fixity Mixfix.Non 6.0);
      ("_⊕_", fixity Mixfix.Left 6.0);
      ("_⊗_", fixity Mixfix.Right 6.0);
      ("_≈_", fixity Mixfix.Non 6.0);
      ("_∘_", fixity Mixfix.Right 9.0);
      ("_*_", fixity Mixfix.Left 7.0);
      ("if_then_else_", fixity Mixfix.Non 0.0);
      ("_⟨_⟩_", fixity Mixfix.Non 5.0);
    ]

let level text =
  let having part =
    List.filter
      (fun (notation : Mixfix.notation) ->
        Array.exists (String.equal part) notation.parts)
      one_level
  in
  let token word =
    let size = String.length word in
    match having word with
    | _ :: _ as candidates -> Mixfix.Part (word, word, candidates)
    | [] ->
        if size > 1 && word.[0] = '_' then
          let part = String.sub word 1 (size - 1) in
          Mixfix.Opening (Mixfix.Before, word, part, having part)
        else if size > 1 && word.[size - 1] = '_' then
          let part = String.sub word 0 (size - 1) in
          Mixfix.Opening (Mixfix.After, word, part, having part)
        else Mixfix.Atom word
  in
  match
    Mixfix.resolve
      (Array.of_list (List.map token (String.split_on_char ' ' text)))
  with
  | Ok tree -> show tree
  | Error _ -> "error"
