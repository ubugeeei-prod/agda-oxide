type t = {
  title : string;
  file : string;
  before : string;
  after : string;
  site : site;
  reason : string;
  code : string;
}

and site = Offset of int | Clause of string

let case title file ~code ~before ~after ?(offset = 0) ?reported reason =
  let site =
    match reported with None -> Offset offset | Some clause -> Clause clause
  in
  { title; file; before; after; site; reason; code }

let cases =
  [
    case "should require the lookup evidence in the variable rule"
      "constraints/kernel.agda" ~code:"UnequalTerms"
      ~before:"sound Γ (var i) A p = ⊢var p"
      ~after:"sound Γ (var i) A p = ⊢var refl" "!=< just";
    case "should reject a hole in the soundness derivation"
      "constraints/kernel.agda" ~code:"UnsolvedInteractionMetas"
      ~before:"sound Γ (var i) A p = ⊢var p" ~after:"sound Γ (var i) A p = ?"
      "unsolved goal";
    case "should require the variable case of soundness"
      "constraints/kernel.agda" ~code:"CoverageIssue"
      ~before:"sound Γ (var i) A p = ⊢var p" ~after:"" ~offset:1
      "no clause covers (Γ) (var _)";
    case "should use the argument evidence for the application premise"
      "constraints/kernel.agda" ~code:"UnequalTerms"
      ~before:"  ⊢app (sound Γ t (A ⇒ B) function) (sound Γ u A argument)"
      ~after:"  ⊢app (sound Γ t (A ⇒ B) function) (sound Γ u A function)"
      "!=< infer";
    case "should reject exchanging the domain and codomain of application"
      "constraints/kernel.agda" ~code:"UnequalTerms"
      ~before:"apply-sound : ∀ F A B → apply F A ≡ just B → F ≡ A ⇒ B"
      ~after:"apply-sound : ∀ F A B → apply F A ≡ just B → F ≡ B ⇒ A" ~offset:2
      "!=<";
    case "should require the right identity rewrite for the maximum"
      "datatypes/datatypes.agda" ~code:"UnequalTerms"
      ~before:"⊔-fits (suc m) zero (suc d) rewrite ∧-true (m ≤ᵇ d) = refl"
      ~after:"⊔-fits (suc m) zero (suc d) = refl" "∧ true";
    case "should reject a recursive call on the original bounded value"
      "datatypes/datatypes.agda" ~code:"TerminationIssue"
      ~before:"value (next i) = suc (value i)"
      ~after:"value (next i) = suc (value (next i))" ~offset:(-1)
      "termination checking failed for value";
    case "should reject moving a bounded field to the left of an arrow"
      "datatypes/datatypes.agda" ~code:"NotStrictlyPositive"
      ~before:"  next : Bounded n → Bounded (suc n)"
      ~after:"  next : (Bounded n → ℕ) → Bounded (suc n)"
      "Bounded is not strictly positive";
    case "should distinguish applications at different module arguments"
      "declarations/applied_modules.agda" ~code:"UnequalTerms"
      ~before:"applied-twice : N.twice ≡ M.twice ℕ 3"
      ~after:"applied-twice : N.twice ≡ M.twice ℕ 4" ~offset:1 "3 ≡ 3 !=< 3 ≡ 4";
    case "should require the refined slot to hold the new value"
      "scope/context.agda" ~code:"UnequalTerms"
      ~before:"(x ∷ xs) [ zero ≔ v ] = v ∷ xs"
      ~after:"(x ∷ xs) [ zero ≔ v ] = x ∷ xs"
      ~reported:"defined (x ∷ Γ) zero v y p = refl" "!=< just x ≡ just v";
    case "should distinguish the old lookup from the refined lookup"
      "scope/context.agda" ~code:"UnequalTerms"
      ~before:"defined (x ∷ Γ) zero v y p = refl"
      ~after:"defined (x ∷ Γ) zero v y p = p" "!=< just v ≡ just v";
    case "should require induction when inserting a hidden wildcard"
      "clauses/patterns.agda" ~code:"UnequalTerms"
      ~before:"  rewrite align-size fs [] qs rest = refl" ~after:"  = refl"
      "size Visibility";
    case "should handle extra patterns after all fields are consumed"
      "clauses/patterns.agda" ~code:"CoverageIssue"
      ~before:"align [] (_ ∷ _) = nothing" ~after:"" ~offset:(-1)
      "no clause covers ([])";
    case "should give an explicit record field precedence over an opened module"
      "datatypes/records.agda" ~code:"UnequalTerms"
      ~before:"  from-explicit-field : Package.item overridden ≡ 7"
      ~after:"  from-explicit-field : Package.item overridden ≡ 4" ~offset:1
      "7 ≡ 7 !=< 7 ≡ 4";
    case "should respect the associativity declared in a record"
      "datatypes/records.agda" ~code:"UnequalTerms" ~before:"  infixl 5 _∘_"
      ~after:"  infixr 5 _∘_"
      ~reported:"left-composition = record { _∘_ = _+_ ; law = λ a b c → refl }"
      "((a + b) + c)";
    case "should require eta for dependent pair reconstruction"
      "datatypes/records.agda" ~code:"UnequalTerms" ~before:"  constructor _,_"
      ~after:"  no-eta-equality\n  constructor _,_" ~reported:"η p = refl"
      "!=< (p .fst , p .snd) ≡ p";
  ]

let files =
  List.map (fun case -> case.file) cases |> List.sort_uniq String.compare

let siblings = function
  | "clauses/patterns.agda" -> [ "clauses/patterns_arguments.agda" ]
  | "scope/context.agda" ->
      [ "scope/context_quantities.agda"; "scope/context_cohesion.agda" ]
  | _ -> []

let unique_line lines target =
  let rec find index found = function
    | [] -> (
        match found with None -> Error ("missing " ^ target) | Some i -> Ok i)
    | line :: rest when line <> target -> find (index + 1) found rest
    | _ :: rest -> (
        match found with
        | Some _ -> Error ("repeated " ^ target)
        | None -> find (index + 1) (Some index) rest)
  in
  find 1 None lines

let apply case text =
  let ( let* ) = Result.bind in
  let lines = String.split_on_char '\n' text in
  let* changed = unique_line lines case.before in
  let edited =
    lines
    |> List.map (fun line -> if line = case.before then case.after else line)
    |> String.concat "\n"
  in
  let* line =
    match case.site with
    | Offset offset -> Ok (changed + offset)
    | Clause clause -> unique_line (String.split_on_char '\n' edited) clause
  in
  Ok (edited, line)
