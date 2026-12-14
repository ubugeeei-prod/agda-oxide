let describe, require, equal_int = Test.(describe, require, equal_int)
let equal_string, raises = Test.(equal_string, raises)
let invalid_argument, fail, failf = Test.(invalid_argument, fail, failf)

let () =
  describe "mixfix" @@ fun it ->
  let fixity associativity level = { Mixfix.associativity; level } in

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
  in

  let notations =
    List.filter_map
      (fun (name, fixity) -> Mixfix.notation name fixity)
      operators
  in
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
  in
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
             | Some (parts, candidates) ->
                 Mixfix.Joined (word, parts, candidates)
             | None -> Mixfix.Atom word)
         words)
  in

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
  in

  let resolve ?bound text =
    match Mixfix.resolve (tokens ?bound (String.split_on_char ' ' text)) with
    | Ok tree -> show tree
    | Error position -> "error at " ^ string_of_int position
  in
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
  in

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
  in
  it "should group a section with two open ends as a single argument" (fun () ->
      equal_string ~expected:"(f <_⟨_⟩_ _⟨ ⟩_ i> x)" (level "f _⟨ i ⟩_ x"));
  it "should ensure that names split into parts and holes" (fun () ->
      let parts name =
        match Mixfix.notation name Mixfix.default_fixity with
        | Some notation ->
            ( Array.to_list notation.parts,
              notation.leading,
              notation.trailing,
              Mixfix.holes notation )
        | None -> failf "%s is not an operator" name
      in
      require (parts "_+_" = ([ "+" ], true, true, 2)) "infix";
      require
        (parts "if_then_else_" = ([ "if"; "then"; "else" ], false, true, 3))
        "mixfix";
      require (parts "[_]" = ([ "["; "]" ], false, false, 1)) "closed";
      require (parts "_!" = ([ "!" ], true, false, 1)) "postfix";
      require (parts "¬_" = ([ "¬" ], false, true, 1)) "prefix";
      require
        (parts "each_in_end with_"
        = ([ "each"; "in"; "end"; "with" ], false, true, 3))
        "consecutive parts";
      require (parts "_[_]≔_" = ([ "["; "]≔" ], true, true, 3)) "inner holes";
      List.iter
        (fun name ->
          require
            (Mixfix.notation name Mixfix.default_fixity = None)
            (name ^ " was treated as an operator"))
        [
          "_";
          "plain";
          "a__b";
          "__";
          "";
          "a  b_";
          "a _";
          "a_ b";
          "_ _end";
          "begin_ _";
        ]);
  it "should count and consume each atom in an inner run" (fun () ->
      let notation =
        Option.get (Mixfix.notation "bind_ _in_" Mixfix.default_fixity)
      in
      equal_int ~expected:3 (Mixfix.holes notation);
      equal_string ~expected:"[bind_ _in_ a b (f x)]"
        (resolve "bind a b in f x");
      equal_string ~expected:"[bind_ _ _in_ a b c x]"
        (resolve "bind a b c in x");
      equal_string ~expected:"error at 2" (resolve "bind a in x");
      equal_string ~expected:"error at 4" (resolve "bind a b c d in x"));
  it "should consume consecutive parts without inserting a hole" (fun () ->
      equal_string ~expected:"[each_in_end with_ a b c]"
        (resolve "each a in b end with c");
      equal_string ~expected:"error at 5" (resolve "each a in b end c");
      equal_string ~expected:"error at 5" (resolve "each a in b end x with c"));
  it "should ensure that precedence and associativity group operands" (fun () ->
      equal_string ~expected:"[_+_ a [_*_ b c]]" (resolve "a + b * c");
      equal_string ~expected:"[_+_ [_*_ a b] c]" (resolve "a * b + c");
      equal_string ~expected:"[_+_ [_+_ a b] c]" (resolve "a + b + c");
      equal_string ~expected:"[_∷_ a [_∷_ b c]]" (resolve "a ∷ b ∷ c");
      equal_string ~expected:"[_≡_ [_+_ a b] [_∷_ c d]]"
        (resolve "a + b ≡ c ∷ d");
      equal_string ~expected:"[_+_ [_*_ a b] [_*_ c d]]"
        (resolve "a * b + c * d"));
  it "should ensure that application binds tighter than operators" (fun () ->
      equal_string ~expected:"[_+_ (f a b) (g c)]" (resolve "f a b + g c");
      equal_string ~expected:"(f a)" (resolve "f a");
      equal_string ~expected:"a" (resolve "a"));
  it "should leave the first part of a step for the enclosing reasoning chain"
    (fun () ->
      equal_string
        ~expected:"[_≡_by_ [_≡_by_ [begin_ [_+_ a b]] [_+_ c d] (f p)] e q]"
        (resolve "begin a + b ≡ c + d by f p ≡ e by q");
      equal_string ~expected:"[begin_ [_≡_ a b]]" (resolve "begin a ≡ b");
      equal_string ~expected:"[_≡_by_ a [begin_ [_≡_ b c]] p]"
        (resolve "a ≡ begin b ≡ c by p");
      require
        (Result.is_error
           (Mixfix.resolve (tokens [ "begin"; "a"; "≡"; "b"; "by" ])))
        "a step without a proof parsed");
  it "should parse a full infix expression in a reasoning step's inner hole"
    (fun () ->
      equal_string
        ~expected:"[_≡_by_ [_≡_by_ [begin_ a] [_∨_ b c] p] [_∩_ d e] q]"
        (resolve "begin a ≡ b ∨ c by p ≡ d ∩ e by q");
      equal_string ~expected:"[begin_ [_∩_ [_≡_ a b] c]]"
        (resolve "begin a ≡ b ∩ c");
      equal_string ~expected:"[_≡_by_ a [begin_ [_∩_ [_≡_ b c] d]] p]"
        (resolve "a ≡ begin b ≡ c ∩ d by p");
      let chain =
        tokens
          ([ "begin"; "a" ]
          @ List.concat
              (List.init 100 (fun _ -> [ "≡"; "b"; "∨"; "c"; "by"; "p" ])))
      in
      raises ~expected:"Mixfix.Resource_exhausted"
        ~matches:(function Mixfix.Resource_exhausted -> true | _ -> false)
        (fun () -> ignore (Mixfix.resolve ~max_steps:100 chain));
      require
        (Result.is_ok (Mixfix.resolve ~max_steps:10_000 chain))
        "a complete reasoning chain did not parse");
  it "should keep ordinary applications in source order within their budget"
    (fun () ->
      require (Mixfix.resolve [||] = Error (-1)) "the empty token array parsed";
      let tokens = Array.init 1024 (fun index -> Mixfix.Atom index) in
      raises ~expected:"Mixfix.Resource_exhausted"
        ~matches:(function Mixfix.Resource_exhausted -> true | _ -> false)
        (fun () -> ignore (Mixfix.resolve ~max_steps:0 tokens));
      invalid_argument (fun () ->
          ignore (Mixfix.resolve ~max_steps:(-1) tokens));
      match Mixfix.resolve ~max_steps:1 tokens with
      | Ok (Mixfix.Apply (Mixfix.Leaf 0, arguments)) ->
          equal_int ~expected:1023 (List.length arguments);
          List.iteri
            (fun index -> function
              | Mixfix.Leaf value -> equal_int ~expected:(index + 1) value
              | _ -> fail "an argument changed shape")
            arguments
      | _ -> fail "the head of an ordinary application changed");
  it "should ensure that prefix, postfix, and closed operators resolve"
    (fun () ->
      equal_string ~expected:"[¬_ [_≡_ a b]]" (resolve "¬ a ≡ b");
      equal_string ~expected:"[_+_ [-_ a] b]" (resolve "- a + b");
      equal_string ~expected:"[_+_ [_! a] b]" (resolve "a ! + b");
      equal_string ~expected:"(f [[_] [_+_ a b]] c)" (resolve "f [ a + b ] c");
      equal_string ~expected:"([[_] f] a)" (resolve "[ f ] a");
      equal_string ~expected:"[⟨_,_⟩ [_+_ a b] c]" (resolve "⟨ a + b , c ⟩"));
  it "should try the next operator when one would leave an atom behind"
    (fun () ->
      (* [Data.List.Kleene] exports a postfix [_+] next to an infix [_+_].
         Only an application consumes an atom, so the postfix reading of
         [x + y] cannot be completed. *)
      let shared =
        List.filter_map
          (fun (name, fixity) -> Mixfix.notation name fixity)
          [
            ("_+", fixity Mixfix.Left 4.0);
            ("_+_", fixity Mixfix.Left 6.0);
            ("_*_", fixity Mixfix.Left 3.0);
          ]
      in
      let parse candidates text =
        let token word =
          match
            List.filter
              (fun (notation : Mixfix.notation) ->
                Array.exists (String.equal word) notation.parts)
              candidates
          with
          | [] -> Mixfix.Atom word
          | found -> Mixfix.Part (word, word, found)
        in
        match
          Mixfix.resolve
            (Array.of_list (List.map token (String.split_on_char ' ' text)))
        with
        | Ok tree -> show tree
        | Error position -> "error at " ^ string_of_int position
      in
      equal_string ~expected:"[_+_ x y]" (parse shared "x + y");
      equal_string ~expected:"[_+ x]" (parse shared "x +");
      (* An operator after the postfix form keeps it. *)
      equal_string ~expected:"[_*_ [_+ x] y]" (parse shared "x + * y");
      let postfix =
        List.filter
          (fun (notation : Mixfix.notation) -> notation.name = "_+")
          shared
      in
      equal_string ~expected:"error at 2" (parse postfix "x + y"));
  it "should ensure that general mixfix operators resolve" (fun () ->
      equal_string ~expected:"[if_then_else_ c [_+_ a b] d]"
        (resolve "if c then a + b else d");
      equal_string ~expected:"[if_then_ c a]" (resolve "if c then a");
      equal_string ~expected:"[if_then_else_ c [if_then_else_ d a b] e]"
        (resolve "if c then if d then a else b else e");
      equal_string ~expected:"[_[_]≔_ xs i [_*_ v w]]"
        (resolve "xs [ i ]≔ v * w");
      equal_string ~expected:"[_+_ [_[_]≔_ xs i v] w]"
        (resolve "xs [ i ]≔ v + w"));
  it "should ensure that a part shared with an inner operator ends the hole"
    (fun () ->
      (* [↦] is both the second part of [_,_↦_] and the operator [_↦_]. *)
      equal_string ~expected:"[_,_↦_ Γ k v]" (resolve "Γ , k ↦ v");
      equal_string ~expected:"[_↦_ k v]" (resolve "k ↦ v");
      equal_string ~expected:"[_,_↦_ Γ [_+_ a k] v]" (resolve "Γ , a + k ↦ v");
      equal_string ~expected:"[_,_↦_ Γ [[_] [_↦_ k w]] v]"
        (resolve "Γ , [ k ↦ w ] ↦ v");
      equal_string ~expected:"[_∷_ [_↦_ k v] Γ]" (resolve "k ↦ v ∷ Γ"));
  it "should ensure that one level needs one associativity" (fun () ->
      (* Non-associative operators do not chain. *)
      require
        (String.starts_with ~prefix:"error" (resolve "a ≡ b ≡ c"))
        "a non-associative chain parsed";
      (* Left and right associativity do not mix at one level. *)
      let mixed =
        notations
        @ List.filter_map
            (fun (name, fixity) -> Mixfix.notation name fixity)
            [ ("_⊕_", fixity Mixfix.Left 5.0) ]
      in
      let resolve_mixed text =
        let tokens =
          Array.of_list
            (List.map
               (fun word ->
                 match
                   List.filter
                     (fun (notation : Mixfix.notation) ->
                       Array.exists (String.equal word) notation.parts)
                     mixed
                 with
                 | [] -> Mixfix.Atom word
                 | candidates -> Mixfix.Part (word, word, candidates))
               (String.split_on_char ' ' text))
        in
        match Mixfix.resolve tokens with
        | Ok tree -> show tree
        | Error _ -> "error"
      in
      equal_string ~expected:"error" (resolve_mixed "a ∷ b ⊕ c");
      equal_string ~expected:"error" (resolve_mixed "a ⊕ b ∷ c");
      equal_string ~expected:"[_⊕_ [_⊕_ a b] c]" (resolve_mixed "a ⊕ b ⊕ c");
      (* Postfix operators chain: there is only one way to group them. *)
      equal_string ~expected:"[_! [_! a]]" (resolve "a ! !");
      equal_string ~expected:"[_[_]≔_ [_[_]≔_ xs i v] j w]"
        (resolve "xs [ i ]≔ v [ j ]≔ w"));
  it "should ensure that prefix operators join the right form of their level"
    (fun () ->
      equal_string ~expected:"[⊖_ [⊖_ a]]" (level "⊖ ⊖ a");
      (* A prefix operator reaches over right-associative operators of its level… *)
      equal_string ~expected:"[⊖_ [_⊗_ a b]]" (level "⊖ a ⊗ b");
      equal_string ~expected:"[_⊗_ a [⊖_ b]]" (level "a ⊗ ⊖ b");
      (* … and is no operand of a left-associative or non-associative one. *)
      equal_string ~expected:"error" (level "⊖ a ⊕ b");
      equal_string ~expected:"error" (level "a ⊕ ⊖ b");
      equal_string ~expected:"error" (level "⊖ a ≈ b");
      (* Under a tighter operator it needs parentheses; over one it does not. *)
      equal_string ~expected:"error" (level "a * ⊖ b");
      equal_string ~expected:"[⊖_ [_*_ a b]]" (level "⊖ a * b"));
  it "should ensure that postfix operators join the left form of their level"
    (fun () ->
      equal_string ~expected:"[_‼ [_‼ a]]" (level "a ‼ ‼");
      equal_string ~expected:"[_⊕_ [_‼ a] b]" (level "a ‼ ⊕ b");
      equal_string ~expected:"[_‼ [_⊕_ a b]]" (level "a ⊕ b ‼");
      equal_string ~expected:"error" (level "a ‼ ⊗ b");
      equal_string ~expected:"error" (level "a ⊗ b ‼");
      equal_string ~expected:"error" (level "a ‼ * b");
      equal_string ~expected:"[_‼ [_*_ a b]]" (level "a * b ‼");
      (* The right form and the left form of one level do not combine. *)
      equal_string ~expected:"error" (level "⊖ a ‼"));
  it
    "should ensure that a section is the prefix or postfix operator that \
     remains" (fun () ->
      equal_string ~expected:"<before _⊕_ a>" (level "_⊕ a");
      equal_string ~expected:"<after _⊕_ a>" (level "a ⊕_");
      (* The open side follows the rule of a prefix or postfix operator, the
     other side the rule of the operator itself. *)
      equal_string ~expected:"<before _∘_ [_∘_ f g]>" (level "_∘ f ∘ g");
      equal_string ~expected:"error" (level "_⊕ a ⊕ b");
      equal_string ~expected:"<after _⊕_ [_⊕_ a b]>" (level "a ⊕ b ⊕_");
      equal_string ~expected:"error" (level "f ∘ g ∘_");
      equal_string ~expected:"error" (level "f ∘_ ∘ g");
      equal_string ~expected:"<before _⊕_ [_*_ a b]>" (level "_⊕ a * b");
      equal_string ~expected:"<after _⊕_ [_*_ a b]>" (level "a * b ⊕_");
      equal_string ~expected:"error" (level "a ⊕_ * b");
      (* A section of an operator with several parts keeps its inner holes. *)
      equal_string ~expected:"<before _⟨_⟩_ f b>" (level "_⟨ f ⟩ b");
      equal_string ~expected:"<after _⟨_⟩_ a f>" (level "a ⟨ f ⟩_");
      equal_string ~expected:"<after if_then_else_ c a>"
        (level "if c then a else_");
      (* A hole can only be left open where the operator has one. *)
      equal_string ~expected:"error" (level "_⊖ a");
      equal_string ~expected:"error" (level "a ‼_");
      equal_string ~expected:"error" (level "⊕_"));
  it "should ensure that two parts joined leave the hole between them open"
    (fun () ->
      equal_string ~expected:"<within 1 ⟨_,_⟩ a>" (resolve "⟨ a ,_⟩");
      equal_string ~expected:"<within 0 ⟨_,_⟩ b>" (resolve "⟨_, b ⟩");
      (* The other holes are read as if the open one had been filled. *)
      equal_string ~expected:"<within 1 ⟨_,_⟩ [_+_ a b]>"
        (resolve "⟨ a + b ,_⟩");
      equal_string ~expected:"<within 1 _[_]≔_ m v>" (resolve "m [_]≔ v");
      equal_string ~expected:"<within 0 if_then_else_ a b>"
        (resolve "if_then a else b");
      equal_string ~expected:"<within 0 if_then_ a>" (resolve "if_then a");
      (* A closed operator is an operand wherever it stands. *)
      equal_string ~expected:"(f <within 1 ⟨_,_⟩ a> c)" (resolve "f ⟨ a ,_⟩ c");
      equal_string ~expected:"[_+_ <within 1 ⟨_,_⟩ a> c]"
        (resolve "⟨ a ,_⟩ + c");
      equal_string ~expected:"<within 1 ⟨_,_⟩ <within 0 ⟨_,_⟩ b>>"
        (resolve "⟨ ⟨_, b ⟩ ,_⟩");
      (* A position that cannot be parsed is reported in the tokens as given. *)
      equal_string ~expected:"error at 3" (resolve "⟨ a ,_⟩ ⟩");
      equal_string ~expected:"error at 1" (resolve "a ,_⟩");
      (* Parts that do not follow each other in any operator are no token. *)
      equal_string ~expected:"(a ⟩_, b)" (resolve "a ⟩_, b"));
  it "should ensure that several joined parts leave every inner hole open"
    (fun () ->
      equal_string ~expected:"<within 1,2 _⟦_≈_⟧ c>" (resolve "c ⟦_≈_⟧");
      equal_string ~expected:"<within 0,1 if_then_else_ c>"
        (resolve "if_then_else c");
      (* The operand before the parts is a whole application or operator. *)
      equal_string ~expected:"<within 1,2 _⟦_≈_⟧ (f c)>" (resolve "f c ⟦_≈_⟧");
      (* An empty piece at an end opens that outer hole as well. *)
      equal_string ~expected:"<within 1,2 if_then_else_ c>"
        (resolve "if c then_else_");
      equal_string ~expected:"<within 0,1 _⟦_≈_⟧ a>" (resolve "_⟦_≈ a ⟧");
      (* An open last hole ends the operator, as in Agda's [placeholder End]:
         what follows is applied to the section. *)
      equal_string ~expected:"(<within 1,2 if_then_else_ c> a b)"
        (resolve "if c then_else_ a b");
      (* The operator still needs its remaining parts. *)
      equal_string ~expected:"error at 1" (resolve "f _⟦_≈");
      (* Parts out of order are no token. *)
      equal_string ~expected:"(c ≈_⟦_⟧)" (resolve "c ≈_⟦_⟧");
      equal_string ~expected:"error at 2" (resolve "c ⟦_≈_⟧ ⟧"));
  it "should retain a qualified head when a delimiter opens holes" (fun () ->
      let resolve name tokens =
        let op = Option.get (Mixfix.notation name (fixity Mixfix.Non 0.0)) in
        Mixfix.resolve (tokens [ op ])
      in
      let hom tail =
        resolve "Hom[_][_,_]" (fun ops ->
            Array.append
              [|
                Mixfix.Qualified_part ("Q.Hom[", "Hom[", ops); Mixfix.Atom "x";
              |]
              (tail ops))
      in
      (match
         hom (fun ops ->
             [| Mixfix.Joined ("][_,_]", [ "]["; ","; "]" ], ops) |])
       with
      | Ok (Mixfix.Section_holes (_, "Q.Hom[", [ 1; 2 ], [ Mixfix.Leaf "x" ]))
        ->
          ()
      | _ -> fail "two missing operands");
      (match
         hom (fun ops ->
             [|
               Mixfix.Part ("][", "][", ops);
               Mixfix.Atom "y";
               Mixfix.Joined (",_]", [ ","; "]" ], ops);
             |])
       with
      | Ok
          (Mixfix.Section
            (Mixfix.Within 2, _, "Q.Hom[", [ Mixfix.Leaf "x"; Mixfix.Leaf "y" ]))
        ->
          ()
      | _ -> fail "one missing operand");
      match
        resolve "pick_then_else_" (fun ops ->
            [|
              Mixfix.Qualified_part ("Q.pick", "pick", ops);
              Mixfix.Atom "x";
              Mixfix.Joined ("then_else_", [ "then"; "else"; "" ], ops);
            |])
      with
      | Ok (Mixfix.Section_holes (_, "Q.pick", [ 1; 2 ], [ Mixfix.Leaf "x" ]))
        ->
          ()
      | _ -> fail "inner and trailing missing operands");
  it "should keep joined holes open in a section with an open outer hole"
    (fun () ->
      let section name tokens =
        match Mixfix.notation name (fixity Mixfix.Non 0.0) with
        | Some notation -> (
            match Mixfix.resolve (Array.of_list (tokens [ notation ])) with
            | Ok tree -> show tree
            | Error position -> "error at " ^ string_of_int position)
        | None -> fail "not a notation"
      in
      equal_string ~expected:"(<within 0,2 if_then_else_ a> c b)"
        (section "if_then_else_" (fun only ->
             [
               Mixfix.Joined ("if_then", [ "if"; "then" ], only);
               Mixfix.Atom "a";
               Mixfix.Opening (Mixfix.After, "else_", "else", only);
               Mixfix.Atom "c";
               Mixfix.Atom "b";
             ]));
      equal_string ~expected:"<within 0,2 _⟦_≈_⟧ a>"
        (section "_⟦_≈_⟧" (fun only ->
             [
               Mixfix.Opening (Mixfix.Before, "_⟦", "⟦", only);
               Mixfix.Atom "a";
               Mixfix.Joined ("≈_⟧", [ "≈"; "⟧" ], only);
             ]));
      equal_string ~expected:"<within 0,2,3 _⟨_,_⟩_ a>"
        (section "_⟨_,_⟩_" (fun only ->
             [
               Mixfix.Opening (Mixfix.Before, "_⟨", "⟨", only);
               Mixfix.Atom "a";
               Mixfix.Joined (",_⟩_", [ ","; "⟩"; "" ], only);
             ]));
      (* A section without joined holes stays as the resolver left it. *)
      let notation name =
        Option.get (Mixfix.notation name (fixity Mixfix.Non 0.0))
      in
      let if_ = [ notation "if_then_else_" ] and pair = [ notation "⟨_,_⟩" ] in
      equal_string ~expected:"(<after if_then_else_ a c> <within 0 ⟨_,_⟩ b>)"
        (match
           Mixfix.resolve
             [|
               Mixfix.Part ("if", "if", if_);
               Mixfix.Atom "a";
               Mixfix.Part ("then", "then", if_);
               Mixfix.Atom "c";
               Mixfix.Opening (Mixfix.After, "else_", "else", if_);
               Mixfix.Joined ("⟨_,", [ "⟨"; "," ], pair);
               Mixfix.Atom "b";
               Mixfix.Part ("⟩", "⟩", pair);
             |]
         with
        | Ok tree -> show tree
        | Error position -> "error at " ^ string_of_int position));
  it "should ensure that unparsable sequences report how far they got"
    (fun () ->
      equal_string ~expected:"error at 1" (resolve "a +");
      equal_string ~expected:"error at 0" (resolve "+ a");
      equal_string ~expected:"error at 2" (resolve "a + +");
      equal_string ~expected:"error at 3" (resolve "⟨ a , b");
      match Mixfix.resolve [||] with
      | Error 0 | Error -1 -> ()
      | _ -> fail "an empty sequence parsed");
  (* An operator continues only with its own parts, in order, each spelled as
   the operator spells it and naming the operator among its candidates. *)
  it "should ensure that operators continue only with their own parts"
    (fun () ->
      equal_string ~expected:"error at 0" (resolve "then c then a else b");
      equal_string ~expected:"error" (level "if c then a then");
      equal_string ~expected:"error" (level "if c then a then_");
      (* Only an operator of one part is a section [e ∙_] of its first part. *)
      equal_string ~expected:"error" (level "a ⟨_");
      equal_string ~expected:"error" (level "_⟩ f ⟩ b");
      let if_then =
        List.filter
          (fun (notation : Mixfix.notation) -> notation.name = "if_then_")
          notations
      in
      let stranger =
        [|
          Mixfix.Part ("if", "if", if_then);
          Mixfix.Atom "c";
          Mixfix.Part ("then", "then", []);
          Mixfix.Atom "a";
        |]
      in
      require
        (Result.is_error (Mixfix.resolve stranger))
        "a part that does not name the operator continued it");
  it "should let a qualified first part select its plain delimiters" (fun () ->
      let choices =
        [ Option.get (Mixfix.notation "if_then_" Mixfix.default_fixity) ]
      in
      let first = Mixfix.Qualified_part ("M.if", "if", choices) in
      let phrase delimiter =
        [| first; Mixfix.Atom "c"; delimiter; Mixfix.Atom "a" |]
      in
      assert (
        Mixfix.resolve (phrase (Mixfix.Part ("then", "then", [])))
        = Ok
            (Mixfix.Operator
               ("if_then_", "M.if", [ Mixfix.Leaf "c"; Mixfix.Leaf "a" ])));
      assert (
        Result.is_error
          (Mixfix.resolve
             (phrase (Mixfix.Qualified_part ("M.then", "then", choices))))));
  (* An infix operator of another level is no part of a right form. *)
  it "should ensure that right forms take operators of their own level"
    (fun () ->
      equal_string ~expected:"[_∷_ [-_ a] b]" (resolve "- a ∷ b");
      equal_string ~expected:"error" (level "a * _⊕ b");
      equal_string ~expected:"<before _‼>" (level "_‼");
      (* A section with no hole after its part is closed: it is applied. *)
      equal_string ~expected:"(<before _‼> a)" (level "_‼ a"));
  (* One step for the atom, then one for each attempt at an operator and each
   operand: [a + b] costs three. *)
  it "should ensure that every attempt costs a step" (fun () ->
      let exhausted max_steps words =
        match Mixfix.resolve ~max_steps (tokens words) with
        | _ -> false
        | exception Mixfix.Resource_exhausted -> true
      in
      require (not (exhausted 1 [ "a" ])) "one atom needs one step";
      require (exhausted 0 [ "a" ]) "no step resolved an atom";
      require (not (exhausted 3 [ "a"; "+"; "b" ])) "an infix needs three steps";
      require (exhausted 2 [ "a"; "+"; "b" ]) "an attempt cost no step");
  it "should bound names are never operator parts" (fun () ->
      equal_string ~expected:"(a + b)" (resolve ~bound:[ "+" ] "a + b"));
  it "should allow a nested operator to begin with an enclosing delimiter"
    (fun () ->
      equal_string ~expected:"[_step_more_ a b c]" (resolve "a step b more c");
      equal_string ~expected:"[_step_more_ a [_more_ok_ b f c] d]"
        (resolve "a step b more f ok c more d");
      require
        (Result.is_error
           (Mixfix.resolve
              (tokens [ "a"; "step"; "b"; "more"; "f"; "ok"; "c" ])))
        "the nested operator consumed the only enclosing delimiter");
  it "should retry a shorter judgement when a delimiter would be stranded"
    (fun () ->
      equal_string ~expected:"[_×_ [_⊢_≃_ g a b] [_∶_∈_ x t d]]"
        (resolve "g ⊢ a ≃ b × x ∶ t ∈ d");
      equal_string ~expected:"[_⊢_≃_∶_ g a b t]" (resolve "g ⊢ a ≃ b ∶ t");
      equal_string ~expected:"[[_] [_⊢_≃_∶_ g a b t]]"
        (resolve "[ g ⊢ a ≃ b ∶ t ]");
      require
        (String.starts_with ~prefix:"error" (resolve "g ⊢ a ≃ b × x ∶ t ∈"))
        "a missing final operand was accepted");
  it "should reserve the last repeated delimiter for the enclosing operator"
    (fun () ->
      equal_string ~expected:"[_∙∙_∙∙_ a [_∙∙_∙∙_ b c d] e]"
        (resolve "a ∙∙ b ∙∙ c ∙∙ d ∙∙ e");
      equal_string ~expected:"[_∙∙_∙∙_ a [_∙∙_∙∙_ b [_∙∙_∙∙_ c d e] f] g]"
        (resolve "a ∙∙ b ∙∙ c ∙∙ d ∙∙ e ∙∙ f ∙∙ g");
      equal_string
        ~expected:"[_∙∙_∙∙_ a [_∙∙_∙∙_ (b x y) [_∙∙_∙∙_ c d e] f] (g z)]"
        (resolve "a ∙∙ b x y ∙∙ c ∙∙ d ∙∙ e ∙∙ f ∙∙ g z");
      require
        (String.starts_with ~prefix:"error"
           (resolve "a ∙∙ b ∙∙ c ∙∙ d ∙∙ e ∙∙ f"))
        "an unpaired delimiter closed a ternary chain";
      require
        (Result.is_error
           (Mixfix.resolve (tokens [ "a"; "∙∙"; "b"; "∙∙"; "c"; "∙∙"; "d" ])))
        "an incomplete ternary chain parsed");
  it "should charge the retry for a nested chain to the original budget"
    (fun () ->
      let chain =
        tokens (List.init 401 (fun i -> if i mod 2 = 0 then "a" else "∙∙"))
      in
      raises ~expected:"Mixfix.Resource_exhausted"
        ~matches:(function Mixfix.Resource_exhausted -> true | _ -> false)
        (fun () -> ignore (Mixfix.resolve ~max_steps:100 chain));
      require
        (Result.is_ok (Mixfix.resolve ~max_steps:10_000 chain))
        "a chain of 100 nested ternary operators did not parse");
  it "should ensure that backtracking is bounded" (fun () ->
      let words =
        List.init 200 (fun index -> if index mod 2 = 0 then "a" else "+")
      in
      raises ~expected:"Mixfix.Resource_exhausted"
        ~matches:(function Mixfix.Resource_exhausted -> true | _ -> false)
        (fun () -> ignore (Mixfix.resolve ~max_steps:10 (tokens words)));
      invalid_argument (fun () -> ignore (Mixfix.resolve ~max_steps:(-1) [||]));
      (* A long chain stays linear in practice. *)
      match Mixfix.resolve ~max_steps:10_000 (tokens (words @ [ "a" ])) with
      | Ok _ -> ()
      | Error _ -> fail "a long left-associative chain did not parse");
  it "should parse each hole once in chains whose operators share a part"
    (fun () ->
      (* Equational reasoning: both step forms begin with [≈⟨], so the hole
         of a step that ends with [⟨] is first tried up to a [⟩]. Without
         remembering parsed holes, [⟨] then opens [_⟨_⟩_] over the rest of
         the chain, and the attempts grow exponentially with its length. *)
      let chain =
        List.filter_map
          (fun (name, fixity) -> Mixfix.notation name fixity)
          [
            ("begin_", fixity Mixfix.Non 1.0);
            ("_≈⟨_⟩_", fixity Mixfix.Right 2.0);
            ("_≈⟨_⟨_", fixity Mixfix.Right 2.0);
            ("_∎", fixity Mixfix.Non 3.0);
            ("_⟨_⟩_", fixity Mixfix.Left 0.0);
            ("_$_", fixity Mixfix.Right (-1.0));
          ]
      in
      let token word =
        match
          List.filter
            (fun (notation : Mixfix.notation) ->
              Array.exists (String.equal word) notation.parts)
            chain
        with
        | [] -> Mixfix.Atom word
        | candidates -> Mixfix.Part (word, word, candidates)
      in
      let steps = 16 in
      let words =
        "begin" :: "x0"
        :: List.concat
             (List.init steps (fun index ->
                  let close = if index mod 3 = 0 then "⟩" else "⟨" in
                  [
                    "≈⟨"; "p"; "$"; "q"; close; "x" ^ string_of_int (index + 1);
                  ]))
        @ [ "∎" ]
      in
      let rec expected index =
        if index = steps then "[_∎ x" ^ string_of_int index ^ "]"
        else
          Printf.sprintf "[%s x%d [_$_ p q] %s]"
            (if index mod 3 = 0 then "_≈⟨_⟩_" else "_≈⟨_⟨_")
            index
            (expected (index + 1))
      in
      match
        Mixfix.resolve ~max_steps:5_000 (Array.of_list (List.map token words))
      with
      | Ok tree ->
          equal_string ~expected:("[begin_ " ^ expected 0 ^ "]") (show tree)
      | Error position -> failf "the chain stopped at token %d" position)
