let describe, require, equal_string = Test.(describe, require, equal_string)

let () =
  describe "print" @@ fun it ->
  let set = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in

  let set_value = Term.VSort (Term.VUniverse Term.zero_level) in

  let state () =
    let st = Term.create () in
    let add name =
      Term.add_global st ~name ~type_:set ~type_value:set_value Term.Axiom
    in
    let plus = add "M._+_" in
    let cons = add "_∷_" in
    let ite = add "if_then_else_" in
    let neg = add "¬_" in
    let f = add "f" in
    (st, plus, cons, ite, neg, f)
  in

  let app fn arguments =
    List.fold_left (fun fn argument -> Term.App (fn, argument)) fn arguments
  in
  it "should show a named metavariable by its name alone" (fun () ->
      let st, _, _, _, _, f = state () in
      let meta_name = function 3 -> Some "m" | _ -> None in
      let show = Print.print ~meta_name st [ "x" ] in
      equal_string ~expected:"f m" (show (Term.App (Term.Def f, Term.Meta 3)));
      equal_string ~expected:"f m"
        (show (Term.App (Term.Def f, Term.App (Term.Meta 3, Term.Var 0))));
      equal_string ~expected:"f (_4 x)"
        (show (Term.App (Term.Def f, Term.App (Term.Meta 4, Term.Var 0)))));
  it "should preserve partial paths and group fully applied paths" (fun () ->
      let st, _, _, _, _, f = state () in
      let path_apply =
        Term.add_global st ~name:"primPApp" ~type_:set ~type_value:set_value
          (Term.Primitive Term.Path_apply)
      in
      let p, x, y = Term.(var 2, var 1, var 0) in
      let partial = app (Term.Def path_apply) [ set; set; set; set; p ] in
      let first = Term.App (partial, x) in
      let second = Term.App (first, y) in
      let show = Print.print st [ "y"; "x"; "p" ] in
      equal_string ~expected:"primPApp Set Set Set Set p" (show partial);
      equal_string ~expected:"p x" (show first);
      equal_string ~expected:"p x y" (show second);
      equal_string ~expected:"f (p x y)" (show (Term.App (Term.Def f, second))));
  it "should take the extra leading arguments of an operator as parameters"
    (fun () ->
      let st, _, _, _, _, _ = state () in
      (* The type binds the module parameter A explicitly as well. *)
      let explicit = Term.explicit "_" in
      let type_ =
        List.fold_left
          (fun codomain _ -> Term.Pi (explicit, set, codomain))
          set [ (); (); () ]
      in
      let equal =
        Term.add_global st ~name:"_≡_" ~type_ ~type_value:set_value Term.Axiom
      in
      equal_string ~expected:"x ≡ y"
        (Print.print st [ "y"; "x"; "A" ]
           (app (Term.Def equal) Term.[ var 2; var 1; var 0 ])));
  it "should ensure that operators print in mixfix form" (fun () ->
      let st, plus, cons, ite, neg, f = state () in
      let show = Print.print st [ "y"; "x" ] in
      equal_string ~expected:"x + y"
        (show (app (Term.Def plus) [ Term.Var 1; Term.Var 0 ]));
      equal_string ~expected:"f (x + y)"
        (show
           (Term.App (Term.Def f, app (Term.Def plus) [ Term.Var 1; Term.Var 0 ])));
      equal_string ~expected:"f x + y"
        (show
           (app (Term.Def plus)
              [ Term.App (Term.Def f, Term.Var 1); Term.Var 0 ]));
      equal_string ~expected:"x ∷ (y ∷ x)"
        (show
           (app (Term.Def cons)
              [ Term.Var 1; app (Term.Def cons) [ Term.Var 0; Term.Var 1 ] ]));
      equal_string ~expected:"if x then y else x"
        (show (app (Term.Def ite) [ Term.Var 1; Term.Var 0; Term.Var 1 ]));
      equal_string ~expected:"¬ x" (show (Term.App (Term.Def neg, Term.Var 1)));
      (* Leading arguments beyond the holes are hidden parameters and not shown. *)
      equal_string ~expected:"x + y"
        (show (app (Term.Def plus) [ set; Term.Var 1; Term.Var 0 ]));
      (* An operator that is not fully applied prints by name. *)
      equal_string ~expected:"_+_ x"
        (show (Term.App (Term.Def plus, Term.Var 1)));
      equal_string ~expected:"_+_" (show (Term.Def plus)));
  it "should show the visible arguments of an operator by its telescope"
    (fun () ->
      let st, _, _, _, _, f = state () in
      let hidden =
        { (Term.explicit "A") with Term.visibility = Term.Implicit }
      in
      (* [_•_ : {A : Set} → A → A → A] *)
      let type_ =
        Term.Pi
          ( hidden,
            set,
            Term.Pi
              ( Term.explicit "",
                Term.Var 0,
                Term.Pi (Term.explicit "", Term.Var 1, Term.Var 2) ) )
      in
      let op =
        Term.add_global st ~name:"_•_" ~type_ ~type_value:set_value Term.Axiom
      in
      let show = Print.print st [ "y"; "x" ] in
      equal_string ~expected:"x • y"
        (show (app (Term.Def op) [ set; Term.Var 1; Term.Var 0 ]));
      (* A partial application is not read as [Set • x]. *)
      equal_string ~expected:"_•_ x"
        (show (app (Term.Def op) [ set; Term.Var 1 ]));
      equal_string ~expected:"f (_•_ x)"
        (show (Term.App (Term.Def f, app (Term.Def op) [ set; Term.Var 1 ])));
      equal_string ~expected:"_•_" (show (Term.App (Term.Def op, set))));
  it "should ensure that binders show their visibility and relevance" (fun () ->
      let st, _, _, _, _, _ = state () in
      let show = Print.print st [] in
      equal_string ~expected:"Set → Set"
        (show (Term.Pi (Term.explicit "_", set, set)));
      equal_string ~expected:"(A : Set) → A"
        (show (Term.Pi (Term.explicit "A", set, Term.Var 0)));
      let hidden =
        { (Term.explicit "A") with Term.visibility = Term.Implicit }
      in
      equal_string ~expected:"{A : Set} → A"
        (show (Term.Pi (hidden, set, Term.Var 0)));
      let instance =
        { (Term.explicit "A") with Term.visibility = Term.Instance }
      in
      equal_string ~expected:"⦃ A : Set ⦄ → A"
        (show (Term.Pi (instance, set, Term.Var 0)));
      let irrelevant = { (Term.explicit "_") with Term.irrelevant = true } in
      equal_string ~expected:".Set → Set"
        (show (Term.Pi (irrelevant, set, set)));
      equal_string ~expected:"(Set → Set) → Set"
        (show
           (Term.Pi
              (Term.explicit "_", Term.Pi (Term.explicit "_", set, set), set)));
      equal_string ~expected:"λ x → x"
        (show (Term.Lam (Term.explicit "x", Term.Var 0)));
      equal_string ~expected:"λ {A} → A" (show (Term.Lam (hidden, Term.Var 0))));
  it "should bound names avoid capture" (fun () ->
      let st, _, _, _, _, _ = state () in
      equal_string ~expected:"λ x₁ → x"
        (Print.print st [ "x" ] (Term.Lam (Term.explicit "x", Term.Var 1)));
      equal_string ~expected:"λ x₁ → x₁"
        (Print.print st [ "x" ] (Term.Lam (Term.explicit "x", Term.Var 0)));
      equal_string ~expected:"λ x₂ → x₂"
        (Print.print st [ "x₁"; "x" ]
           (Term.Lam (Term.explicit "x", Term.Var 0)));
      equal_string ~expected:"@3" (Print.print st [ "x" ] (Term.Var 3)));
  it "should preserve grouping through nested binders and projections"
    (fun () ->
      let st, plus, _, _, _, f = state () in
      let field =
        Term.add_global st ~name:"M.field" ~type_:set ~type_value:set_value
          Term.Axiom
      in
      let show = Print.print st [ "y"; "x" ] in
      let sum = app (Term.Def plus) [ Term.Var 1; Term.Var 0 ] in
      equal_string ~expected:"λ a → λ b → a"
        (show
           (Term.Lam
              (Term.explicit "a", Term.Lam (Term.explicit "b", Term.Var 1))));
      equal_string ~expected:"Set → Set → Set"
        (show
           (Term.Pi
              (Term.explicit "_", set, Term.Pi (Term.explicit "_", set, set))));
      equal_string ~expected:"(A : Set → Set) → A"
        (show
           (Term.Pi
              ( Term.explicit "A",
                Term.Pi (Term.explicit "_", set, set),
                Term.Var 0 )));
      equal_string ~expected:"x + y → Set"
        (show (Term.Pi (Term.explicit "A", sum, set)));
      equal_string ~expected:"field (x + y)" (show (Term.Proj (sum, 0, field)));
      equal_string ~expected:"field (f x)"
        (show (Term.Proj (Term.App (Term.Def f, Term.Var 1), 0, field)));
      equal_string ~expected:"f (field x)"
        (show (Term.App (Term.Def f, Term.Proj (Term.Var 1, 0, field))));
      equal_string ~expected:"f (Set y)"
        (show (Term.App (Term.Def f, Term.Sort (Term.Universe (Term.Var 0))))));
  it "should keep record receivers grouped in postfix notation" (fun () ->
      let st, plus, _, _, _, f = state () in
      let field name =
        Term.add_global st ~name ~type_:set ~type_value:set_value Term.Axiom
      in
      let project, leaf, operator =
        (field "M.field", field "M.leaf", field "M.|_|")
      in
      let show = Print.print ~projections:Postfix st [ "y"; "x" ] in
      let first = Term.Proj (Term.Var 1, 0, project) in
      equal_string ~expected:"x .field .leaf"
        (show (Term.Proj (first, 0, leaf)));
      equal_string ~expected:"f (x .field)"
        (show (Term.App (Term.Def f, first)));
      equal_string ~expected:"f x .field"
        (show (Term.Proj (Term.App (Term.Def f, Term.Var 1), 0, project)));
      equal_string ~expected:"(x + y) .field"
        (show
           (Term.Proj
              (app (Term.Def plus) [ Term.Var 1; Term.Var 0 ], 0, project)));
      equal_string ~expected:"|_| x"
        (show (Term.Proj (Term.Var 1, 0, operator))));
  it "should ensure that sorts and literals print compactly" (fun () ->
      let st, _, _, _, _, _ = state () in
      let show = Print.print st [ "ℓ" ] in
      let suc level = Term.App (Term.Def Term.level_suc, level) in
      equal_string ~expected:"Set" (show set);
      equal_string ~expected:"Set₁"
        (show (Term.Sort (Term.Universe (suc (Term.Def Term.level_zero)))));
      equal_string ~expected:"Set₁₂"
        (show
           (Term.Sort
              (Term.Universe
                 (List.fold_left
                    (fun level _ -> suc level)
                    (Term.Def Term.level_zero) (List.init 12 Fun.id)))));
      equal_string ~expected:"Set ℓ"
        (show (Term.Sort (Term.Universe (Term.Var 0))));
      equal_string ~expected:"Set (lsuc ℓ)"
        (show (Term.Sort (Term.Universe (suc (Term.Var 0)))));
      equal_string ~expected:"Prop"
        (show (Term.Sort (Term.Proposition (Term.Def Term.level_zero))));
      equal_string ~expected:"Setω" (show (Term.Sort (Term.Omega 0)));
      equal_string ~expected:"Setω₁" (show (Term.Sort (Term.Omega 1)));
      equal_string ~expected:"Propω"
        (show (Term.Sort (Term.Proposition_omega 0)));
      equal_string ~expected:"Propω₂"
        (show (Term.Sort (Term.Proposition_omega 2)));
      equal_string ~expected:"42" (show (Term.Lit (Term.Nat 42)));
      equal_string ~expected:"_5" (show (Term.Meta 5));
      equal_string ~expected:"_7" (show (Term.Lit (Term.Metavariable 7)));
      equal_string ~expected:"SSet"
        (show (Term.Sort (Term.Strict (Term.Def Term.level_zero))));
      equal_string ~expected:"SSetω" (show (Term.Sort (Term.Strict_omega 0)));
      equal_string ~expected:"SSetω₃" (show (Term.Sort (Term.Strict_omega 3)));
      equal_string ~expected:"IUniv" (show (Term.Sort Term.Interval_universe));
      equal_string ~expected:"LevelUniv" (show (Term.Sort Term.Level_universe));
      equal_string ~expected:"SizeUniv" (show (Term.Sort Term.Size_universe));
      (* A copied name prints the last part of the spelling it was copied under. *)
      equal_string ~expected:"quote x"
        (show
           (Term.Lit
              (Term.Name
                 (Term.Copied_name
                    {
                      target = 0;
                      refixed = None;
                      stamp = 1;
                      before_global = 0;
                      spelling = "M.N.x";
                      erased = false;
                    }))));
      require
        (Print.closed_level (suc (suc (Term.Def Term.level_zero))) = Some 2)
        "closed level";
      require
        (Print.closed_level (suc (Term.Var 0)) = None)
        "an open level is closed");
  it "should show only the visible text and escape literal delimiters"
    (fun () ->
      let st, _, _, _, _, _ = state () in
      let show = Print.print st [] in
      equal_string ~expected:"\"\\n\\\"\""
        (show (Term.Lit (Term.Text ("x\n\"", 1))));
      equal_string ~expected:"'\\x732b'"
        (show (Term.Lit (Term.Character 0x732b))));
  it "should print the full unsigned range of a word literal" (fun () ->
      let st, _, _, _, _, _ = state () in
      let word =
        Term.Lit (Term.Word { high = 0xffff_ffff; low = 0xffff_ffff })
      in
      equal_string ~expected:"word64[18446744073709551615]"
        (Print.print st [] word));
  it "should abbreviate an argument only after crossing the output limit"
    (fun () ->
      let st, _, _, _, _, _ = state () in
      let call = Term.App (Term.Var 0, Term.Lit (Term.Nat 42)) in
      let at_limit = String.make 65_535 'f'
      and above = String.make 65_536 'f' in
      equal_string ~expected:(at_limit ^ " 42")
        (Print.print st [ at_limit ] call);
      equal_string ~expected:(above ^ " …") (Print.print st [ above ] call));
  it "should ensure that output is bounded" (fun () ->
      let st, _, _, _, _, f = state () in
      let rec deep count =
        if count = 0 then Term.Var 0 else Term.App (Term.Def f, deep (count - 1))
      in
      let text = Print.print st [ "x" ] (deep 100_000) in
      require
        (String.length text < 200_000)
        "an enormous term was printed in full")
