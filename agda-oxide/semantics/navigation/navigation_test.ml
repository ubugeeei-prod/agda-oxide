let describe, require, equal_int = Test.(describe, require, equal_int)
let equal_string, assert_eq, fail = Test.(equal_string, assert_eq, fail)

let () =
  describe "navigation" @@ fun it ->
  let symbol ?(kind = Navigation.Function) ?type_ ?site name =
    {
      Navigation.name;
      qualified = "M." ^ name;
      kind;
      type_;
      module_name = Some "M";
      builtins = [];
      site;
      relation = Navigation.Unrelated;
    }
  in
  let occurrence ?(name = "x") start length =
    { Navigation.start; length; symbol = symbol name }
  in
  let spans index =
    List.map
      (fun (occurrence : Navigation.occurrence) ->
        (occurrence.start, occurrence.length, occurrence.symbol.name))
      (Navigation.occurrences index)
  in
  let name_at index offset =
    Option.map
      (fun (occurrence : Navigation.occurrence) -> occurrence.symbol.name)
      (Navigation.find index ~offset)
  in
  it "should find the occurrence containing a byte" (fun () ->
      let index =
        Navigation.build ~source_length:20 ~truncated:false
          [ occurrence ~name:"a" 0 3; occurrence ~name:"b" 5 2 ]
      in
      assert_eq ~expected:(Some "a") (name_at index 0);
      assert_eq ~expected:(Some "a") (name_at index 2);
      assert_eq ~expected:None (name_at index 3);
      assert_eq ~expected:(Some "b") (name_at index 6);
      assert_eq ~expected:None (name_at index 7));
  it "should name the occurrence a cursor follows" (fun () ->
      let index =
        Navigation.build ~source_length:20 ~truncated:false
          [ occurrence ~name:"a" 0 3; occurrence ~name:"b" 3 2 ]
      in
      let at offset =
        Option.map
          (fun (occurrence : Navigation.occurrence) -> occurrence.symbol.name)
          (Navigation.at_cursor index ~offset)
      in
      assert_eq ~expected:(Some "b") (at 3);
      assert_eq ~expected:(Some "b") (at 5);
      assert_eq ~expected:None (at 6));
  it "should return the innermost of nested spans" (fun () ->
      let index =
        Navigation.build ~source_length:20 ~truncated:false
          [
            occurrence ~name:"outer" 0 10;
            occurrence ~name:"inner" 2 3;
            occurrence ~name:"last" 7 2;
          ]
      in
      assert_eq ~expected:(Some "outer") (name_at index 1);
      assert_eq ~expected:(Some "inner") (name_at index 3);
      assert_eq ~expected:(Some "outer") (name_at index 6);
      assert_eq ~expected:(Some "last") (name_at index 8);
      assert_eq ~expected:(Some "outer") (name_at index 9));
  it "should keep the latest recording of a span" (fun () ->
      let index =
        Navigation.build ~source_length:20 ~truncated:false
          [ occurrence ~name:"first" 4 2; occurrence ~name:"second" 4 2 ]
      in
      assert_eq ~expected:[ (4, 2, "second") ] (spans index));
  it "should drop spans outside the source, empty spans, and partial overlaps"
    (fun () ->
      let index =
        Navigation.build ~source_length:10 ~truncated:true
          [
            occurrence ~name:"kept" 0 4;
            occurrence ~name:"overlap" 2 4;
            occurrence ~name:"empty" 6 0;
            occurrence ~name:"past" 8 3;
            occurrence ~name:"negative" (-1) 2;
            occurrence ~name:"end" 9 1;
          ]
      in
      assert_eq ~expected:[ (0, 4, "kept"); (9, 1, "end") ] (spans index);
      require (Navigation.truncated index) "the recorder's truncation is kept");
  it "should agree with a linear search for the shortest containing span"
    (fun () ->
      let state = Random.State.make [| 17 |] in
      for _ = 1 to 400 do
        let length = 1 + Random.State.int state 40 in
        let recorded =
          List.init (Random.State.int state 12) (fun order ->
              let start = Random.State.int state length in
              let span = Random.State.int state (length - start + 1) in
              occurrence ~name:(string_of_int order) start span)
        in
        let index =
          Navigation.build ~source_length:length ~truncated:false recorded
        in
        let kept = Navigation.occurrences index in
        List.iter
          (fun (occurrence : Navigation.occurrence) ->
            require
              (occurrence.start >= 0 && occurrence.length > 0
              && occurrence.start + occurrence.length <= length)
              "a kept span lies within the source")
          kept;
        for offset = -1 to length do
          let containing =
            List.filter
              (fun (occurrence : Navigation.occurrence) ->
                occurrence.start <= offset
                && offset < occurrence.start + occurrence.length)
              kept
          in
          let expected =
            List.fold_left
              (fun best (occurrence : Navigation.occurrence) ->
                match best with
                | Some (shortest : Navigation.occurrence)
                  when shortest.length <= occurrence.length ->
                    best
                | _ -> Some occurrence)
              None containing
          in
          let found = Navigation.find index ~offset in
          match (expected, found) with
          | None, None -> ()
          | Some expected, Some found ->
              equal_int ~expected:expected.start found.start;
              equal_int ~expected:expected.length found.length;
              List.iter
                (fun (outer : Navigation.occurrence) ->
                  require
                    (outer.start <= found.start
                    && found.start + found.length <= outer.start + outer.length
                    )
                    "every containing span contains the answer")
                containing
          | _ -> fail "find disagrees with the linear search"
        done
      done);
  let site text start =
    {
      Navigation.site_module = "M";
      path = "M.agda";
      source = Source.of_string text;
      site_start = start;
      site_length = 1;
    }
  in
  let documentation text marker =
    let start =
      let rec search index =
        if String.sub text index (String.length marker) = marker then index
        else search (index + 1)
      in
      search 0
    in
    Navigation.documentation (site text start)
  in
  it "should read the line comments right before a declaration" (fun () ->
      let text =
        "module M where\n\n\
         -- unrelated\n\n\
         -- | Addition.\n\
         --   Total.\n\
         f : Set\n"
      in
      assert_eq ~expected:(Some "Addition.\nTotal.") (documentation text "f :"));
  it "should read an indented comment before a constructor" (fun () ->
      let text = "data N : Set where\n  -- The base.\n  zero : N\n" in
      assert_eq ~expected:(Some "The base.") (documentation text "zero"));
  it "should read a nested block comment ending the previous line" (fun () ->
      let text = "{- Outer {- inner -} text -}\nf : Set\n" in
      assert_eq ~expected:(Some "Outer {- inner -} text")
        (documentation text "f :"));
  it "should not take a pragma, a separated comment, or an operator" (fun () ->
      assert_eq ~expected:None
        (documentation "{-# BUILTIN NATURAL N #-}\nf : Set\n" "f :");
      assert_eq ~expected:None (documentation "-- far\n\nf : Set\n" "f :");
      assert_eq ~expected:None (documentation "x --> y\nf : Set\n" "f :");
      assert_eq ~expected:None (documentation "f : Set\n" "f :"));
  it "should name embedded modules by a stable URI" (fun () ->
      equal_string ~expected:"agx-builtin:/Agda.Builtin.Nat.agda"
        (Navigation.builtin_uri "Agda.Builtin.Nat");
      assert_eq ~expected:(Some "Agda.Builtin.Nat")
        (Navigation.builtin_uri_module "agx-builtin:/Agda.Builtin.Nat.agda");
      assert_eq ~expected:None
        (Navigation.builtin_uri_module "agx-builtin:/a/b.agda");
      assert_eq ~expected:None
        (Navigation.builtin_uri_module "file:///Agda.Builtin.Nat.agda");
      assert_eq ~expected:(Some "Agda.Builtin.Nat")
        (Navigation.builtin_module ~path:"<builtin>/Agda.Builtin.Nat");
      assert_eq ~expected:None (Navigation.builtin_module ~path:"/tmp/A.agda"));
  it "should describe a symbol with its type, module, builtins, and comment"
    (fun () ->
      let text = "-- Successor.\nsuc : N → N\n" in
      let occurrence =
        {
          Navigation.start = 0;
          length = 3;
          symbol =
            {
              Navigation.name = "suc";
              qualified = "Agda.Builtin.Nat.suc";
              kind = Navigation.Constructor;
              type_ = Some "Nat → Nat";
              module_name = Some "Agda.Builtin.Nat";
              builtins = [ "SUC" ];
              relation = Navigation.Constructor_of "Nat";
              site =
                Some
                  {
                    (site text 14) with
                    Navigation.path = "<builtin>/Agda.Builtin.Nat";
                  };
            };
        }
      in
      equal_string
        ~expected:
          "```agda\n\
           suc : Nat → Nat\n\
           ```\n\n\
           **constructor** of `Nat` · `Agda.Builtin.Nat.suc` · module \
           `Agda.Builtin.Nat` · `{-# BUILTIN SUC #-}` · embedded builtin \
           module\n\n\
           ---\n\n\
           Successor."
        (Navigation.hover occurrence));
  it "should describe a variable by its type in context" (fun () ->
      let occurrence =
        {
          Navigation.start = 0;
          length = 1;
          symbol =
            {
              (symbol ~kind:Navigation.Variable ~type_:"Nat" "n") with
              Navigation.qualified = "n";
              module_name = None;
            };
        }
      in
      equal_string ~expected:"```agda\nn : Nat\n```\n\n**bound variable**"
        (Navigation.hover occurrence));
  it "should list a datatype's constructors and wrap a long signature"
    (fun () ->
      let member member_name member_type =
        { Navigation.member_name; member_type = Some member_type }
      in
      let data =
        {
          Navigation.start = 0;
          length = 3;
          symbol =
            {
              (symbol ~kind:Navigation.Datatype ~type_:"Set" "Nat") with
              relation =
                Navigation.Constructors
                  [ member "zero" "Nat"; member "suc" "Nat → Nat" ];
            };
        }
      in
      equal_string
        ~expected:
          "```agda\n\
           data Nat : Set\n\
           ```\n\n\
           **data type** · `M.Nat` · module `M` · provided by the checker\n\n\
           Constructors:\n\
           ```agda\n\
           zero : Nat\n\
           suc  : Nat → Nat\n\
           ```"
        (Navigation.hover data);
      equal_string
        ~expected:
          "transport\n\
          \  : {A B : Set} {C : Set₁} (p : A ≡ B)\n\
          \  → A\n\
          \  → B\n\
          \  → SomeVeryLongTypeName A B p"
        (Navigation.signature "transport"
           "{A : Set} → {B : Set} → {C : Set₁} → (p : A ≡ B) → A → B → \
            SomeVeryLongTypeName A B p");
      equal_string
        ~expected:
          "_++_ : {A : Set} {m n : Nat} → Vec A m → Vec A n → Vec A (n + m)"
        (Navigation.signature "_++_"
           "{A : Set} → {m : Nat} → {n : Nat} → Vec A m → Vec A n → Vec A (n + \
            m)"))
