let describe, assert_eq, equal_string, invalid_argument, raises =
  Test.(describe, assert_eq, equal_string, invalid_argument, raises)

let scan text = Lex.scan (Source.of_string text)
let parse text = Parse.parse (scan text)

let concrete source =
  let rec after_header = function
    | "concrete" :: rows -> String.concat "\n" rows
    | _ :: rows -> after_header rows
    | [] -> Test.fail "missing concrete section"
  in
  Lossless_dump.render (parse source)
  |> String.split_on_char '\n' |> after_header

let () =
  describe "syntax dump" @@ fun it ->
  it "should represent an empty source with an empty root" (fun () ->
      let syntax = parse "" in
      equal_string ~expected:"agx-ir lossless v1\ntree\n  root 0..0\nconcrete\n"
        (Lossless_dump.render ~max_depth:1 syntax);
      raises ~expected:"nesting budget"
        ~matches:(function
          | Lossless_dump.Resource_exhausted Nesting -> true | _ -> false)
        (fun () -> ignore (Lossless_dump.render ~max_depth:0 syntax)));
  it
    "should snapshot concrete shape with Unicode, trivia, and a syntax template"
    (fun () ->
      let source =
        "α : Set → Set\r\nα x = (λ y → y) x\t-- comment\r\nsyntax α x = ⟨ x ⟩\n"
      in
      let dump = Lossless_dump.render (parse source) in
      equal_string ~expected:dump (Lossless_dump.render (parse source));
      Snap.check ~file:".snap/syntax.snap"
        ~path:"agda-oxide/syntax/dump/.snap/syntax.snap" dump);
  it "should render a module header and preserve ordered import directives"
    (fun () ->
      let source =
        {|{-# OPTIONS --safe #-}
module Demo (T : Set) where
open import A using (x; module M) hiding (y) renaming (module B to C) public
module N = A
|}
      in
      equal_string
        ~expected:
          {|  preamble
    pragma anchor 0..22
  module_header
    name/ident 30..34
    binding explicit
      name 36..37
      type/ident 40..43
  open_import anchor 51..55
    module/ident 63..64
    using
      name 72..73
      name/module 82..83
    hiding
      name 93..94
    renaming
      from/module 113..114
      to 118..119
    public
  module_alias anchor 128..134
    name 135..136
    target/ident 139..140
|}
        (concrete source));
  it "should render a rename's fixity at its source keyword" (fun () ->
      let source = "open M renaming (_+_ to infixr -0.5 _⋆_)\n" in
      assert_eq
        ~expected:
          {|  open anchor 0..4
    module/ident 5..6
    renaming
      from 17..20
      fixity -0.5 24..30
      to 36..41
|}
        (concrete source));
  it "should keep with, rewrite, and where details in their clauses" (fun () ->
      let source =
        {|f v with box x ← fit v in eq = x
f x with g x
... | a = a
k x rewrite p x = r
  where
  r = x
|}
      in
      equal_string
        ~expected:
          {|  clause anchor 0..1
    lhs/raw_app 0..3
      argument/ident 0..1
      argument/ident 2..3
    with
      binder 28..30
      expression/raw_app 19..24
        argument/ident 19..22
        argument/ident 23..24
      inversion/raw_app 9..14
        argument/ident 9..12
        argument/ident 13..14
      inversion_name 15..18
    rhs/ident 33..34
  clause anchor 35..36
    lhs/raw_app 35..38
      argument/ident 35..36
      argument/ident 37..38
    with
      expression/raw_app 44..47
        argument/ident 44..45
        argument/ident 46..47
  clause anchor 48..49
    lhs/ellipsis 48..51
    with_pattern/ident 54..55
    rhs/ident 58..59
  clause anchor 60..61
    lhs/raw_app 60..63
      argument/ident 60..61
      argument/ident 62..63
    rewrite/raw_app 72..75
      argument/ident 72..73
      argument/ident 74..75
    rhs/ident 78..79
    where
      clause anchor 90..91
        lhs/ident 90..91
        rhs/ident 94..95
|}
        (concrete source));
  it "should retain do statements in order with their byte ranges" (fun () ->
      let source = {|main = do
  x ← f y
  _ <- g x
  h x
  x
|} in
      equal_string
        ~expected:
          {|  clause anchor 0..4
    lhs/ident 0..4
    rhs/do 7..42
      bind 12..13
        arrow 14..17
        value/raw_app 18..21
          argument/ident 18..19
          argument/ident 20..21
      bind 24..25
        arrow 26..28
        value/raw_app 29..32
          argument/ident 29..30
          argument/ident 31..32
      then/raw_app 35..38
        argument/ident 35..36
        argument/ident 37..38
      result/ident 41..42
|}
        (concrete source));
  it "should nest bind alternatives and quantifier binders under their node"
    (fun () ->
      let source =
        {|main = do
  just x ← f
    where nothing → g
  ∀ (y : A) → x
|}
      in
      equal_string
        ~expected:
          {|  clause anchor 0..4
    lhs/ident 0..4
    rhs/do 7..68
      match/raw_app 12..18
        argument/ident 12..16
        argument/ident 17..18
        arrow 19..22
        value/ident 23..24
        alternative
          pattern/ident 35..42
          body/ident 47..48
      result/pi 51..68
        binding explicit
          name 56..57
          type/ident 60..61
        body/ident 67..68
|}
        (concrete source));
  it "should retain the parameters and members of data and record declarations"
    (fun () ->
      let source =
        {|data D (A : Set) : Set where
  mk : A → D A
record R (A : Set) : Set where
  constructor r
  inductive
  field value : A
|}
      in
      equal_string
        ~expected:
          {|  data anchor 0..4
    name 5..6
    binding explicit
      name 8..9
      type/ident 12..15
    type/ident 19..22
    constructors
      signature explicit anchor 31..33
        name 31..33
        type/arrow 36..45
          domain/ident 36..37
          codomain/raw_app 42..45
            argument/ident 42..43
            argument/ident 44..45
  record anchor 46..52
    name 53..54
    binding explicit
      name 56..57
      type/ident 60..63
    type/ident 67..70
    record_body
      record_constructor anchor 79..90
        name 91..92
      record_directive anchor 95..104
        name 95..104
      block field anchor 107..112
        signature explicit anchor 113..118
          name 113..118
          type/ident 121..122
|}
        (concrete source));
  it "should snapshot nested modules, record fields, and binding syntax"
    (fun () ->
      let source =
        {|module Surface where

module Inner (A : Set) where
  open Imported A
  infixl 5 _+_
  pattern single x = wrap x

  erased : @0 {{ A }} → A
  tactical : {@(tactic t) x : A} → A
  named = f {argument = value}
  choose = λ { {zero} → 0 ; {suc n} → n }
  local = let item = value in item
  keep whole@(wrap x) = whole

  plain = record { first = x ; second = y }
  supplied = record { First 2 using (item) ; item = 7 ; Last 3 }

  lifted x = helper
    module Helpers where
      helper : A
      helper = x

record Defaults : Set where
  field
    @(tactic t) {given} : A

instance
  witness : Set
abstract
  hidden-type : Set
opaque
  hidden : Set

using-clause x using y ← f x = y
idiomatic = ⦇ f x ⦈
goal = ?

syntax Σ-syntax A (λ x → B) = Σ[ x ∈ A ] B
updated = record (make x) { first = y }
|}
      in
      Snap.check ~file:".snap/structured_syntax.snap"
        ~path:"agda-oxide/syntax/dump/.snap/structured_syntax.snap"
        (concrete source));
  it "should spell every source byte in the tree rows of the token dump"
    (fun () ->
      (* lossless_dump.agda proves section-reads-back and lex.agda proves
         scan-lossless: the leaf rows, read back in order, are the source,
         and their ranges tile it. *)
      let hex c =
        match c with
        | '0' .. '9' -> Char.code c - 48
        | 'a' .. 'f' -> Char.code c - 87
        | _ -> Test.fail "bad hex digit"
      in
      let unquote row =
        let quote = String.index row '"' in
        let output = Buffer.create 16 in
        let rec read i =
          match row.[i] with
          | '"' -> ()
          | '\\' -> (
              match row.[i + 1] with
              | 'x' ->
                  Buffer.add_char output
                    (Char.chr ((hex row.[i + 2] * 16) + hex row.[i + 3]));
                  read (i + 4)
              | 'n' ->
                  Buffer.add_char output '\n';
                  read (i + 2)
              | 'r' ->
                  Buffer.add_char output '\r';
                  read (i + 2)
              | 't' ->
                  Buffer.add_char output '\t';
                  read (i + 2)
              | c ->
                  Buffer.add_char output c;
                  read (i + 2))
          | c ->
              Buffer.add_char output c;
              read (i + 1)
        in
        read (quote + 1);
        (String.sub row 0 quote, Buffer.contents output)
      in
      let range label =
        match String.split_on_char ' ' (String.trim label) with
        | [ _; span ] -> (
            match String.split_on_char '.' span with
            | [ first; _; stop ] -> (int_of_string first, int_of_string stop)
            | _ -> Test.fail "bad range")
        | _ -> Test.fail "bad row label"
      in
      let random = Random.State.make [| 0x6475_6d70 |] in
      (* Markup modes follow the bytes after [html⟦] under the option. *)
      let fragments =
        [|
          "<";
          "</";
          ">";
          "/>";
          "{";
          "}";
          "=";
          "\"";
          "a";
          " ";
          "\n";
          "\r\n";
          "\xe2\x9f\xa7";
          "html\xe2\x9f\xa6";
          "{-";
          "-}";
          "'";
          "\xff";
          "\xc3\xa9";
        |]
      in
      let markup = "{-# OPTIONS --html-syntax #-}\nhtml\xe2\x9f\xa6" in
      for round = 1 to 1500 do
        let bytes () =
          String.init (Random.State.int random 64) (fun _ ->
              Char.chr (Random.State.int random 256))
        in
        let text =
          match round mod 3 with
          | 0 -> bytes ()
          | 1 -> markup ^ bytes ()
          | _ ->
              markup
              ^ String.concat ""
                  (List.init (Random.State.int random 32) (fun _ ->
                       fragments.(Random.State.int random
                                    (Array.length fragments))))
        in
        let rows =
          Lossless_dump.render_tokens (scan text)
          |> String.split_on_char '\n'
          |> List.filter (fun row ->
                 String.length row > 4 && String.sub row 0 4 = "    ")
        in
        let position = ref 0 in
        let spelled = Buffer.create (String.length text) in
        List.iter
          (fun row ->
            let label, bytes = unquote row in
            let first, stop = range label in
            assert_eq ~expected:!position first;
            assert_eq ~expected:(String.length bytes) (stop - first);
            Buffer.add_string spelled bytes;
            position := stop)
          rows;
        assert_eq ~expected:(String.length text) !position;
        equal_string ~expected:text (Buffer.contents spelled)
      done);
  it "should keep the lexer's tokens and every byte through parsing" (fun () ->
      (* Parsing stores token intervals over the lexer's owner: the concrete
         tree keeps the same Lex.t, and the full dump spells every byte of
         generated programs, trivia and comments included. *)
      let random = Random.State.make [| 0x7061_7273 |] in
      let pick items =
        List.nth items (Random.State.int random (List.length items))
      in
      let declaration () =
        pick
          [
            "x : Set";
            "x = y";
            "f : A -> B";
            "f a = a";
            "postulate\n  A : Set";
            "data N : Set where\n  z : N";
            "{- note -}";
            "-- line";
            "g : {A : Set} -> A -> A";
            "g a = a";
          ]
      in
      let markup () =
        pick
          [
            "h = html⟦<p class=\"c\">text {y} <br/></p>⟧";
            "h = html⟦\n\
            \  <S fallback={<p>wait</p>}>\n\
             {- c -}\n\
            \  <b>{f x}</b>\n\
             </S>\n\
            \  ⟧";
            "h = f html⟦<a href={g {A} y}/>⟧ html⟦ t ⟧";
          ]
      in
      let program () =
        let option = Random.State.bool random in
        (if option then "{-# OPTIONS --html-syntax #-}\n" else "")
        ^ "module M where\n"
        ^ String.concat ""
            (List.init (Random.State.int random 8) (fun _ ->
                 (if option && Random.State.bool random then markup ()
                  else declaration ())
                 ^ pick [ "\n"; "\r\n"; "\n\n"; " \t\n" ]))
      in
      let parsed = ref 0 in
      for _ = 1 to 400 do
        let text = program () in
        let tokens = scan text in
        match Parse.parse tokens with
        | exception Parse.Error _ -> ()
        | tree ->
            incr parsed;
            Test.same tokens tree.tokens;
            let rows =
              Lossless_dump.render tree |> String.split_on_char '\n'
              |> List.filter (fun row ->
                     String.length row > 4
                     && String.sub row 0 4 = "    "
                     && String.contains row '"')
            in
            let spelled =
              String.concat ""
                (List.map
                   (fun row ->
                     let quote = String.index row '"' in
                     let body =
                       String.sub row (quote + 1) (String.length row - quote - 2)
                     in
                     Scanf.unescaped body)
                   rows)
            in
            equal_string ~expected:text spelled
      done;
      Test.require (!parsed > 150) "too few generated programs parsed");
  it "should render markup nodes with their byte ranges" (fun () ->
      equal_string
        ~expected:
          "  pragma anchor 0..29\n\
          \  clause anchor 30..31\n\
          \    lhs/ident 30..31\n\
          \    rhs/html 34..63\n\
          \      root/element 41..60\n\
          \        tag 42..43\n\
          \        attribute 44..45\n\
          \          value/nested 46..52\n\
          \            body/void_element 47..51\n\
          \              tag 48..49\n\
          \        child/splice 53..56\n\
          \          body/ident 54..55\n"
        (concrete "{-# OPTIONS --html-syntax #-}\nx = html⟦<p a={<b/>}>{y}</p>⟧"));
  it "should snapshot original malformed bytes and lexical recovery" (fun () ->
      let tokens = scan "\239\187\191x = \255\000\t\r\n{- unfinished" in
      let dump = Lossless_dump.render_tokens tokens in
      Snap.check ~file:".snap/recovery.snap"
        ~path:"agda-oxide/syntax/dump/.snap/recovery.snap" dump);
  it "should report the byte ranges of unfinished literals and goals" (fun () ->
      List.iter
        (fun (source, diagnostic) ->
          let lines =
            Lossless_dump.render_tokens (scan source)
            |> String.split_on_char '\n'
          in
          match List.rev lines with
          | "" :: "concrete unavailable" :: actual :: _ ->
              equal_string ~expected:diagnostic actual
          | _ -> Test.fail "expected an unfinished token diagnostic")
        [
          ("\"unclosed", "lexical unterminated_literal 0..9");
          ("{! unclosed", "lexical unterminated_hole 0..11");
        ]);
  it "should recover each byte from the quoted token leaves" (fun () ->
      let source = String.init 256 Char.chr in
      let dump = Lossless_dump.render_tokens (scan source) in
      let recovered =
        String.split_on_char '\n' dump
        |> List.filter_map (fun row ->
               if String.starts_with ~prefix:"    " row then
                 let first = String.index row '"' + 1 in
                 let length = String.length row - first - 1 in
                 Some (Scanf.unescaped (String.sub row first length))
               else None)
        |> String.concat ""
      in
      equal_string ~expected:source recovered);
  it "should refuse an output limit one byte below a complete dump" (fun () ->
      let syntax = parse "x = \"a\\\\b\"\n" in
      let dump = Lossless_dump.render syntax in
      let size = String.length dump in
      equal_string ~expected:dump (Lossless_dump.render ~max_bytes:size syntax);
      List.iter
        (fun max_bytes ->
          raises ~expected:"output byte budget"
            ~matches:(function
              | Lossless_dump.Resource_exhausted Output_bytes -> true
              | _ -> false)
            (fun () -> ignore (Lossless_dump.render ~max_bytes syntax)))
        [ 0; 32; size - 1 ];
      invalid_argument (fun () ->
          ignore (Lossless_dump.render ~max_bytes:(-1) syntax)));
  it "should indent concrete expressions at the exact nesting limit" (fun () ->
      List.iter
        (fun parens ->
          let syntax =
            parse
              ("x = " ^ String.make parens '(' ^ "x" ^ String.make parens ')')
          in
          let depth = 2 + parens and start = 4 + parens in
          let dump = Lossless_dump.render ~max_depth:depth syntax in
          let last_row =
            match List.rev (String.split_on_char '\n' dump) with
            | "" :: row :: _ -> row
            | _ -> Test.fail "expected a complete final concrete row"
          in
          equal_string
            ~expected:
              (Printf.sprintf "%sbody/ident %d..%d"
                 (String.make (2 * depth) ' ')
                 start (start + 1))
            last_row;
          let max_bytes =
            String.length dump - String.length last_row - 1 + (2 * depth) - 1
          in
          raises ~expected:"output byte budget"
            ~matches:(function
              | Lossless_dump.Resource_exhausted Output_bytes -> true
              | _ -> false)
            (fun () -> ignore (Lossless_dump.render ~max_bytes syntax));
          raises ~expected:"nesting budget"
            ~matches:(function
              | Lossless_dump.Resource_exhausted Nesting -> true | _ -> false)
            (fun () ->
              ignore (Lossless_dump.render ~max_depth:(depth - 1) syntax)))
        [ 3; 29; 30; 31 ];
      invalid_argument (fun () ->
          ignore (Lossless_dump.render ~max_depth:(-1) (parse ""))));
  it "should allow a leaf at the exact nesting limit" (fun () ->
      let tokens = scan "x" in
      equal_string
        ~expected:(Lossless_dump.render_tokens tokens)
        (Lossless_dump.render_tokens ~max_depth:2 tokens);
      raises ~expected:"nesting budget"
        ~matches:(function
          | Lossless_dump.Resource_exhausted Nesting -> true | _ -> false)
        (fun () -> ignore (Lossless_dump.render_tokens ~max_depth:1 tokens)));
  it "should keep omitted lexical diagnostics visible" (fun () ->
      let tokens = Lex.scan ~max_diagnostics:0 (Source.of_string "\255") in
      equal_string
        ~expected:
          ("agx-ir lossless v1\ntree\n  root 0..1\n"
         ^ "    error/invalid 0..1 \"\\xff\"\n"
         ^ "lexical omitted 1\nconcrete unavailable\n")
        (Lossless_dump.render_tokens tokens))

let () =
  describe "unquoting declarations in the syntax dump" @@ fun it ->
  it "should name each kind of unquoting declaration" (fun () ->
      let dump =
        concrete
          "unquoteDecl f = m\n\
           unquoteDef g = n\n\
           unquoteDecl data D constructor c = o\n"
      in
      List.iter
        (fun kind ->
          Test.require (Test.contains dump kind)
            (Printf.sprintf "expected %s in %s" kind dump))
        [ "unquote_decl"; "unquote_def"; "unquote_data" ])
