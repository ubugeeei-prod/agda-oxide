let assert_eq, equal_string = Test.(assert_eq, equal_string)
let concrete = Dump_support_test.concrete

let register it =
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
  it "should list a telescope's local declarations beside their keyword"
    (fun () ->
      equal_string
        ~expected:
          {|  signature explicit anchor 0..1
    name 0..1
    type/let 4..21
      signature explicit anchor 9..10
        name 9..10
        type/ident 13..14
      body/ident 20..21
|}
        (concrete "f : (let x : A) → B\n"));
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
