(* The kinds of tokens and the bytes that store them. *)

type kind =
  | Name
  | Keyword
  | Decimal
  | String
  | Character
  | Whitespace
  | Newline
  | Bom
  | Line_comment
  | Block_comment
  | Pragma
  | Hole
  | Underscore
  | Left_paren
  | Right_paren
  | Left_brace
  | Right_brace
  | Dot
  | Semicolon
  | At
  | Colon
  | Equals
  | Arrow
  | Lambda
  | Forall
  | Bar
  | Invalid
  | End
  | Left_instance
  | Right_instance
  | Natural
  | Negative
  | Exponent
  | Markup_open
  | Markup_close
  | Markup_text
  | Tag_open
  | End_tag_open
  | Tag_close
  | Self_close

let[@zero_alloc] is_trivia = function
  | Whitespace | Newline | Bom | Line_comment | Block_comment -> true
  | _ -> false

(* A kind and its byte, where bit seven marks trivia. A table would be shared
   mutable state; two matches are not, and compile to the same lookup. *)
let[@zero_alloc] kind_of_code = function
  | 0 -> Name
  | 1 -> Keyword
  | 2 -> Decimal
  | 3 -> String
  | 4 -> Character
  | 5 -> Whitespace
  | 6 -> Newline
  | 7 -> Bom
  | 8 -> Line_comment
  | 9 -> Block_comment
  | 10 -> Pragma
  | 11 -> Hole
  | 12 -> Underscore
  | 13 -> Left_paren
  | 14 -> Right_paren
  | 15 -> Left_brace
  | 16 -> Right_brace
  | 17 -> Dot
  | 18 -> Semicolon
  | 19 -> At
  | 20 -> Colon
  | 21 -> Equals
  | 22 -> Arrow
  | 23 -> Lambda
  | 24 -> Forall
  | 25 -> Bar
  | 26 -> Invalid
  | 28 -> Left_instance
  | 29 -> Right_instance
  | 30 -> Natural
  | 31 -> Negative
  | 32 -> Exponent
  | 33 -> Markup_open
  | 34 -> Markup_close
  | 35 -> Markup_text
  | 36 -> Tag_open
  | 37 -> End_tag_open
  | 38 -> Tag_close
  | 39 -> Self_close
  | _ -> End

let[@zero_alloc] kind_code = function
  | Name -> 0
  | Keyword -> 1
  | Decimal -> 2
  | Natural -> 30
  | Negative -> 31
  | Exponent -> 32
  | String -> 3
  | Character -> 4
  | Whitespace -> 0x85
  | Newline -> 0x86
  | Bom -> 0x87
  | Line_comment -> 0x88
  | Block_comment -> 0x89
  | Pragma -> 10
  | Hole -> 11
  | Underscore -> 12
  | Left_paren -> 13
  | Right_paren -> 14
  | Left_brace -> 15
  | Right_brace -> 16
  | Dot -> 17
  | Semicolon -> 18
  | At -> 19
  | Colon -> 20
  | Equals -> 21
  | Arrow -> 22
  | Lambda -> 23
  | Forall -> 24
  | Bar -> 25
  | Invalid -> 26
  | End -> 27
  | Left_instance -> 28
  | Right_instance -> 29
  | Markup_open -> 33
  | Markup_close -> 34
  | Markup_text -> 35
  | Tag_open -> 36
  | End_tag_open -> 37
  | Tag_close -> 38
  | Self_close -> 39

let kind_name = function
  | Name -> "name"
  | Keyword -> "keyword"
  | Decimal -> "decimal"
  | Natural -> "natural"
  | Negative -> "negative"
  | Exponent -> "exponent"
  | String -> "string"
  | Character -> "character"
  | Whitespace -> "whitespace"
  | Newline -> "newline"
  | Bom -> "bom"
  | Line_comment -> "line_comment"
  | Block_comment -> "block_comment"
  | Pragma -> "pragma"
  | Hole -> "hole"
  | Underscore -> "underscore"
  | Left_paren -> "left_paren"
  | Right_paren -> "right_paren"
  | Left_brace -> "left_brace"
  | Right_brace -> "right_brace"
  | Dot -> "dot"
  | Semicolon -> "semicolon"
  | At -> "at"
  | Colon -> "colon"
  | Equals -> "equals"
  | Arrow -> "arrow"
  | Lambda -> "lambda"
  | Forall -> "forall"
  | Bar -> "bar"
  | Invalid -> "invalid"
  | End -> "end"
  | Left_instance -> "left_instance"
  | Right_instance -> "right_instance"
  | Markup_open -> "markup_open"
  | Markup_close -> "markup_close"
  | Markup_text -> "markup_text"
  | Tag_open -> "tag_open"
  | End_tag_open -> "end_tag_open"
  | Tag_close -> "tag_close"
  | Self_close -> "self_close"
