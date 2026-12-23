(* The kind of a word: a keyword, a symbol, a numeral, or a name. *)

(* Whether the [length] bytes from [start] are [word]. The caller has checked
   that they exist. *)
let[@inline] same bytes start length word =
  length = String.length word
  &&
  let rec compare index =
    index = length
    || String.unsafe_get bytes (start + index) = String.unsafe_get word index
       && compare (index + 1)
  in
  compare 0

let keyword bytes start length =
  let same word = same bytes start length word in
  match length with
  | 1 -> same "=" || same "|" || same ":" || same "?" || same "\\"
  | 2 -> same "->" || same "λ" || same ".." || same "do" || same "in"
  | 3 -> same "→" || same "∀" || same "..." || same "let"
  | 4 -> same "data" || same "open" || same "with"
  | 5 ->
      same "field" || same "infix" || same "macro" || same "quote"
      || same "using" || same "where"
  | 6 ->
      same "forall" || same "hiding" || same "import" || same "infixl"
      || same "infixr" || same "module" || same "mutual" || same "opaque"
      || same "public" || same "record" || same "syntax" || same "tactic"
  | 7 ->
      same "overlap" || same "pattern" || same "private" || same "rewrite"
      || same "unquote"
  | 8 ->
      same "abstract" || same "instance" || same "renaming" || same "variable"
  | 9 ->
      same "inductive" || same "postulate" || same "primitive"
      || same "quoteTerm" || same "unfolding"
  | 10 -> same "unquoteDef"
  | 11 ->
      same "coinductive" || same "constructor" || same "interleaved"
      || same "unquoteDecl"
  | 12 -> same "eta-equality"
  | 15 -> same "no-eta-equality"
  | _ -> false

(* Whole numbers take precedence over mixfix names. A name can never use a
   numeral or keyword as one of its parts. *)
let classify_name (tokens : Tokens.t) start length =
  let bytes = tokens.bytes in
  let stop = start + length in
  let number = Numerals.kind bytes start stop in
  if number <> Tokens.Name then number
  else
    let reserved first last =
      Numerals.kind bytes first last <> Tokens.Name
      || keyword bytes first (last - first)
    in
    let rec valid part =
      let index = Runs.next_underscore bytes part stop in
      if index = stop then part = start || not (reserved part index)
      else
        (index = start || (part <> index && not (reserved part index)))
        && valid (index + 1)
    in
    if valid start then Tokens.Name
    else (
      Tokens.report tokens Tokens.Invalid_name start length;
      Tokens.Invalid)

let classify (tokens : Tokens.t) start length =
  let bytes = tokens.bytes in
  if same bytes start length "->" then Tokens.Arrow
  else if same bytes start length "forall" then Tokens.Forall
  else if keyword bytes start length then Tokens.Keyword
  else classify_name tokens start length

(* When the first scalar fills the entire word, it determines the kind.
   Longer spellings still need keyword, number and mixfix checks. *)
let[@zero_alloc strict] ascii_kind = function
  | ':' -> Tokens.Colon
  | '=' -> Tokens.Equals
  | '\\' -> Tokens.Lambda
  | '|' -> Tokens.Bar
  | '?' -> Tokens.Hole
  | '_' -> Tokens.Underscore
  | '0' .. '9' -> Tokens.Decimal
  | _ -> Tokens.Name

let[@zero_alloc strict] unicode_kind = function
  | 0x03bb -> Tokens.Lambda (* λ *)
  | 0x2192 -> Tokens.Arrow (* → *)
  | 0x2200 -> Tokens.Forall (* ∀ *)
  | 0x2983 -> Tokens.Left_instance (* ⦃ *)
  | 0x2984 -> Tokens.Right_instance (* ⦄ *)
  | _ -> Tokens.Name
