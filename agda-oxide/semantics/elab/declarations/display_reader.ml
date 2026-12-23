(* Read the body of a DISPLAY pragma. A form that agx does not check raises
   [Unsupported]. *)

exception Unsupported

let require condition = if not condition then raise Unsupported
let accepts check = try check () with Unsupported -> false

type cursor = { tokens : Lex.t; mutable index : int }

let kind c = Lex.kind c.tokens c.index

let take c expected =
  require (kind c = expected);
  let text = Lex.text c.tokens c.index in
  c.index <- Pragma_text.after c.tokens c.index;
  text

let skip c expected = ignore (take c expected)

let skip_if c expected =
  let found = kind c = expected in
  if found then skip c expected;
  found

(* Start after the keyword. *)
let start body =
  let tokens = Pragma_text.scan body in
  require (not (Lex.has_errors tokens));
  let c = { tokens; index = Pragma_text.significant tokens 0 } in
  require (take c Lex.Name = "DISPLAY");
  c

let name c = take c Lex.Name

let names c ~limit =
  let rec read limit names =
    if kind c <> Lex.Name then List.rev names
    else (
      require (limit > 0);
      read (limit - 1) (name c :: names))
  in
  read limit []

let equals c = skip c Lex.Equals
let finish c = require (kind c = Lex.End)

(* [owner.member] without blanks. A separated dot would begin a dot
   pattern. *)
let qualified c =
  let first = c.index in
  let owner = name c in
  skip c Lex.Dot;
  require (c.index = first + 2);
  (owner, name c)

let in_parentheses c read =
  skip c Lex.Left_paren;
  let result = read () in
  skip c Lex.Right_paren;
  result

(* A name that is one token and has no argument places. *)
let is_bare name =
  (not (String.contains name '_'))
  &&
  let tokens = Pragma_text.scan name in
  (not (Lex.has_errors tokens))
  && Lex.kind tokens 0 = Lex.Name
  && Lex.kind tokens 1 = Lex.End
  && String.equal (Lex.text tokens 0) name
