let equal_int, equal_string, require, assert_eq =
  Test.(equal_int, equal_string, require, assert_eq)

let scan text = Lex.scan (Source.of_string text)

let significant tokens =
  List.init (Lex.count tokens) Fun.id
  |> List.filter (fun index ->
         not (Lex.is_trivia (Lex.token tokens index).#kind))
  |> List.map (fun index -> Lex.text tokens index)

let preserves_every_byte text =
  let tokens = scan text in
  let position = ref 0 in
  let significant = ref 0 in
  for index = 0 to Lex.count tokens - 1 do
    let token = Lex.token tokens index in
    equal_int ~expected:!position token.#start;
    require (token.#length > 0) "a concrete token made no progress";
    if not (Lex.is_trivia token.#kind) then incr significant;
    assert_eq ~expected:token.#kind (Lex.kind tokens index);
    equal_int ~expected:token.#line (Lex.line tokens index);
    equal_int ~expected:token.#column (Lex.column tokens index);
    require
      (Lex.matches tokens index (Lex.text tokens index))
      "spelling changed";
    require (not (Lex.matches tokens index "")) "an empty concrete token";
    position := !position + token.#length
  done;
  equal_int ~expected:!significant (Lex.significant_count tokens);
  equal_int ~expected:(String.length text) !position;
  let eof = Lex.count tokens in
  let end_ = Lex.token tokens eof in
  assert_eq ~expected:Lex.End (Lex.kind tokens eof);
  equal_int ~expected:end_.#line (Lex.line tokens eof);
  equal_int ~expected:end_.#column (Lex.column tokens eof);
  require (Lex.matches tokens eof "") "EOF should match the empty spelling";
  require (not (Lex.matches tokens eof "x")) "EOF matched a nonempty spelling";
  let store = Tree.create_store ~capacity:0 in
  equal_string ~expected:text (Tree.to_string (Lex.tree store tokens))
