(* [html⟦ … ⟧]: one markup node. Markup has no layout, so every token up to
   [⟧] belongs to it whatever its column; a splice's own blocks still
   follow their columns. *)
let rec html ~expression cursor first =
  let indent = cursor.Cursor.indent in
  cursor.indent <- 0;
  ignore (Cursor.take cursor);
  let nodes = markup_children ~expression cursor in
  if Cursor.kind cursor <> Lex.Markup_close then
    Cursor.fail cursor
      (match Cursor.kind cursor with
      | Lex.End_tag_open -> "a closing tag without its element"
      | _ -> "expected ⟧ to close html⟦");
  ignore (Cursor.take cursor);
  cursor.indent <- indent;
  match nodes with
  | [ node ] -> Cursor.node cursor first (Concrete.Html node)
  | [] -> Cursor.fail_at first "html⟦ ⟧ needs an element between its brackets"
  | _ :: (second : Concrete.markup) :: _ ->
      Cursor.fail_at second.markup_first
        "html⟦ … ⟧ holds one element: wrap these nodes in one element"

and markup_node cursor first node =
  Cursor.spend cursor;
  {
    Concrete.markup_first = first;
    markup_last = Cursor.token_at cursor (cursor.Cursor.position - 1);
    node;
  }

(* Children up to a closing tag or [⟧]. *)
and markup_children ~expression cursor =
  let rec gather reversed =
    let first = Cursor.token_at cursor cursor.Cursor.position in
    match Cursor.kind cursor with
    | Lex.Markup_text -> (
        ignore (Cursor.take cursor);
        match Lex.literal cursor.Cursor.tokens first with
        | Ok (Lex.Text "") -> gather reversed
        | _ ->
            gather
              (markup_node cursor first (Concrete.Html_text first) :: reversed))
    | Lex.Tag_open -> gather (markup_element ~expression cursor :: reversed)
    | Lex.Left_brace -> gather (braced_markup ~expression cursor :: reversed)
    | _ -> List.rev reversed
  in
  Cursor.enter cursor;
  let children = gather [] in
  Cursor.leave cursor;
  children

and markup_element ~expression cursor =
  let first = Cursor.take cursor in
  if Cursor.kind cursor = Lex.Tag_close then
    markup_fragment ~expression cursor first
  else
    let tag =
      match Cursor.kind cursor with
      | Lex.Name -> Cursor.take cursor
      | _ -> Cursor.fail cursor "expected a tag name after <"
    in
    let rec attributes reversed =
      match Cursor.kind cursor with
      | Lex.Name ->
          let attribute = Cursor.take cursor in
          let value =
            if not (Cursor.accept cursor Lex.Equals) then Concrete.Html_bare
            else
              match Cursor.kind cursor with
              | Lex.String -> Concrete.Html_quoted (Cursor.take cursor)
              | Lex.Left_brace ->
                  Concrete.Html_braced (braced_markup ~expression cursor)
              | _ ->
                  Cursor.fail cursor
                    "expected a string or {…} as the value of the attribute"
          in
          attributes ({ Concrete.attribute; value } :: reversed)
      | _ -> List.rev reversed
    in
    let attributes = attributes [] in
    let element children =
      markup_node cursor first
        (Concrete.Html_element { tag; attributes; children })
    in
    match Cursor.kind cursor with
    | Lex.Self_close ->
        ignore (Cursor.take cursor);
        element None
    | Lex.Tag_close -> (
        ignore (Cursor.take cursor);
        let children = markup_children ~expression cursor in
        let name = Lex.text cursor.Cursor.tokens tag in
        match Cursor.kind cursor with
        | Lex.End_tag_open ->
            ignore (Cursor.take cursor);
            (match Cursor.kind cursor with
            | Lex.Name ->
                let closing = Cursor.take cursor in
                if not (Lex.matches cursor.Cursor.tokens closing name) then
                  Cursor.fail_at closing
                    (Printf.sprintf
                       "closing tag </%s> does not match <%s> at line %d, \
                        column %d"
                       (Lex.text cursor.Cursor.tokens closing)
                       name
                       (Lex.line cursor.Cursor.tokens tag)
                       (Lex.column cursor.Cursor.tokens tag))
            | _ -> Cursor.fail cursor ("expected " ^ name ^ " after </"));
            if not (Cursor.accept cursor Lex.Tag_close) then
              Cursor.fail cursor "expected > to end the closing tag";
            element (Some children)
        | _ ->
            Cursor.fail_at tag
              (Printf.sprintf "element <%s> is not closed: expected </%s>" name
                 name))
    | _ -> Cursor.fail cursor "expected >, />, or an attribute in the tag"

(* [<>…</>]: children closed by [</>]. *)
and markup_fragment ~expression cursor first =
  ignore (Cursor.take cursor);
  let children = markup_children ~expression cursor in
  (match Cursor.kind cursor with
  | Lex.End_tag_open -> (
      ignore (Cursor.take cursor);
      match Cursor.kind cursor with
      | Lex.Tag_close -> ignore (Cursor.take cursor)
      | Lex.Name ->
          Cursor.fail cursor
            (Printf.sprintf "closing tag </%s> does not match <>"
               (Lex.text cursor.Cursor.tokens
                  (Cursor.token_at cursor cursor.Cursor.position)))
      | _ -> Cursor.fail cursor "expected > to end the closing tag")
  | _ -> Cursor.fail_at first "fragment <> is not closed: expected </>");
  markup_node cursor first (Concrete.Html_fragment children)

(* [{e}] or [{<t …>…</t>}]. *)
and braced_markup ~expression cursor =
  let first = Cursor.take cursor in
  let node =
    match Cursor.kind cursor with
    | Lex.Tag_open -> Concrete.Html_nested (markup_element ~expression cursor)
    | Lex.Right_brace ->
        Cursor.fail cursor "expected an expression between { and }"
    | _ -> Concrete.Html_splice (expression cursor)
  in
  if not (Cursor.accept cursor Lex.Right_brace) then
    Cursor.fail cursor "expected } to close the splice";
  markup_node cursor first node
