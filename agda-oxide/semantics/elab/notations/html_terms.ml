(* [html⟦ … ⟧] under [--html-syntax]: markup as applications of the names
   of the UI library in scope, as idiom brackets use [pure] and [_<*>_].
   Every node is placed at a markup token, so a diagnostic points into the
   markup and navigation records the written tag and attribute names. *)

(* {1 Spellings} *)

(* JSX spellings of the attributes whose [ui.html.Attr] constructors are
   spelled otherwise. Others name their constructor as written. *)
let attribute_constructor tag spelling =
  match spelling with
  | "className" -> Some "class"
  | "tabindex" | "tabIndex" -> Some "tab-index"
  | "type" when tag = "button" -> Some "button-type"
  | "type" when tag = "input" -> Some "input-type"
  | _ -> None

(* JSX handler names and their [ui.html.Event] constructors. *)
let event_constructor = function
  | "onClick" -> Some "click"
  | "onInput" -> Some "input-event"
  | "onKeyDown" -> Some "keydown"
  | "onFocus" -> Some "focus"
  | _ -> None

let names_handler spelling =
  String.length spelling > 2
  && String.starts_with ~prefix:"on" spelling
  && match spelling.[2] with 'A' .. 'Z' -> true | _ -> false

let names_component spelling =
  match spelling.[0] with 'A' .. 'Z' -> true | _ -> false

(* {1 Terms} *)

let atom first last form = { Parse.first; last; form }
let ident token = atom token token Parse.Ident
let name token = Mixfix.Leaf (ident token)
let literal token = Mixfix.Leaf (atom token token Parse.Literal)

(* The braces stay in the term, so [{e}] checks as [(e)]. *)
let spliced (markup : Parse.markup) body =
  Mixfix.Leaf (atom markup.markup_first markup.markup_last (Parse.Paren body))

(* A name of the UI library applied at a markup token. *)
let call (e : Session.state) ctx token name arguments =
  Term.tick e.core;
  if Context.lookup ctx name < 0 && Scope.find e.scope name = None then
    Session.fail e token (name ^ " must be in scope to use html syntax");
  Mixfix.Operator (name, ident token, arguments)

(* The constructor [renamed], or else the name written at the token. *)
let constructor e ctx token = function
  | Some renamed -> call e ctx token renamed []
  | None -> name token

let list e ctx token items =
  List.fold_right
    (fun (token, item) rest -> call e ctx token "_∷_" [ item; rest ])
    items (call e ctx token "[]" [])

(* A bare attribute stands for [true]. *)
let truth e ctx token = call e ctx token "true" []

(* A fragment's children take its place among its parent's children. *)
let rec flatten (children : Parse.markup list) =
  List.concat_map
    (fun (child : Parse.markup) ->
      match child.node with
      | Parse.Html_fragment inner -> flatten inner
      | _ -> [ child ])
    children

(* {1 Nodes} *)

let rec node (e : Session.state) ctx (markup : Parse.markup) =
  let first = markup.markup_first in
  match markup.node with
  | Parse.Html_text token -> call e ctx token "text" [ literal token ]
  | Parse.Html_splice body -> call e ctx first "show" [ spliced markup body ]
  | Parse.Html_nested element -> node e ctx element
  | Parse.Html_fragment children -> (
      (* Where one view is expected, a fragment holds one node. *)
      match flatten children with
      | [ child ] -> node e ctx child
      | _ ->
          Session.fail e first
            "this fragment needs exactly one child here: only an element can \
             hold several")
  | Parse.Html_element { tag; attributes; children } -> (
      match Session.text e tag with
      | "Suspense" -> boundary e ctx first tag "suspense" attributes children
      | "ErrorBoundary" -> boundary e ctx first tag "catch" attributes children
      | "For" -> keyed e ctx first tag attributes children
      | written when names_component written ->
          component e ctx first tag attributes children
      | _ -> element e ctx markup tag attributes children)

(* A braced attribute value: an expression, or an element in braces. *)
and braced e ctx (value : Parse.markup) =
  match value.node with
  | Parse.Html_splice body -> spliced value body
  | _ -> node e ctx value

and element e ctx (markup : Parse.markup) tag attributes children =
  let first = markup.markup_first and last = markup.markup_last in
  let props, handlers =
    List.partition_map
      (fun ({ attribute; value } : Parse.markup_attribute) ->
        if names_handler (Session.text e attribute) then
          Either.Right (attribute, handler e ctx attribute value)
        else Either.Left (attribute, property e ctx tag attribute value))
      attributes
  in
  match children with
  | None ->
      call e ctx first "void"
        [ name tag; list e ctx last props; list e ctx last handlers ]
  | Some children ->
      let child (child : Parse.markup) =
        (child.markup_first, node e ctx child)
      in
      call e ctx first "element"
        [
          name tag;
          list e ctx last props;
          list e ctx last handlers;
          list e ctx last (List.map child (flatten children));
        ]

and handler e ctx attribute (value : Parse.markup_value) =
  let written = Session.text e attribute in
  let event = constructor e ctx attribute (event_constructor written) in
  match value with
  | Parse.Html_braced ({ node = Parse.Html_splice body; _ } as reaction) ->
      call e ctx attribute "react" [ event; spliced reaction body ]
  | Parse.Html_braced _ | Parse.Html_quoted _ | Parse.Html_bare ->
      Session.fail e attribute
        ("the handler " ^ written ^ " needs an expression in {…}")

and property e ctx tag attribute (value : Parse.markup_value) =
  let key =
    attribute_constructor (Session.text e tag) (Session.text e attribute)
    |> constructor e ctx attribute
  in
  let signal =
    match value with
    | Parse.Html_quoted token -> call e ctx token "constant" [ literal token ]
    | Parse.Html_braced value -> braced e ctx value
    | Parse.Html_bare ->
        call e ctx attribute "constant" [ truth e ctx attribute ]
  in
  call e ctx attribute "attr" [ key; signal ]

(* [<Suspense fallback={f}>c</Suspense>] is [suspense (f) (c)], and
   [ErrorBoundary] is [catch] in the same way. *)
and boundary e ctx first tag function_ attributes children =
  let written = Session.text e tag in
  let fallback =
    match attributes with
    | [ { attribute; value = Parse.Html_braced value } ]
      when Session.text e attribute = "fallback" ->
        braced e ctx value
    | _ ->
        Session.fail e tag
          ("<" ^ written ^ "> takes one attribute, fallback={…}")
  in
  match Option.map flatten children with
  | Some [ child ] -> call e ctx first function_ [ fallback; node e ctx child ]
  | _ ->
      Session.fail e tag
        ("<" ^ written
       ^ "> needs exactly one child element: wrap several in one element")

(* [<For each={s} key={f} by={eq}>{g}</For>] is [for (eq) (f) (s) (g)]:
   a list keyed by [f], whose keys [eq] decides, with [g] rendering an
   item. *)
and keyed e ctx first tag attributes children =
  let refuse () =
    Session.fail e tag "<For> takes each={…}, key={…} and by={…}, once each"
  in
  let written ({ attribute; _ } : Parse.markup_attribute) =
    Session.text e attribute
  in
  let value name =
    match
      List.filter (fun attribute -> written attribute = name) attributes
    with
    | [ { value = Parse.Html_braced value; _ } ] -> braced e ctx value
    | _ -> refuse ()
  in
  let known attribute = List.mem (written attribute) [ "each"; "key"; "by" ] in
  if not (List.for_all known attributes) then refuse ();
  let item =
    match Option.map flatten children with
    | Some [ ({ node = Parse.Html_splice body; _ } as child) ] ->
        spliced child body
    | _ ->
        Session.fail e tag
          "<For> takes one child, the function {λ item → …} that renders an \
           item"
  in
  call e ctx first "for" [ value "by"; value "key"; value "each"; item ]

(* [<C a={x} b="s"/>] is [nested (C (x) "s")], with the values in the
   order they are written. *)
and component e ctx first tag attributes children =
  (match Option.map flatten children with
  | None | Some [] -> ()
  | Some _ ->
      Session.fail e tag
        ("<" ^ Session.text e tag
       ^ "> is a component: pass its arguments as attributes"));
  let argument ({ attribute; value } : Parse.markup_attribute) =
    match value with
    | Parse.Html_quoted token -> literal token
    | Parse.Html_braced value -> braced e ctx value
    | Parse.Html_bare -> truth e ctx attribute
  in
  let applied =
    match List.map argument attributes with
    | [] -> name tag
    | arguments -> Mixfix.Apply (name tag, arguments)
  in
  call e ctx first "nested" [ applied ]

let elaborate (e : Session.state) ctx (origin : Parse.expr) root =
  Term.set_origin e.core origin.first;
  node e ctx root
