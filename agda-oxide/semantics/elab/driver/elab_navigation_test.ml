let equal_string, assert_eq, require = Test.(equal_string, assert_eq, require)

(* Check [text] and index what its names resolved to. *)
let indexed ?(path = "<source>") text =
  let recorder = Resolutions.create () in
  let session = Elab.session () in
  let file = Parse.parse (Lex.scan (Source.of_string text)) in
  let load name =
    match Library.find name with
    | Some text ->
        Elab.Loaded ("<builtin>/" ^ name, Source.of_string text, Elab.No_library)
    | None -> Elab.Missing
  in
  ignore (Elab.check session ~load ~navigation:recorder ~path file);
  (session, recorder)

(* The symbol of the last occurrence of [name] in [text]. *)
let last_symbol text name =
  let session, recorder = indexed text in
  let index = Elab.navigation session recorder in
  let size = String.length name in
  let rec search offset =
    if offset < 0 then Test.failf "%s does not occur" name
    else if
      offset + size <= String.length text
      && String.equal (String.sub text offset size) name
    then offset
    else search (offset - 1)
  in
  match Navigation.find index ~offset:(search (String.length text - size)) with
  | Some occurrence -> occurrence.symbol
  | None -> Test.failf "%s has no symbol" name

let source =
  "data Colour : Set where\n\
  \  red blue : Colour\n\
   swap : Colour → Colour\n\
   swap red = blue\n\
   swap other = other\n"

let register it =
  it "should list a datatype's constructors with their types" (fun () ->
      let colour = last_symbol source "Colour" in
      assert_eq
        ~expected:
          (Navigation.Constructors
             [
               { member_name = "red"; member_type = Some "Colour" };
               { member_name = "blue"; member_type = Some "Colour" };
             ])
        colour.relation;
      assert_eq ~expected:(Navigation.Constructor_of "Colour")
        (last_symbol source "blue").relation);
  it "should show the names of a source without a header unqualified" (fun () ->
      let swap = last_symbol source "swap" in
      equal_string ~expected:"swap" swap.qualified;
      assert_eq ~expected:None swap.module_name;
      let headed = last_symbol ("module M where\n" ^ source) "swap" in
      equal_string ~expected:"M.swap" headed.qualified;
      assert_eq ~expected:(Some "M") headed.module_name);
  it "should print a variable's type in its own context" (fun () ->
      let other = last_symbol source "other" in
      assert_eq ~expected:Navigation.Variable other.kind;
      assert_eq ~expected:(Some "Colour") other.type_;
      require (Option.is_some other.site) "the variable has a binding site");
  it "should leave the checker's counters as they were" (fun () ->
      let session, recorder = indexed source in
      let core = Elab.core session in
      let before = (Term.remaining_steps core, Term.depth core) in
      ignore (Elab.navigation session recorder);
      assert_eq ~expected:before (Term.remaining_steps core, Term.depth core))
