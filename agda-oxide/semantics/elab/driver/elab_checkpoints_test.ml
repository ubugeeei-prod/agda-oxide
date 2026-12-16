let max_steps = 1_000_000

let library =
  [
    ( "Base",
      "module Base where\n\
       data Nat : Set where\n\
      \  zero : Nat\n\
      \  suc : Nat → Nat\n\
       _+_ : Nat → Nat → Nat\n\
       zero + n = n\n\
       suc m + n = suc (m + n)\n\
       postulate old : Nat\n\
       {-# WARNING_ON_USAGE old \"Use zero.\" #-}\n" );
  ]

let load name =
  match List.assoc_opt name library with
  | Some text ->
      Elab.Loaded (name ^ ".agda", Source.of_string text, Elab.No_library)
  | None -> Elab.Missing

let parse text = Parse.parse (Lex.scan (Source.of_string text))

(* What a check reports: its warnings and remaining steps, or its error. *)
let outcome session run =
  match run () with
  | warnings ->
      Ok
        ( List.map
            (fun (report : Warnings.report) -> (report.token, report.message))
            warnings,
          Term.remaining_steps (Elab.core session) )
  | exception Elab.Error diagnostic ->
      Error (diagnostic.start, diagnostic.message)

let fresh text =
  let session = Elab.session ~max_steps () in
  outcome session (fun () ->
      Elab.check session ~load ~path:"Root.agda" (parse text))

(* A boundary handler that keeps a checkpoint at each boundary. *)
let collect () =
  let taken = ref [] in
  ( taken,
    {
      Elab.reach =
        (fun ~remaining:_ ~steps:_ ~capture ->
          Option.iter
            (fun checkpoint -> taken := checkpoint :: !taken)
            (capture ()));
    } )

(* Check [text] and keep a checkpoint at each boundary of its top level. *)
let checkpoints text =
  let taken, boundary = collect () in
  let session = Elab.session ~max_steps () in
  ignore
    (outcome session (fun () ->
         Elab.check ~boundary session ~load ~path:"Root.agda" (parse text)));
  List.rev !taken

let resumed ?boundary checkpoint text =
  match
    Elab.admits checkpoint ~path:"Root.agda" ~navigating:false (parse text)
  with
  | None -> None
  | Some plan -> (
      match
        Elab.resume ?boundary plan ~max_steps ~load ~path:"Root.agda" ()
      with
      | None -> None
      | Some (session, _, continue) -> Some (outcome session continue))

let root body =
  "module Root where\nopen import Base\npostulate F : Set → Set\n" ^ body

let original =
  root
    "one : Nat\n\
     one = suc zero\n\
     two : Nat\n\
     two = one + one\n\
     three : Nat\n\
     three = two + one\n"

let register it =
  it "should resume to what a check from the start reports" (fun () ->
      let taken = checkpoints original in
      Test.require
        (List.length taken >= 4)
        "expected a checkpoint at each boundary";
      List.iter
        (fun edited ->
          let expected = fresh edited in
          List.iter
            (fun checkpoint ->
              match resumed checkpoint edited with
              | Some actual -> Test.assert_eq ~expected actual
              | None -> ())
            taken)
        [
          original;
          original ^ "four : Nat\nfour = three + one\n";
          original ^ "four : Nat\nfour = three + undefined\n";
          root "one : Nat\none = suc zero\ntwo : Nat\ntwo = one + zero\n";
          (* The syntactic warnings of the whole file come from the new one. *)
          original ^ "abstract\n  open Base\n";
        ]);
  it "should repeat the searches of the whole text for each new text" (fun () ->
      (* Each import searches the whole text for [old], so the steps before
         a checkpoint depend on the text after it. A checkpoint taken by a
         resumed check carries what the searches took in its own text. *)
      let longer = original ^ "-- a longer text\n" in
      let longest = longer ^ "-- and a longer one again\n" in
      let first = List.nth (checkpoints original) 4 in
      let taken, boundary = collect () in
      Test.assert_eq
        ~expected:(Some (fresh longer))
        (resumed ~boundary first longer);
      List.iter
        (fun second ->
          Test.assert_eq
            ~expected:(Some (fresh longest))
            (resumed second longest))
        !taken;
      (* A use of [old] after the checkpoint changes what the search finds. *)
      Test.require
        (Option.is_none (resumed first (original ^ "x : Nat\nx = old\n")))
        "resumed past a new use of a name that warns");
  it "should refuse a text that differs before the checkpoint" (fun () ->
      let last = List.nth (checkpoints original) 4 in
      Test.require
        (Option.is_none
           (resumed last
              (root
                 "one : Nat\n\
                  one = zero\n\
                  two : Nat\n\
                  two = one + one\n\
                  three : Nat\n\
                  three = two + one\n")))
        "resumed after an edit before the checkpoint";
      Test.require
        (Option.is_some (resumed last (original ^ "-- note\n")))
        "refused an edit after the checkpoint");
  it "should refuse a later declaration that the whole top level reads"
    (fun () ->
      let last = List.nth (checkpoints original) 4 in
      (* A fixity applies to the whole block, so a later one changes how
         earlier declarations parse. *)
      Test.require
        (Option.is_none (resumed last (original ^ "infixl 6 _+_\n")))
        "resumed across a new fixity declaration";
      Test.require
        (Option.is_none (resumed last (original ^ "{-# POLARITY F ++ #-}\n")))
        "resumed across a new POLARITY pragma")
