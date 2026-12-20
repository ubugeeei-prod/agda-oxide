(* A signed prefix with plain arguments has no projection. For
   copatterns require the entire parent head verbatim. Nested
   ellipses inherit the head and introduce no fixity change. *)
let rec mark tokens separator name (parent : Parse.clause) body =
  let same (head : Parse.expr) =
    head.form = Ident && String.equal (Lex.text tokens head.first) name
  in
  let explicit (arg : Parse.expr) =
    match arg.form with Braces _ | Double_braces _ -> false | _ -> true
  in
  let unprojected arg = (not (explicit arg)) || arg.form = Ident in
  let plain args (child : Parse.clause) patterns =
    let atom (a : Parse.expr) = a.form = Ident in
    let simple (arg : Parse.expr) =
      match arg.form with Ident | Dot _ | Underscore -> true | _ -> false
    in
    (* A parent argument can split into a constructor application.
       A dot on either head still requires a fixity comparison. *)
    let split (arg : Parse.expr) =
      match arg.form with
      | Paren { form = Raw_app (head :: rest); _ } ->
          atom head && List.for_all atom rest
      | Ident | Underscore -> true
      | _ -> false
    in
    let patterns = List.filter explicit patterns in
    let same args test =
      List.compare_lengths patterns args = 0
      && List.for_all atom args && List.for_all test patterns
    in
    child.withs = []
    && (same args simple || same (List.filter explicit args) split)
  in
  let rec children original args = function
    | { Parse.decl = Clause child; _ } :: rest
      when child.with_patterns <> [] && child.rewrites = [] -> (
        match child.lhs.form with
        | Ellipsis -> children original args rest
        | Raw_app (head :: patterns) when same head ->
            if
              String.equal original (Parse.name_text tokens child.lhs)
              && (List.compare_lengths child.with_patterns parent.withs = 0
                 || List.for_all unprojected args)
              || plain args child patterns
            then (
              List.iter
                (fun (p : Parse.expr) -> separator (p.first - 1))
                child.with_patterns;
              children original args rest)
        | _ -> ())
    | { Parse.decl = Clause next; _ } :: rest when next.with_patterns = [] ->
        mark tokens separator name next rest
    | _ -> ()
  in
  match parent.lhs.form with
  | Raw_app (head :: args)
    when same head && parent.with_patterns = [] && parent.rewrites = [] -> (
      match (parent.withs, body) with
      | [], { Parse.decl = Clause next; _ } :: rest ->
          mark tokens separator name next rest
      | _ :: _, _ -> children (Parse.name_text tokens parent.lhs) args body
      | _ -> ())
  | _ -> ()
