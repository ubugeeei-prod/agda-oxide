(* Pattern synonyms. [pattern yes a = true because ofʸ a] makes [yes a] stand
   for the pattern on the right, in patterns and in expressions. The right
   side is resolved where the synonym is declared, so it means there what it
   means everywhere, and is kept as a pattern with a variable for each
   parameter. *)

(* An importer refers to a constructor by the copy it had at the synonym's
   declaration. Two different copies of one constructor leave it to be
   inferred. *)
let distinct_copies uses =
  List.fold_left
    (fun kept (use : Session.scoped_constructor) ->
      let same (other : Session.scoped_constructor) =
        other.constructor = use.constructor
      in
      match List.partition same kept with
      | [], _ -> use :: kept
      | others, _ when List.for_all (( = ) use) others -> kept
      | _, rest -> { use with fixed = None } :: rest)
    [] uses
  |> List.filter (fun use -> use.Session.fixed <> None)

(* The copies written in a pattern where it is declared. A copy that takes
   arguments from the declaring context has no meaning outside it. *)
let copies e pattern =
  let closed (use : Session.scoped_constructor) =
    match use.fixed with
    | Some (Session.Global { prefix = 0; _ }) -> true
    | _ -> false
  in
  let rec collect found = function
    | Session.P_con (_, arguments, origin)
    | Session.P_forced (_, arguments, origin) ->
        Term.tick e.Session.core;
        let uses =
          Option.value ~default:[]
            (Hashtbl.find_opt e.fixed_constructors origin)
        in
        List.fold_left
          (fun found (argument : Session.arg_pattern) ->
            collect found argument.pattern)
          (List.filter closed uses @ found)
          arguments
    | Session.P_as (_, _, pattern) -> collect found pattern
    | Session.P_var _ | Session.P_wild | Session.P_literal _ | Session.P_dot _
    | Session.P_absurd _ ->
        found
  in
  distinct_copies (collect [] pattern)

(* A use as a term checks its constructors at the token of the synonym. *)
let install_copies e token (synonym : Session.synonym) =
  if synonym.copies <> [] then
    Hashtbl.replace e.Session.fixed_constructors token synonym.copies

(* The shape ignores constructor names and compares parameters by position.
   Merge constructor candidates at each corresponding position. *)
let resolve e token = function
  | [] -> raise (Term.Internal "empty pattern synonym overload")
  | first :: alternatives ->
      let different () =
        Session.fail e token
          ("overloaded pattern synonym " ^ first.Session.synonym_name
         ^ " has candidates with different shapes")
      in
      let merge synonym candidate =
        if
          List.length synonym.Session.parameters
          <> List.length candidate.Session.parameters
        then different ();
        let renames =
          List.map2
            (fun (name, visibility) (other, other_visibility) ->
              Term.tick e.Session.core;
              if visibility <> other_visibility then different ();
              (other, name))
            synonym.parameters candidate.parameters
        in
        let rec patterns left right =
          Term.tick e.core;
          match (left, right) with
          | Session.P_var (name, _), Session.P_var (other, _)
            when List.assoc_opt other renames = Some name ->
              left
          | Session.P_wild, Session.P_wild
          | Session.P_absurd _, Session.P_absurd _ ->
              left
          | Session.P_literal (left_atom, _), Session.P_literal (right_atom, _)
            when Term.equal_literals left_atom right_atom ->
              left
          | ( Session.P_con (ids, arguments, origin),
              Session.P_con (others, rest, _) )
            when List.length arguments = List.length rest ->
              let depth = Term.depth e.core in
              Term.enter e.core;
              let arguments =
                List.map2
                  (fun (left : Session.arg_pattern)
                       (right : Session.arg_pattern) ->
                    if
                      left.Session.visibility <> right.Session.visibility
                      || left.argument <> right.argument
                    then different ();
                    {
                      left with
                      Session.pattern = patterns left.pattern right.pattern;
                    })
                  arguments rest
              in
              Term.restore_depth e.core depth;
              let constructors = ids @ others in
              List.iter (fun _ -> Term.tick e.core) constructors;
              Session.P_con
                (List.sort_uniq Int.compare constructors, arguments, origin)
          | _ -> different ()
        in
        {
          synonym with
          Session.stands_for = patterns synonym.stands_for candidate.stands_for;
          Session.copies = distinct_copies (synonym.copies @ candidate.copies);
        }
      in
      List.fold_left merge first alternatives

(* Match the arguments a synonym is used with against its parameters. A
   hidden parameter takes a hidden argument, given by position or by the
   parameter's name, and is left out otherwise. The answer says what stands
   for each parameter and which explicit parameters have no argument. *)
let align ~visibility ~name (synonym : Session.synonym) arguments =
  let rec go parameters arguments =
    match (parameters, arguments) with
    | [], [] -> Ok ([], [])
    | [], _ :: _ -> Error "is given too many arguments"
    | (parameter, wanted) :: parameters, argument :: rest
      when visibility argument = wanted
           &&
           match name argument with
           | None -> true
           | Some given -> String.equal given parameter ->
        Result.map
          (fun (given, missing) ->
            ((parameter, Some argument) :: given, missing))
          (go parameters rest)
    | (parameter, wanted) :: parameters, _ when wanted <> Term.Explicit ->
        Result.map
          (fun (given, missing) -> ((parameter, None) :: given, missing))
          (go parameters arguments)
    | (parameter, _) :: parameters, [] ->
        Result.map
          (fun (given, missing) -> (given, parameter :: missing))
          (go parameters [])
    | _ :: _, _ :: _ -> Error "is given a hidden argument it does not take"
  in
  go synonym.Session.parameters arguments

(* The pattern a synonym stands for, with the patterns it is used with in
   place of its parameters. A hidden parameter that was left out matches
   anything. Every position is that of the use: the synonym may have been
   declared in another source. *)
let rec instantiate token given = function
  | Session.P_var (name, _) -> (
      match List.assoc_opt name given with
      | Some (Some (argument : Session.arg_pattern)) -> argument.Session.pattern
      | Some None | None -> Session.P_wild)
  | Session.P_wild -> Session.P_wild
  | Session.P_absurd _ -> Session.P_absurd token
  | Session.P_literal (literal, _) -> Session.P_literal (literal, token)
  | Session.P_con (ids, arguments, _) ->
      Session.P_con
        ( ids,
          List.map
            (fun (argument : Session.arg_pattern) ->
              {
                argument with
                pattern = instantiate token given argument.Session.pattern;
                origin = token;
              })
            arguments,
          token )
  | (Session.P_dot _ | Session.P_as _ | Session.P_forced _) as pattern ->
      pattern

(* A synonym used as a pattern. *)
let pattern e token candidates (arguments : Session.arg_pattern list) =
  let synonym = resolve e token candidates in
  match
    align
      ~visibility:(fun (argument : Session.arg_pattern) ->
        argument.Session.visibility)
      ~name:(fun (argument : Session.arg_pattern) -> argument.Session.argument)
      synonym arguments
  with
  | Ok (given, []) ->
      List.iter
        (fun synonym ->
          Session.warn_named_use e token synonym.Session.synonym_warning_id)
        candidates;
      instantiate token given synonym.Session.stands_for
  | Ok (_, missing) ->
      Session.fail e token
        (Printf.sprintf "the pattern synonym %s needs %d more argument%s"
           synonym.synonym_name (List.length missing)
           (if List.length missing = 1 then "" else "s"))
  | Error reason ->
      Session.fail e token
        (Printf.sprintf "the pattern synonym %s %s" synonym.synonym_name reason)

(* What a declaration must satisfy: the right side is built from
   constructors, wildcards, and the parameters, each parameter once. *)
let validate e token (synonym : Session.synonym) =
  let seen = ref [] in
  let rec walk = function
    | Session.P_var (name, origin) ->
        if not (List.mem_assoc name synonym.Session.parameters) then
          Session.fail e origin
            (Printf.sprintf
               "%s is neither a constructor nor a parameter of the pattern \
                synonym %s"
               name synonym.synonym_name);
        if List.mem name !seen then
          Session.fail e origin
            (Printf.sprintf "the parameter %s is used twice" name);
        seen := name :: !seen
    | Session.P_wild | Session.P_literal _ | Session.P_absurd _ -> ()
    | Session.P_con ([], _, origin) ->
        Session.fail e origin "no record in scope has the written fields"
    | Session.P_con (_, arguments, _) ->
        List.iter
          (fun (argument : Session.arg_pattern) ->
            walk argument.Session.pattern)
          arguments
    | Session.P_forced (_, _, origin) ->
        Session.unsupported e origin "a dotted constructor in a pattern synonym"
    | Session.P_dot expr ->
        Session.unsupported e expr.first "a dot pattern in a pattern synonym"
    | Session.P_as (_, origin, _) ->
        Session.unsupported e origin "an as-pattern in a pattern synonym"
  in
  walk synonym.stands_for;
  List.iter
    (fun (name, _) ->
      if not (List.mem name !seen) then
        Session.fail e token
          (Printf.sprintf
             "the parameter %s of the pattern synonym %s is not used" name
             synonym.synonym_name))
    synonym.parameters
