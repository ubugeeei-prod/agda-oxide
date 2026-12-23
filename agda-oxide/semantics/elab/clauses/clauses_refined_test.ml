module Refined = Clauses.Refined

let assert_eq = Test.assert_eq

(* The definition by pairs of clauses that the tree of positions replaces. *)
let may_refine (earlier : Refined.clause) (later : Refined.clause) =
  let rec pattern earlier later =
    match (earlier, later) with
    | Session.P_as (_, _, earlier), _ -> pattern earlier later
    | _, Session.P_as (_, _, later) -> pattern earlier later
    | ( (Session.P_con _ | Session.P_forced _ | Session.P_literal _),
        (Session.P_var _ | Session.P_wild | Session.P_dot _) ) ->
        true
    | ( ( Session.P_con (left, left_fields, _)
        | Session.P_forced (left, left_fields, _) ),
        ( Session.P_con (right, right_fields, _)
        | Session.P_forced (right, right_fields, _) ) ) ->
        List.exists (fun id -> List.mem id right) left
        && arguments left_fields right_fields
    | _ -> false
  and arguments earlier later =
    match (earlier, later) with
    | [], [] -> false
    | ( (left : Session.arg_pattern) :: earlier,
        (right : Session.arg_pattern) :: later )
      when left.visibility = right.visibility
           && Option.equal String.equal left.argument right.argument ->
        pattern left.pattern right.pattern || arguments earlier later
    | _ -> true
  in
  List.exists
    (fun (left, slot) ->
      match List.find_opt (fun (_, other) -> other = slot) later.active with
      | Some (right, _) -> pattern left right
      | None -> (
          match left with
          | Session.P_var _ | Session.P_wild | Session.P_dot _ -> false
          | _ -> true))
    earlier.active
  || arguments earlier.written later.written

let count_pairs rows =
  let rec count index found earlier = function
    | [] -> found
    | row :: rest ->
        let refined =
          List.exists (fun before -> may_refine before row) earlier
        in
        count (index + 1)
          (if refined then index + 1 else found)
          (row :: earlier) rest
  in
  count 0 0 [] rows

let argument ?(visibility = Term.Explicit) ?name pattern =
  { Session.visibility; argument = name; pattern; origin = 0 }

let clause ?(active = []) written = { Refined.active; written }

let register it =
  it "should agree with comparing every pair of clauses" (fun () ->
      let random = Random.State.make [| 7 |] in
      let pick n = Random.State.int random n in
      let rec pattern depth =
        match pick (if depth = 0 then 5 else 9) with
        | 0 | 1 -> Session.P_var ("x", 0)
        | 2 -> Session.P_wild
        | 3 -> Session.P_literal (Term.Nat (pick 2), 0)
        | 4 -> Session.P_absurd 0
        | 5 -> Session.P_as ("y", 0, pattern (depth - 1))
        | 6 -> Session.P_forced ([ pick 3 ], fields depth, 0)
        | 7 -> Session.P_con ([ pick 3; 3 + pick 2 ], fields depth, 0)
        | _ -> Session.P_con ([ pick 3 ], fields depth, 0)
      and fields depth =
        List.init
          (if pick 9 = 0 then 1 else 2)
          (fun _ ->
            let visibility =
              if pick 9 = 0 then Term.Implicit else Term.Explicit
            in
            argument ~visibility (pattern (depth - 1)))
      in
      for _ = 1 to 4000 do
        let rows =
          List.init
            (1 + pick 5)
            (fun _ ->
              let active =
                List.filter_map
                  (fun slot ->
                    if pick 4 = 0 then Some (pattern 1, slot) else None)
                  [ 0; 1 ]
              in
              clause ~active (fields 2))
        in
        assert_eq ~expected:(count_pairs rows)
          (Refined.count (Term.create ()) rows)
      done);
  it "should read a deep overloaded pattern once" (fun () ->
      let core = Term.create () in
      let before = core.Term.fuel in
      let rec nested depth =
        if depth = 0 then Session.P_wild
        else Session.P_con ([ 0; 1; 2; 3 ], [ argument (nested (depth - 1)) ], 0)
      in
      let clauses =
        [ clause [ argument (nested 60) ]; clause [ argument (nested 60) ] ]
      in
      assert_eq ~expected:0 (Refined.count core clauses);
      assert_eq ~expected:true (before - core.fuel < 200));
  it "should look each clause up once" (fun () ->
      let steps size =
        let core = Term.create () in
        let before = core.Term.fuel in
        let rows =
          List.concat
            (List.init size (fun i ->
                 List.init size (fun j ->
                     clause
                       [
                         argument (Session.P_con ([ i ], [], 0));
                         argument (Session.P_con ([ j ], [], 0));
                       ])))
        in
        assert_eq ~expected:0 (Refined.count core rows);
        before - core.fuel
      in
      assert_eq ~expected:true (steps 40 <= 5 * steps 20))
