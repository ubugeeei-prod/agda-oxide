let describe, require, fail = Test.(describe, require, fail)
let equal_string, assert_eq = Test.(equal_string, assert_eq)

module Components = Synth_components

exception Reached of Elab.goal

(* The checker state at the first goal of [text]. *)
let goal text =
  match
    Check.run
      ~solve:(fun goal _ -> raise (Reached goal))
      (Source.of_string text)
  with
  | exception Reached goal -> goal
  | Ok _ | Error _ -> fail "the check did not reach the goal"

let env (goal : Elab.goal) =
  let names, taken = Synth_scope.index_scope goal.goal_scope in
  {
    Components.core = goal.goal_core;
    names;
    taken;
    recursive = [];
    smaller = [];
    hints = [];
    max_heads = 256;
    spend = ignore;
    globals = None;
  }

let pair =
  "record _∧_ (A B : Set) : Set where\n\
  \  constructor _,_\n\
  \  field\n\
  \    fst : A\n\
  \    snd : B\n"

let () =
  describe "synth components" @@ fun it ->
  it "should project a local of a record type, nested fields included"
    (fun () ->
      let goal =
        goal (pair ^ "f : (A B C : Set) → (A ∧ B) ∧ C → A\nf A B C x = ?\n")
      in
      let heads =
        Components.heads (env goal) goal.goal_ctx goal.goal_type
        |> List.filter (fun (head : Components.head) -> head.path <> [])
        |> List.map (fun (head : Components.head) ->
               List.map
                 (fun (projection : Components.global) -> projection.name)
                 head.path)
      in
      require
        (List.mem [ "_∧_.fst"; "_∧_.fst" ] heads)
        "fst of fst of x is a component";
      require (not (List.mem [ "_∧_.snd" ] heads)) "snd of x has type C, not A");
  it "should never offer a projection without a local to project" (fun () ->
      let goal = goal (pair ^ "f : (A : Set) → A\nf A = ?\n") in
      require
        (List.for_all
           (fun (head : Components.head) -> head.path = [])
           (Components.heads (env goal) goal.goal_ctx goal.goal_type))
        "a projection head without a local");
  it "should render projections around the component's own arguments" (fun () ->
      let render =
        Components.render_path
          (fun arguments ->
            Some (Synth_expr.Apply (Synth_expr.Name "z", arguments)))
          1
          [ ("fst", 0); ("g", 1) ]
      in
      match render [ Synth_expr.Name "a"; Synth_expr.Name "b" ] with
      | Some expr ->
          equal_string ~expected:"g (fst (z a)) b" (Synth_expr.render expr)
      | None -> fail "no rendering");
  it "should resolve smaller names to the variables they stand for" (fun () ->
      let goal =
        goal
          "data N : Set where\n\
          \  z : N\n\
          \  s : N → N\n\
           f : N → N\n\
           f z = z\n\
           f (s n) = ?\n"
      in
      let levels = Components.levels (env goal) goal.goal_ctx [ "n"; "m" ] in
      assert_eq ~expected:1 (List.length levels))
