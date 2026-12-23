let describe, assert_eq = Test.(describe, assert_eq)

(* What importing the full record of each check brings: every event of every
   module below, once per module, in the order it happened. *)
module Reference = struct
  type t = {
    brought : (int, unit) Hashtbl.t;
    builtins : (string, int) Hashtbl.t;
    mutable instances : (int * int) list;
    mutable rules : int list;
  }

  let create () =
    {
      brought = Hashtbl.create 16;
      builtins = Hashtbl.create 16;
      instances = [];
      rules = [];
    }

  let rec apply view = function
    | Interface.Imported (_, interface) ->
        if not (Hashtbl.mem view.brought interface.Interface.id) then (
          Hashtbl.replace view.brought interface.id ();
          List.iter (apply view) interface.events)
    | Interface.Bound (name, id) -> Hashtbl.replace view.builtins name id
    | Interface.Instance { head; candidate } ->
        view.instances <- (head, candidate) :: view.instances
    | Interface.Rewrite_rule number -> view.rules <- number :: view.rules
    | _ -> ()

  let candidates view head =
    List.filter_map
      (fun (other, candidate) -> if other = head then Some candidate else None)
      view.instances

  let conflict view interface =
    let visited = Hashtbl.create 16 in
    let rec first = function
      | [] -> None
      | event :: rest -> (
          match visit event with None -> first rest | found -> found)
    and visit = function
      | Interface.Imported (_, interface) ->
          let id = interface.Interface.id in
          if Hashtbl.mem view.brought id || Hashtbl.mem visited id then None
          else (
            Hashtbl.replace visited id ();
            first interface.events)
      | Interface.Bound (name, id) -> (
          match Hashtbl.find_opt view.builtins name with
          | Some current when current <> id -> Some name
          | _ -> None)
      | _ -> None
    in
    visit (Interface.Imported ("", interface))
end

let () =
  describe "interface replay" @@ fun it ->
  let source = Source.of_string "module M where\n" in
  let finish ~loaded view id =
    Interface.finish ~loaded view ~id ~path:"M.agda" ~source ~scope:id
      ~options:Options.default ~warnings:[] ~steps:0
  in
  let names = [ "A"; "B"; "C" ] in
  it "should bring what replaying every event of every module would" (fun () ->
      let random = Random.State.make [| 11 |] in
      let pick n = Random.State.int random n in
      for _ = 1 to 400 do
        let loaded = Interface.view () in
        let checked = ref [] in
        for id = 0 to 11 do
          let view = Interface.view () and reference = Reference.create () in
          let happened event =
            Interface.happened ~loaded view event;
            Reference.apply reference event
          in
          for _ = 1 to pick 5 do
            match pick 8 with
            | 0 -> happened (Interface.Bound (List.nth names (pick 3), pick 3))
            | 1 ->
                happened
                  (Interface.Instance { head = pick 2; candidate = pick 100 })
            | 2 -> happened (Interface.Rewrite_rule (pick 100))
            | _ -> (
                match !checked with
                | [] -> ()
                | known ->
                    let interface = List.nth known (pick (List.length known)) in
                    assert_eq
                      ~expected:(Reference.conflict reference interface)
                      (Interface.conflict view interface);
                    happened (Interface.Imported ("M", interface)))
          done;
          List.iter
            (fun name ->
              assert_eq
                ~expected:(Hashtbl.find_opt reference.builtins name)
                (Interface.bound view name))
            names;
          List.iter
            (fun head ->
              assert_eq
                ~expected:(Reference.candidates reference head)
                (Interface.candidates view head))
            [ 0; 1 ];
          assert_eq ~expected:reference.rules (Interface.rewrite_rules view);
          checked := finish ~loaded view id :: !checked
        done
      done);
  it "should keep usage warnings of modules that only pass them on" (fun () ->
      let loaded = Interface.view () in
      let base = Interface.view () in
      Interface.note_usage_warning base (Some "old");
      Interface.warn_on_usage base 5 "use new";
      let base = finish ~loaded base 0 in
      let importing id interface =
        let view = Interface.view () in
        Interface.happened ~loaded view (Interface.Imported ("M", interface));
        (view, finish ~loaded view id)
      in
      let _, middle = importing 1 base in
      let view, top = importing 2 middle in
      assert_eq ~expected:(Some "use new") (Interface.usage_warning view 5);
      match top.Interface.usage with
      | Interface.Ordinary [ "old" ] -> ()
      | _ -> Test.fail "lost the spelling that a warning is attached to");
  it "should replay a module with effects once however many paths reach it"
    (fun () ->
      let loaded = Interface.view () in
      let check id events =
        let view = Interface.view () in
        List.iter (Interface.happened ~loaded view) events;
        finish ~loaded view id
      in
      let base = check 0 [ Interface.Bound ("NATURAL", 7) ] in
      let next = ref 1 in
      let layer below =
        List.init 6 (fun _ ->
            let id = !next in
            incr next;
            check id
              (List.map (fun below -> Interface.Imported ("M", below)) below))
      in
      let rec build n below =
        if n = 0 then below else build (n - 1) (layer below)
      in
      List.iter
        (fun (interface : _ Interface.t) ->
          assert_eq ~expected:6 (List.length interface.events);
          match interface.replay with
          | [ Interface.Imported (_, only) ] ->
              assert_eq ~expected:0 only.Interface.id
          | _ -> Test.fail "kept more than the one module with an effect")
        (build 4 (layer [ base ])))
