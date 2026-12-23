let fixture, refine, check = Pair_slots_test.(fixture, refine, check)

let pack, tails, head_of, head, tail =
  Pair_slots_test.(pack, tails, head_of, head, tail)

let x, y, z = Pair_slots_test.(x, y, z)
let x_slot, y_slot, z_slot = Pair_slots_test.(x_slot, y_slot, z_slot)
let rigid = Pair_slots_test.rigid

let register ~three ~set it =
  it "should pass the free fields between indices and their witnesses"
    (fun () ->
      let t = fixture ~three ~set in
      (* Fix the first [heads] fields, and [witnesses] fields from [depth]. *)
      let indexed ?(owner = z_slot) ?(slot = z_slot) ?(source = y_slot)
          ?(hidden = []) ?(projection = t.second) ?(heads = 1) ?(witnesses = 1)
          depth split =
        let fixed slot = pack t (rigid x_slot []) (rigid slot []) in
        let is_fixed field = field < heads || field >= depth in
        let width = depth + witnesses in
        let rec fields field =
          if field = width then
            rigid owner (List.init width (fun _ -> Term.EProj (1, projection)))
          else
            let component =
              if field >= depth then fixed source
              else if field < heads then fixed x_slot
              else head_of t ~tails_first:field slot
            in
            pack t component (fields (field + 1))
        in
        let ctx = refine t ~hidden (fields 0) in
        let free =
          List.init width Fun.id
          |> List.filter (fun field -> not (is_fixed field))
          |> List.map (fun field -> head t (tail t field z))
        in
        let supplied = if hidden = [] then [ x; y ] else [ x ] in
        check t ctx
          (supplied @ if split then free @ [ tail t width z ] else [ z ])
      in
      indexed 2 true;
      indexed 7 true;
      indexed ~heads:2 ~witnesses:2 5 true;
      indexed ~heads:2 ~witnesses:2 6 true;
      indexed ~heads:2 ~witnesses:2 7 false;
      indexed ~heads:2 ~witnesses:1 5 false;
      indexed ~heads:1 ~witnesses:2 5 false;
      indexed ~heads:2 ~witnesses:2 ~owner:y_slot 5 false;
      indexed ~heads:2 ~witnesses:2 ~source:z_slot 5 false;
      indexed 8 false;
      indexed ~owner:y_slot 2 false;
      indexed ~slot:y_slot 3 false;
      indexed ~source:z_slot 2 false;
      indexed ~hidden:[ y_slot ] 3 false;
      indexed ~projection:t.first 4 false;
      let info = Term.datatype_info t.core t.data in
      info.eta <- false;
      indexed 3 false;
      info.eta <- true;
      info.irrelevant.(0) <- true;
      indexed 3 false)
