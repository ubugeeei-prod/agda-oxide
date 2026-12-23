module Clusters = Sizes.Clusters

let assert_eq = Test.assert_eq

let member source ids : (string, unit) Clusters.member =
  {
    source;
    solver = { left = Infinity; cmp = Le; right = Infinity };
    metas = List.map (fun id -> (id, ())) ids;
  }

let clusters members =
  List.map
    (fun (cluster : _ Clusters.cluster) ->
      ( cluster.ids,
        List.map
          (fun (member : _ Clusters.member) -> member.source)
          cluster.members ))
    (Clusters.of_members members)

let register it =
  it "should join the size constraints that share a metavariable" (fun () ->
      assert_eq
        ~expected:[ ([ 1; 2; 3 ], [ "a"; "b" ]); ([ 4 ], [ "c" ]) ]
        (clusters
           [ member "a" [ 1; 2 ]; member "b" [ 3; 2 ]; member "c" [ 4 ] ]));
  it "should merge earlier clusters that a later constraint relates" (fun () ->
      let ids, members =
        match
          clusters [ member "a" [ 5 ]; member "b" [ 1 ]; member "c" [ 5; 1 ] ]
        with
        | [ cluster ] -> cluster
        | _ -> failwith "expected one cluster"
      in
      assert_eq ~expected:[ 1; 5 ] ids;
      assert_eq ~expected:[ "a"; "b"; "c" ] (List.sort String.compare members));
  it "should order clusters by their oldest metavariable" (fun () ->
      assert_eq
        ~expected:[ ([ 2 ], [ "b" ]); ([ 7; 8 ], [ "a" ]); ([], [ "c"; "d" ]) ]
        (clusters
           [
             member "a" [ 8; 7 ]; member "c" []; member "b" [ 2 ]; member "d" [];
           ]))
