let d ?(usable = true) depth = Size_change.decrease ~usable depth

let of_rows rows =
  let rows = Array.of_list (List.map Array.of_list rows) in
  Size_change.matrix ~rows:(Array.length rows)
    ~columns:(if Array.length rows = 0 then 0 else Array.length rows.(0))
    (fun row column -> rows.(row).(column))

let compose = Size_change.compose ~cutoff:0
let compose_order = Size_change.compose_order ~cutoff:0

let graph calls =
  let graph = Size_change.create () in
  List.iter
    (fun (caller, callee, rows) ->
      Size_change.add graph ~caller ~callee (of_rows rows))
    calls;
  graph
