type plan = {
  changes : Setup_plan.change list;
  unchanged : string list;
  problems : string list;
}

let prefix = "examples/"

let modules bundled =
  List.filter_map
    (fun (path, contents) ->
      if String.starts_with ~prefix path then
        let name =
          String.sub path (String.length prefix)
            (String.length path - String.length prefix)
        in
        if
          (not (String.contains name '/')) && Filename.check_suffix name ".agda"
        then Some (name, contents)
        else None
      else None)
    bundled

let plan ~destination ~force (files : Setup_plan.files) bundled =
  List.fold_right
    (fun (name, contents) plan ->
      let path = Filename.concat destination name in
      match files.read path with
      | Error message -> { plan with problems = message :: plan.problems }
      | Ok None ->
          {
            plan with
            changes =
              Setup_plan.Write
                { path; before = None; after = contents; backup = false }
              :: plan.changes;
          }
      | Ok (Some before) when before = contents ->
          { plan with unchanged = path :: plan.unchanged }
      | Ok (Some before) when force ->
          {
            plan with
            changes =
              Setup_plan.Write
                { path; before = Some before; after = contents; backup = true }
              :: plan.changes;
          }
      | Ok (Some _) ->
          {
            plan with
            problems =
              (path ^ " exists with other contents; pass --force to replace it")
              :: plan.problems;
          })
    (modules bundled)
    { changes = []; unchanged = []; problems = [] }
