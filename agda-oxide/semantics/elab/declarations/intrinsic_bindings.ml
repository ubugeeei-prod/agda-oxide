(* Give each name declared in a [primitive] block its kernel operation. Each
   family of primitives checks its own complete dependent types. *)

let families =
  [
    Interval_primitives.define;
    Text_primitives.define;
    Float_primitives.define;
    Reflection_primitives.define;
    Glue_primitives.define;
    Equality_primitives.define;
  ]

let primitive state token name declared =
  let request = { Intrinsic_request.state; token; name; declared } in
  match List.find_map (fun define -> define request) families with
  | Some definition -> definition
  | None -> Session.unsupported state token ("primitive " ^ name)
