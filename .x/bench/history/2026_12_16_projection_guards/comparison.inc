type t = Old of Old.t | Recent of Recent.t
let old = Sys.getenv_opt "ROUTE" = Some "old"
let create () = if old then Old (Old.create ()) else Recent (Recent.create ())
let dispatch t st ~env ~head ~record =
  match t with
  | Old history -> Old.dispatch history st ~env ~head ~record
  | Recent history -> Recent.dispatch history st ~env ~head ~record
