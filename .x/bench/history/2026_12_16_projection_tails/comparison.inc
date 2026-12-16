type t = Old of Old.t | Recent of Recent.t
let old = Sys.getenv_opt "ROUTE" = Some "old"
let create () = if old then Old (Old.create ()) else Recent (Recent.create ())
let dispatch t st ~env ~head ~record =
  match t with
  | Old history -> Old.dispatch history st ~env ~head ~record
  | Recent history -> Recent.dispatch history st ~env ~head ~record

let resume_body t st ~env ~body ~point =
  match t with
  | Old _ -> Null
  | Recent history -> Recent.resume_body history st ~env ~body ~point
