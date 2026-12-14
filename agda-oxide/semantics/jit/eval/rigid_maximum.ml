(* Keep the maximum-only API for existing trace compilers. Mixed bodies
   should use Rigid_level.plan directly. *)
type use = Rigid_level.maximum = private {
  left : int;
  right : int;
  guard : int;
  first : bool;
}

let observe = Rigid_level.observe
let[@zero_alloc] holds a b = Rigid_level.holds a b
let emit_guard = Rigid_level.emit_guard
let plan = Rigid_level.plan_maxima
