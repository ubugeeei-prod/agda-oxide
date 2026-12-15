module Level = Rigid_level

(* Keep the maximum-only API for existing trace compilers. Mixed bodies
   should use Rigid_level.plan directly. *)
type use = Level.maximum = private {
  left : int;
  right : int;
  guard : int;
  first : bool;
}

let observe = Level.observe
let[@zero_alloc] holds a b = Level.holds a b
let emit_guard = Level.emit_guard
let plan = Level.plan_maxima
