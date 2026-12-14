@@ portable

val select :
  limit:int ->
  fixed:int ->
  order:int array ->
  gains:int array ->
  same:(int -> int -> bool) @ local ->
  price:(int -> int) @ local ->
  bool array option
(** Internal to [Batch]. [order] contains the positive sites sorted by code
    shape. [gains] is private scratch indexed by original site. The caller has
    checked the bounds on sites, capacity and fixed cost. Return a mask in
    original site order, leaving [order] intact for emission. *)
