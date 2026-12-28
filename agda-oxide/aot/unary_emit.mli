@@ portable

val emit :
  arena:int ->
  (Cranelift.t -> entry:Cranelift.func -> 'a) ->
  Nat_jit.Plan.t ->
  'a
(** Emit a validated natural plan into one Cranelift builder and finish it with
    the selected object or dump operation. Check every incoming ABI word. *)
