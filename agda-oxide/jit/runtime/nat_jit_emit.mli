@@ portable

val emit :
  check_input:bool ->
  arena:int ->
  (Cranelift.t -> entry:Cranelift.func -> 'a) ->
  Nat_jit_plan.t ->
  'a
(** Emit a validated natural plan into one Cranelift builder and finish it with
    the selected native target operation. *)
