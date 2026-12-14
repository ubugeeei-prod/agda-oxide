@@ portable

val add : #(int * int) -> #(int * int) -> #(int * int)
[@@zero_alloc]
(** Exact totals within the EvalJIT batch bound. The low word is in
    [0 .. max_int]. Start at [#(0, gain)] or a single negative charge. *)

val charge : int -> #(int * int) [@@zero_alloc]
val beats : #(int * int) -> #(int * int) -> bool [@@zero_alloc]
