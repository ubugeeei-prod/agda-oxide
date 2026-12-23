let local_get, local_set, i32_const = Builder.(local_get, local_set, i32_const)

(* {1 Conditionals and loops}

   Each function emits what its arguments emit, in order, and closes every
   block that it opens. *)

let if_else b result yes no =
  Builder.if_ b result;
  yes ();
  Builder.else_ b;
  no ();
  Builder.end_ b

let when_ b body =
  Builder.if_ b None;
  body ();
  Builder.end_ b

(* Repeat [body]. Directly inside it, branch 0 starts the next round and
   branch 1 leaves the loop. *)
let endless b body =
  Builder.block b;
  Builder.loop b;
  body ();
  Builder.br b 0;
  Builder.end_ b;
  Builder.end_ b

(* Repeat [body] until [stop] leaves a nonzero value on the stack. *)
let until b stop body =
  endless b (fun () ->
      stop ();
      Builder.br_if b 1;
      body ())

(* Run [body] again as long as it leaves a nonzero value on the stack. *)
let repeat_while b body =
  Builder.loop b;
  body ();
  Builder.br_if b 0;
  Builder.end_ b

(* {1 Counters} *)

let increase b x ~by =
  local_get b x;
  i32_const b by;
  Builder.i32_add b;
  local_set b x

let decrease b x ~by =
  local_get b x;
  i32_const b by;
  Builder.i32_sub b;
  local_set b x
