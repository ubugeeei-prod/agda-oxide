let describe, assert_eq = Test.(describe, assert_eq)

module Admission = Eval_jit.Admission

(* Exercise the private accumulator through competing body selections. *)
let body operations saving_per_hit =
  let offer =
    Admission.estimate ~hits:1 ~misses:0 ~windows:1 ~saving_per_hit
      ~extra_per_miss:0 ~setup:0
    |> Option.get
  in
  Some Admission.{ operations; offer }

let () =
  describe "EvalJIT batch totals" @@ fun it ->
  let select_bodies = Admission.select_bodies in
  it "should distinguish a tie from a one-word carry across the fixed fee"
    (fun () ->
      let select n =
        select_bodies ~budget:3 ~fixed:max_int
          [: body 1 (max_int - 1); body 2 n; body 3 max_int :]
      in
      assert_eq ~expected:None (select 1);
      assert_eq ~expected:(Some [: 0; 1 :]) (select 2));
  it "should compare low words when both batches carry" (fun () ->
      assert_eq
        ~expected:(Some [: 0; 2 :])
        (select_bodies ~budget:3 ~fixed:max_int
           [: body 1 max_int; body 2 (max_int - 1); body 2 max_int :]));
  it "should preserve all carry words and packed choices at the input bound"
    (fun () ->
      let n = Admission.max_sites and budget = Admission.max_operations in
      let bodies =
        Iarray.init n (fun i -> body (if i = 0 then 2 else 1) max_int)
      in
      assert_eq
        ~expected:(Some (Iarray.init (n - 1) (fun i -> i + 1)))
        (select_bodies ~budget:(budget - 1) ~fixed:max_int bodies))
