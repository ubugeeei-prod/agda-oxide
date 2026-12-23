(* Adjacent arguments often repeat, as in [A × A]. The comparison just made
   answers for the next one too: what it solved or postponed still holds.
   Comparing both would double the work at each level of a type built that
   way. Sharing survives in the copies of [Rename], which copies equal
   neighbors once. *)
let[@inline] repeats_argument st left right lefts rights =
  match (lefts, rights) with
  | Term.EApp a :: _, Term.EApp b :: _ ->
      Eval.force_operand st a == left && Eval.force_operand st b == right
  | _ -> false

let[@inline] repeats_field st left right lefts rights =
  match (lefts, rights) with
  | a :: _, b :: _ ->
      Eval.force_operand st a == left && Eval.force_operand st b == right
  | _ -> false
