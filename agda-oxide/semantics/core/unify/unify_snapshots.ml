(* What a comparison can change apart from its answer. Its result can stand
   for another run only when none of this moved: the count of decisions that
   depended on the depth of an argument, the trials rolled back, the
   metavariables and the queue of postponed equations. *)
type t = #{
  fuel : int;
  reads : int;
  epoch : int;
  metas : int;
  solved : int;
  pending : Term.postponed list;
}

let[@inline] take st =
  #{
     fuel = st.Term.fuel;
     reads = st.scope.argument_reads;
     epoch = st.retractions;
     metas = st.meta_count;
     solved = st.solved;
     pending = st.postponed;
   }

(* The steps taken since the snapshot. *)
let[@inline] cost st before = before.#fuel - st.Term.fuel

(* New solutions are not checked here. A caller that requires
   [Eval.can_reuse_opening] has already compared their count. *)
let[@inline] undisturbed st before =
  before.#reads = st.Term.scope.argument_reads
  && before.#epoch = st.retractions
  && before.#metas = st.meta_count
  && before.#pending == st.postponed

let[@inline] unsolved st before = before.#solved = st.Term.solved
