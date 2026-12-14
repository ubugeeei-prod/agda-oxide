module Rules = Rules

type input = Variable of int | Evaluate of int

type t = {
  meta : int;
  solution : Term.value option;
  arity : int;
  head : int;
  definition : Term.definition;
  rule : Rules.rule;
  inputs : input iarray;
  operands : Term.term iarray;
}

let operands p = p.operands

let[@inline] native (st : Term.t) =
  match st.evaluation with
  | Term.Families { mode = Term.Native; _ } -> true
  | _ -> false

let[@zero_alloc] valid p (st : Term.t) ~arity =
  p.arity = arity && native st
  && st.call_inference = Term.Unique
  && Eval.can_reuse_opening st && p.meta < st.meta_count
  && st.metas.(p.meta).solution == p.solution
  && p.head < st.global_count
  &&
  let g = st.globals.(p.head) in
  (not g.sealed) && g.definition == p.definition

(* The generic application collector is strict and visits operands from
   right to left. Decline cases with a separate evaluation order. *)
let rec application n args = function
  | Term.App (fn, x) when n < Rules.max_arguments ->
      application (n + 1) (x :: args) fn
  | Term.Def id when n > 0 -> (id, n, args)
  | _ -> raise Exit

let compile rules (st : Term.t) meta solution arity leaf =
  let head, arguments, args = application 0 [] leaf in
  let rule =
    match Rules.find rules ~head ~arguments with
    | Some rule -> rule
    | None -> raise Exit
  in
  if head >= st.global_count then raise Exit;
  let g = st.globals.(head) in
  if g.sealed then raise Exit;
  (match (rule, g.definition) with
  | Rules.Neutral, (Term.Axiom | Term.Datatype _) -> ()
  | Rules.Transport, Term.Primitive (Term.Kan (Term.Transport, _)) -> ()
  | _ -> raise Exit);
  (match args with
  | [ (Term.App _ as a); b ] when a == b -> raise Exit
  | [ _; _; Term.App _ ] -> raise Exit
  | _ -> ());
  let residual = ref [] and next = ref 0 in
  let input = function
    | Term.Var k -> if k < 0 || k >= arity then raise Exit else Variable k
    | term ->
        let i = !next in
        incr next;
        residual := term :: !residual;
        Evaluate i
  in
  let inputs = Iarray.of_list (List.map input args) in
  {
    meta;
    solution;
    arity;
    head;
    definition = g.definition;
    rule;
    inputs;
    operands = Iarray.of_list (List.rev !residual);
  }

let prepare rules (st : Term.t) ~meta ~observed ~arity =
  if
    (not (native st))
    || meta < 0 || meta >= st.meta_count || arity < 2 || arity > 32
    || st.metas.(meta).solution != observed
  then None
  else
    match observed with
    | Some (Term.VLam (_, { env = []; body })) -> (
        match Eval.applied_leaf body (arity - 1) with
        | Null -> None
        | This leaf -> (
            try Some (compile rules st meta observed arity leaf)
            with Exit -> None))
    | _ -> None

(* Preserve fresh binding cells whenever a residual expression might
   capture its environment. Evaluate each input on every invocation. *)
let interpret p st env =
  if
    List.compare_length_with env p.arity <> 0 || not (valid p st ~arity:p.arity)
  then Null
  else (
    Term.enter st;
    let bound =
      if Iarray.length p.operands = 0 then env else Eval.bind_slice env [] []
    in
    let rec collect i rest =
      if i < 0 then rest
      else
        let arg =
          match Iarray.get p.inputs i with
          | Variable slot -> Term.lookup env slot
          | Evaluate k -> Eval.eval st bound (Iarray.get p.operands k)
        in
        collect (i - 1) (arg :: rest)
    in
    let args = collect (Iarray.length p.inputs - 1) [] in
    let result =
      match p.rule with
      | Rules.Neutral -> Term.VDef (p.head, Term.spine_of args)
      | Rules.Transport -> Eval.apply_definition st p.head p.definition args
    in
    st.depth <- st.depth - 1;
    This result)

(* Only bounded indices and fixed templates enter the generated function.
   Use explicit bindings to make order independent of OCaml argument order. *)
let emit p =
  let source = Buffer.create 512 in
  let out fmt = Printf.bprintf source fmt in
  out "(fun st env _operands -> Term.enter st;\n";
  if Iarray.length p.operands > 0 then
    out "let bound=Eval.bind_slice env [] [] in\n";
  let n = Iarray.length p.inputs in
  for i = n - 1 downto 0 do
    out "let a%d=" i;
    (match Iarray.get p.inputs i with
    | Variable k -> out "Term.lookup env %d" k
    | Evaluate k -> out "Eval.eval st bound (Iarray.get _operands %d)" k);
    out " in\n"
  done;
  let names = List.init n (Printf.sprintf "a%d") in
  (match p.rule with
  | Rules.Neutral ->
      let spine =
        String.concat ";" (List.rev_map (fun name -> "Term.EApp " ^ name) names)
      in
      out "let answer=Term.VDef (%d,[%s]) in\n" p.head spine
  | Rules.Transport ->
      out
        "let answer=Eval.apply_definition st %d \
         st.Term.globals.(%d).definition [%s] in\n"
        p.head p.head (String.concat ";" names));
  out "st.Term.depth <- st.Term.depth - 1; answer)";
  Buffer.contents source
