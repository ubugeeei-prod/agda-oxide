(* Exploring a printed term of a goal: select a printed atom and normalise
   it, unfold it, show its type, or show hidden arguments, again and again,
   as the shared infoview asks through [ag2o/explore]. *)

type part = Goal_type | Entry_type of int | Entry_value of int
type action = Normalise | Implicit | Unfold | Type
type step = Atom of int | Act of action

(* A term being explored: open over [names], newest first, shown with
   hidden arguments when [braced]. *)
type state = { term : Term.term; names : string list; braced : bool }

let max_steps = 32

(* The environment of a term over [names] in the goal's context: the
   context's own values, and a variable for each binder printed inside. *)
let environment (ctx : Context.t) names =
  let extra = List.length names - ctx.Context.level in
  List.init extra (fun index ->
      { Term.operand_raw = Term.VRigid (ctx.level + extra - 1 - index, []) })
  @ ctx.env

let start ~names core (ctx : Context.t) (goal : Elab.goal) = function
  | Goal_type ->
      Ok
        {
          term = Eval.quote core ctx.level goal.goal_type;
          names;
          braced = false;
        }
  | Entry_type index -> (
      match List.nth_opt (List.rev ctx.types) index with
      | Some type_ ->
          Ok { term = Eval.quote core ctx.level type_; names; braced = false }
      | None -> Error "unknown context entry")
  | Entry_value index -> (
      match List.nth_opt (List.rev ctx.env) index with
      | Some operand ->
          Ok
            {
              term = Eval.quote core ctx.level (Eval.force_operand core operand);
              names;
              braced = false;
            }
      | None -> Error "unknown context entry")

(* The term the [index]th printed atom stands for, with its names. *)
let atom context core state index =
  let found = ref None and count = ref 0 in
  ignore
    (Goal_display.print ~braced:state.braced
       ~atom:(fun printed names ->
         if !count = index then found := Some (printed, names);
         incr count)
       context core state.names state.term);
  match !found with
  | Some (Print.Atom.Global id, _) ->
      let term =
        match (Term.global core id).Term.definition with
        | Term.Constructor _ -> Term.Con id
        | _ -> Term.Def id
      in
      Ok { state with term; names = [] }
  | Some (Print.Atom.Variable variable, names) ->
      Ok { state with term = Term.Var variable; names }
  | Some (Print.Atom.Metavariable meta, names) ->
      Ok { state with term = Term.Meta meta; names }
  | Some ((Print.Atom.Literal | Print.Atom.Sort), _) ->
      Error "A literal or sort cannot be explored"
  | None -> Error "unknown sub-term"

let act ~goals context core (ctx : Context.t) state = function
  | Implicit -> Ok { state with braced = true }
  | Normalise ->
      let value = Eval.eval core (environment ctx state.names) state.term in
      Ok { state with term = Eval.quote core (List.length state.names) value }
  | Unfold -> (
      match state.term with
      | Term.Def id -> (
          match Eval.eval core [] (Term.Def id) with
          | Term.VDef (other, []) when other = id -> Error "Nothing to unfold"
          | value ->
              Ok { state with term = Eval.quote core 0 value; names = [] })
      | _ -> Error "Only a definition can be unfolded")
  | Type -> (
      match state.term with
      | Term.Def id | Term.Con id ->
          Ok
            {
              state with
              term = Eval.quote core 0 (Term.global core id).type_value;
              names = [];
            }
      | Term.Var index
        when index >= List.length state.names - ctx.level
             && index < List.length state.names -> (
          (* A variable of the goal's context. *)
          let slot = index - (List.length state.names - ctx.level) in
          match List.nth_opt ctx.types slot with
          | Some type_ ->
              Ok
                {
                  state with
                  term = Eval.quote core ctx.level type_;
                  names =
                    List.filteri
                      (fun position _ -> position >= index - slot)
                      state.names;
                }
          | None -> Error "unknown variable")
      | Term.Meta meta -> (
          match Hashtbl.find_opt context.Goal_display.metas meta with
          | Some number -> (
              match goals number with
              | Some (other : Elab.goal) ->
                  Ok
                    {
                      state with
                      term =
                        Eval.quote other.goal_core other.goal_ctx.Context.level
                          other.goal_type;
                      names = Goal_display.shown_names other.goal_ctx;
                    }
              | None -> Error "the goal was not reached")
          | None -> Error "Only a goal's type is known")
      | _ -> Error "The type of this term is not known")

let explore ~goals context ~goal part steps =
  match goals goal with
  | None -> Error "the goal was not reached"
  | Some (recorded : Elab.goal) ->
      let core = recorded.goal_core and ctx = recorded.goal_ctx in
      if List.length steps > max_steps then Error "too many exploration steps"
      else
        let fuel = core.Term.fuel and depth = core.depth in
        core.fuel <- 1_000_000;
        Fun.protect
          ~finally:(fun () ->
            core.fuel <- fuel;
            core.depth <- depth)
          (fun () ->
            let names = Goal_display.shown_names ctx in
            match
              List.fold_left
                (fun state step ->
                  Result.bind state (fun state ->
                      match step with
                      | Atom index -> atom context core state index
                      | Act action -> act ~goals context core ctx state action))
                (start ~names core ctx recorded part)
                steps
            with
            | Ok state ->
                Ok
                  (Goal_display.print ~braced:state.braced context core
                     state.names state.term)
            | Error message -> Error message
            | exception
                ( Term.Resource_exhausted _ | Term.Internal _
                | Invalid_argument _ | Not_found | Failure _ | Stack_overflow )
              ->
                Error "The term could not be explored within the budget")
