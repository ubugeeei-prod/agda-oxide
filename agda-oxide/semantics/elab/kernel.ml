open Core
open Context
open Session
open Metas

(* A checker for elaborated core terms. With-abstraction rewrites types
   syntactically, so its result is checked again before it is trusted. *)

exception Ill_typed of string
exception Unsolved_metavariable

let rec core_infer e ctx term =
  match term with
  | Var index ->
      if index < 0 || index >= ctx.level then
        raise (Ill_typed "unbound variable");
      List.nth ctx.types index
  | Def id -> (Core.global e.core id).type_value
  | App _ -> (
      let head, arguments = Core.spine_view [] term in
      match head with
      | Con _ -> raise (Ill_typed "a constructor needs an expected type")
      | _ ->
          List.fold_left
            (fun type_ argument ->
              match Core.force e.core type_ with
              | VPi (_, domain, closure) ->
                  core_check e ctx argument domain;
                  Core.instantiate e.core closure (eval e ctx argument)
              | other ->
                  raise
                    (Ill_typed
                       (show e ctx other
                      ^ " is applied but is not a function type")))
            (core_infer e ctx head) arguments)
  | Pi (binder, domain, codomain) -> (
      let domain_sort = infer_sort e ctx domain in
      let inner = bind e ctx "" binder (eval e ctx domain) in
      let codomain_sort = infer_sort e inner codomain in
      try VSort (Core.pi_sort e.core ctx.level domain_sort codomain_sort)
      with Invalid_function_sort ->
        raise (Ill_typed (function_sort_error e ctx domain_sort codomain_sort)))
  | Sort (Universe level | Proposition level) ->
      core_check e ctx level (VDef (Core.level_type, []));
      VSort (VUniverse (Core.level_successor e.core (eval e ctx level)))
  | Sort (Omega level | Proposition_omega level) -> VSort (VOmega (level + 1))
  | Sort (Strict level) ->
      core_check e ctx level (VDef (Core.level_type, []));
      VSort (VStrict (Core.level_successor e.core (eval e ctx level)))
  | Sort (Strict_omega level) -> VSort (VStrict_omega (level + 1))
  | Sort Size_universe -> VSort (Core.successor_sort e.core VSize_universe)
  | Sort Interval_universe ->
      VSort (Core.successor_sort e.core VInterval_universe)
  | Sort Level_universe -> VSort (Core.successor_sort e.core VLevel_universe)
  | Lit (Nat _ | Wide_nat _) -> (
      match builtin e "NATURAL" with
      | Some nat -> VDef (nat, [])
      | None ->
          raise (Ill_typed "a natural literal without the NATURAL builtin"))
  | Lit (Text _) -> (
      match builtin e "STRING" with
      | Some id -> VDef (id, [])
      | None -> raise (Ill_typed "a string literal without the STRING builtin"))
  | Lit (Character _) -> (
      match builtin e "CHAR" with
      | Some id -> VDef (id, [])
      | None -> raise (Ill_typed "a character literal without the CHAR builtin")
      )
  | Lit (Float _) -> (
      match builtin e "FLOAT" with
      | Some id -> VDef (id, [])
      | None -> raise (Ill_typed "a float literal without the FLOAT builtin"))
  | Lit (Word _) -> (
      match builtin e "WORD64" with
      | Some id -> VDef (id, [])
      | None -> raise (Ill_typed "a word literal without the WORD64 builtin"))
  | Lit (Name _) -> (
      match builtin e "QNAME" with
      | Some id -> VDef (id, [])
      | None -> raise (Ill_typed "a name literal without the QNAME builtin"))
  | Lit (Metavariable _) -> (
      match builtin e "AGDAMETA" with
      | Some id -> VDef (id, [])
      | None -> raise (Ill_typed "a metavariable literal without AGDAMETA"))
  | Proj (record, field, projection) -> (
      let record_type = core_infer e ctx record in
      match
        spine_type e record_type (eval e ctx record)
          [ EProj (field, projection) ]
      with
      | Some type_ -> type_
      | None ->
          raise (Ill_typed "a projection from a value that is not a record"))
  | Meta _ -> raise Unsolved_metavariable
  | Lam _ | Con _ -> raise (Ill_typed "this term needs an expected type")

and infer_sort e ctx term =
  match Core.force e.core (core_infer e ctx term) with
  | VSort sort -> sort
  | other -> raise (Ill_typed (show e ctx other ^ " is not a sort"))

and core_check e ctx term expected =
  let expected = Core.force e.core expected in
  match (term, expected) with
  | Lam (_, body), VPi (binder, domain, closure) ->
      core_check e
        (bind e ctx "" binder domain)
        body
        (Core.instantiate e.core closure (VRigid (ctx.level, [])))
  | Lam (binder, body), expected when path_type e expected <> None ->
      let _, family, x, y = Option.get (path_type e expected) in
      let builtin_value name =
        match builtin e name with
        | Some id -> VDef (id, [])
        | None -> raise (Ill_typed "a path type without the interval")
      in
      core_check e
        (bind e ctx "" binder (builtin_value "INTERVAL"))
        body
        (Core.apply e.core family (VRigid (ctx.level, [])));
      List.iter
        (fun (name, endpoint) ->
          let actual = Core.eval e.core (builtin_value name :: ctx.env) body in
          if not (Core.convertible e.core ctx.level actual endpoint) then
            raise (Ill_typed "a path lambda does not have its endpoints"))
        [ ("IZERO", x); ("IONE", y) ]
  | _ -> (
      let head, arguments = Core.spine_view [] term in
      let agree inferred =
        try
          Core.equate_types e.core
            ~variable_type:(stack_ fun slot -> slot_type ctx slot)
            ctx.level inferred expected
        with Mismatch ->
          raise
            (Ill_typed
               (Printf.sprintf "%s !=< %s" (show e ctx inferred)
                  (show e ctx expected)))
      in
      match (head, expected) with
      | Con constructor, VDef (data, spine)
        when (constructor_of e constructor).datatype = data ->
          let info = constructor_of e constructor in
          let parameters = take info.parameters (arguments_of_spine spine) in
          let type_ =
            List.fold_left (instantiate_pi e)
              (Core.global e.core constructor).type_value parameters
          in
          agree
            (List.fold_left
               (fun type_ argument ->
                 match Core.force e.core type_ with
                 | VPi (_, domain, closure) ->
                     core_check e ctx argument domain;
                     Core.instantiate e.core closure (eval e ctx argument)
                 | _ -> raise (Ill_typed "too many constructor arguments"))
               type_ arguments)
      | Con constructor, (VPi _ | VDef _) -> (
          (* A constructor that is not fully applied: its parameters are those
             of the datatype the expected function type ends in. *)
          let info = constructor_of e constructor in
          let rec result level type_ =
            Core.tick e.core;
            match Core.force e.core type_ with
            | VPi (_, _, closure) ->
                result (level + 1)
                  (Core.instantiate e.core closure (VRigid (level, [])))
            | VDef (data, spine) when data = info.datatype ->
                Some (take info.parameters (arguments_of_spine spine))
            | path when Ids.mem e.session.higher_inductive info.datatype -> (
                match path_type e path with
                | Some (_, family, _, _) ->
                    result (level + 1)
                      (Core.apply e.core family (VRigid (level, [])))
                | None -> None)
            | _ -> None
          in
          match result ctx.level expected with
          | Some parameters ->
              let type_ =
                List.fold_left (instantiate_pi e)
                  (Core.global e.core constructor).type_value parameters
              in
              agree
                (List.fold_left
                   (fun type_ argument ->
                     match Core.force e.core type_ with
                     | VPi (_, domain, closure) ->
                         core_check e ctx argument domain;
                         Core.instantiate e.core closure (eval e ctx argument)
                     | _ -> raise (Ill_typed "too many constructor arguments"))
                   type_ arguments)
          | None ->
              raise
                (Ill_typed
                   (show_term e ctx term ^ " does not have the type "
                  ^ show e ctx expected)))
      | Con _, _ ->
          raise
            (Ill_typed
               (show_term e ctx term ^ " does not have the type "
              ^ show e ctx expected))
      | Meta _, _ -> ()
      | Def id, _ when id = Core.erased -> ()
      | _ -> agree (core_infer e ctx term))

let core_sort e ctx term =
  try infer_sort e ctx term
  with Unsolved_metavariable -> raise (Ill_typed "an unsolved metavariable")

let sort_is_known e ctx term =
  match infer_sort e ctx term with
  | _ -> true
  | exception Unsolved_metavariable -> false

let verify e ctx term expected =
  let depth = Core.depth e.core in
  try
    core_check e ctx term expected;
    true
  with Ill_typed _ | Internal _ | Unsolved_metavariable ->
    Core.restore_depth e.core depth;
    false
