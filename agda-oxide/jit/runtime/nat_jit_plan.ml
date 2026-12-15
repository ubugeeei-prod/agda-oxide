(* An assignment is emitted exactly once per arithmetic or split node.
   Helpers refer to their argument registers, so neither duplication nor
   discarding an argument changes its admission or overflow checks. *)
type operand = Input | Literal of int | Register of int

(* Difference, Index_sum and Bounded_product are internal operations that fit
   on the selected path. Capped_product computes an internal distance
   for repeated natural subtraction, capped at the backend's limit. Source
   arithmetic always uses Minus and Times. Quotient and Remainder divide by
   the successor of their right operand, a natural. *)
type arithmetic =
  | Plus
  | Minus
  | Difference
  | Index_sum
  | Times
  | Bounded_product
  | Capped_product
  | Bit_and
  | Quotient
  | Remainder
  | Equal
  | Less

type instruction =
  | Binary of { dst : int; op : arithmetic; left : operand; right : operand }
  | Repeat of { dst : int; base : int; args : operand array }
  | Split of { dst : int; test : operand; zero : block; successor : block }
  (* A cell in the arena (decision 1338): a header word 2o + 1 for the
     constructor's ordinal o, then one word per field. [dst] receives the
     cell's byte offset. *)
  | Allocate of { dst : int; tag : int; fields : operand array }
  (* Word [index] of a cell, the header at 0 and the fields after it. *)
  | Load of { dst : int; cell : operand; index : int }

and block = { steps : instruction array; output : operand }

type code =
  | Straight of block
  | Loop of {
      setup : block;
      base : int;
      initial : operand array;
      body : code;
      resume : (int * code) option;
    }

(* [heap] is set when the code allocates or loads, so only such a plan
   takes an arena. *)
type t = { slots : int; code : code; heap : bool }

let reentries = 4096
