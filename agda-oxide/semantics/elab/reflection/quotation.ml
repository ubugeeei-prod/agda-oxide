(* The quotation of checked terms as values of Agda's reflected syntax.
   [quote_term] is Agda's [quoteTerm]; the [reflect_*] functions answer the
   type-checking monad, which also needs to know what has no syntax. *)

(* The reflected constructors and the scope of a quotation. *)
include Quotation_kit

(* Variables, and the written form of core terms. *)
include Quotation_variables
include Written_terms
include Eta_contraction
include Solved_terms

(* The written form of a goal's type. *)
include Goal_domains

(* Whole terms, and the operands and normal forms of the monad. *)
include Term_quotation
include Tc_quotation
include Tc_operands
