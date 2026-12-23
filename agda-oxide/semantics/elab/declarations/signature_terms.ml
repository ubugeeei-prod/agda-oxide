(* Closed signatures, written in the order Agda writes them:

     implicit "a" level @@ explicit "A" (set (var 0)) @@ set (var 1)

   is [{a : Level} (A : Set a) → Set a]. Variables are de Bruijn indices. *)

let var index = Term.Var index

(* The variable of binder number [position], counted from the outside, as seen
   below [depth] binders. *)
let binder position depth = Term.Var (depth - position - 1)

let apply head arguments =
  List.fold_left (fun f x -> Term.App (f, x)) head arguments

let level = Term.Def Term.level_type
let zero = Term.Def Term.level_zero
let join left right = apply (Term.Def Term.level_max) [ left; right ]
let set level = Term.Sort (Term.Universe level)
let strict_set level = Term.Sort (Term.Strict level)
let set_zero = set zero

let implicit_binder name =
  { (Term.explicit name) with Term.visibility = Term.Implicit }

let irrelevant_binder name =
  { (Term.explicit name) with Term.irrelevant = true }

let explicit name domain codomain =
  Term.Pi (Term.explicit name, domain, codomain)

let implicit name domain codomain =
  Term.Pi (implicit_binder name, domain, codomain)

let arrow domain codomain = explicit "_" domain codomain
let constant body = Term.Lam (Term.explicit "_", body)

(* [{a b : Level} (A : Set a) (B : A → Set b) → Set (a ⊔ b)] *)
let sigma_type =
  implicit "a" level @@ implicit "b" level
  @@ explicit "A" (set (var 1))
  @@ explicit "B" (arrow (var 0) (set (var 2)))
  @@ set (join (var 3) (var 2))

(* [{a b : Level} {A : Set a} {B : A → Set b} (x : A) → B x → Σ A B] *)
let pair_constructor_type sigma =
  implicit "a" level @@ implicit "b" level
  @@ implicit "A" (set (var 1))
  @@ implicit "B" (arrow (var 0) (set (var 2)))
  @@ explicit "x" (var 1)
  @@ arrow (apply (var 1) [ var 0 ])
  @@ apply sigma [ var 5; var 4; var 3; var 2 ]

(* The proof that an irrelevant argument stands for, where a term needs one. *)
let erased proof = apply (Term.Def Term.erased) [ proof ]

(* The non-dependent product of two types in [Set]. *)
let product sigma first second =
  apply sigma [ zero; zero; first; constant second ]

let matches core value signature =
  Unify.convertible core 0 value (Eval.eval core [] signature)

let has_type core id signature =
  matches core (Term.global core id).Term.type_value signature
