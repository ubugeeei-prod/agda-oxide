# A cycle through a field of an eta record

[Record 0469](0469_strongly_rigid_index_occurrences.md) left one case open.
Agda eta-expands a variable of an eta record type before its cycle check,
so it accepts `eta : (b : Box) → b ≡ box (suc (unbox b)) → ⊥` with
`eta b ()`. `occurs_strongly_rigid` does not follow record constructors, so
agx leaves the equation undecided and rejects the clause. That is
incomplete, not unsound. This record states when following a record
constructor is sound.

Module `EtaCycles` of
[`indices.agda`](../../agda-oxide/semantics/elab/constraints/indices.agda) extends the
first-order terms of `Occurs` with projections. A projection reads one
field of a value. `RigidField x i t` says that `proj i (var x)` occurs in
t from the root through constructors alone. The module proves:

- `eta-cycle`: suppose field i of the record constructor is a constructor
  below which `proj i (var x)` occurs strongly rigidly. Then `x = con r ts`
  has no solution under any assignment and any meaning of the stuck heads.
  Eta would turn the equation into the field equation
  `proj i x = con c us`, a value equal to a proper part of itself.
- `eta-cycle?-sound`: the boolean check `eta-cycle?`, which scans the
  fields in order, answers `true` only when that condition holds. A unifier
  can report `Impossible` exactly on its `true` answers.
- `b = box (unbox b)` must stay open: eta makes it reflexive, every record
  value solves it, and the check answers `false`.
- `p = (suc (snd p) , zero)` mentions `snd p` below a constructor in the
  first field, yet `p = (1 , 0)` solves it. A check that counted a
  projection of another field would refute a satisfiable equation. This
  check answers `false`.

The check does not find a cycle that passes through several fields, such
as `p = (suc (snd p) , fst p)`. Finding it requires solving the field
equations one after another, as Agda does after eta expansion. The model
treats a record value as its constructor applied to its fields, which is
what eta-equality gives. It omits types, irrelevant fields, and
coinductive records, whose constructors Agda treats as weakly rigid. This
is a specification proof about the model, not a proof about `indices.ml`.
