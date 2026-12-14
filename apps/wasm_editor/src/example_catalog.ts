// The examples menu in reading order. Each entry names a module in
// `examples/<id>/Example.agda`. The first entry is loaded on start and
// contains one deliberate mistake, so its diagnostic is visible. Every other
// module is checked by Ag2O natively and in the browser test, and by the
// pinned upstream Agda.

export type ExampleEntry = {
  id: string;
  title: string;
  description: string;
  /** The menu section. The blank module has none and closes the list. */
  group?: string;
};

type Group = { name: string; entries: readonly Omit<ExampleEntry, "group">[] };

const groups: readonly Group[] = [
  {
    name: "Data structures",
    entries: [
      {
        id: "vectors",
        title: "Vectors and their lengths",
        description: "A list whose length is part of its type.",
      },
      {
        id: "vector_laws",
        title: "Map and zip on vectors",
        description: "Laws relating map, zipWith, replicate and lookup on length-indexed vectors.",
      },
      {
        id: "linked_lists",
        title: "Linked lists",
        description: "Append and reverse on lists, with their algebraic laws.",
      },
      {
        id: "arrays",
        title: "Arrays with safe indices",
        description:
          "Fixed-size arrays read and written through indices that cannot be out of bounds.",
      },
      {
        id: "tensors",
        title: "Shape-indexed tensors",
        description: "Nested vectors indexed by their shape, with transposition and reshaping.",
      },
      {
        id: "stacks_queues",
        title: "Stacks and queues",
        description: "A stack and a two-list queue, each proved to agree with a list model.",
      },
      {
        id: "tries",
        title: "Binary tries",
        description: "A dictionary keyed by bit strings, with lookup and insert proved correct.",
      },
      {
        id: "binary_trees",
        title: "Binary trees",
        description: "Mirroring, size, and in-order traversal of labelled binary trees.",
      },
      {
        id: "search_trees",
        title: "Binary search trees",
        description: "Search trees whose ordering invariant is part of their type.",
      },
      {
        id: "balanced_trees",
        title: "AVL trees",
        description: "Height-balanced trees indexed by their height, with insertion.",
      },
      {
        id: "red_black_trees",
        title: "Red-black trees",
        description: "Okasaki's insertion, typed by root colour and black height.",
      },
      {
        id: "words",
        title: "Machine words",
        description: "64-bit machine words and the naturals they encode.",
      },
    ],
  },
  {
    name: "Algorithms",
    entries: [
      {
        id: "sorting",
        title: "Insertion sort",
        description: "Sorting proved to return an ordered permutation of its input.",
      },
      {
        id: "binary_search",
        title: "Binary search",
        description: "Halving search on a sorted array, proved sound and complete.",
      },
      {
        id: "divide_and_conquer",
        title: "Exponentiation by squaring",
        description: "A divide-and-conquer power function equal to repeated multiplication.",
      },
      {
        id: "dynamic_programming",
        title: "Dynamic programming",
        description:
          "Bottom-up tables for Fibonacci and binomial numbers, equal to their recurrences.",
      },
      {
        id: "longest_increasing_subsequence",
        title: "Longest increasing subsequence",
        description:
          "A dynamic program over suffixes, proved to return a strictly increasing subsequence.",
      },
      {
        id: "greedy",
        title: "Greedy change-making",
        description:
          "The largest coin first, proved feasible and optimal for the coins 1, 2 and 5.",
      },
      {
        id: "backtracking",
        title: "Backtracking subset sum",
        description: "A search that tries each element and backtracks, proved sound and complete.",
      },
      {
        id: "cryptography",
        title: "Ciphers and checksums",
        description:
          "A stream cipher, the one-time pad, Feistel networks and a parity checksum, proved correct.",
      },
    ],
  },
  {
    name: "Induction and proof",
    entries: [
      {
        id: "arithmetic",
        title: "Arithmetic by induction",
        description: "Laws of addition, proved by induction on the naturals.",
      },
      {
        id: "mathematical_induction",
        title: "Mathematical induction",
        description: "The induction principle of the naturals, with sums and strong induction.",
      },
      {
        id: "structural_induction",
        title: "Structural induction",
        description: "Induction on lists and trees, following their constructors.",
      },
      {
        id: "well_founded_induction",
        title: "Well-founded induction",
        description:
          "Accessibility, the well-foundedness of < on the naturals, and division by repeated subtraction.",
      },
    ],
  },
  {
    name: "Mathematics",
    entries: [
      {
        id: "algebra",
        title: "Monoids",
        description: "Monoids, their homomorphisms, and lists as the free monoid.",
      },
      {
        id: "group_theory",
        title: "Group theory",
        description: "Theorems that hold in every group, applied to the integers modulo 3.",
      },
      {
        id: "linear_algebra",
        title: "Linear algebra",
        description: "Vectors and matrices over the naturals, with linearity of the product.",
      },
      {
        id: "matrices",
        title: "Matrices over a semiring",
        description: "Transposition as an involution and matrix multiplication over a semiring.",
      },
      {
        id: "analysis",
        title: "Limits and differences",
        description: "Limits of sequences in the ε–N style and the fundamental theorem of sums.",
      },
      {
        id: "topology",
        title: "Topological spaces",
        description: "Open sets, continuous maps, and the Sierpiński space.",
      },
      {
        id: "category_theory",
        title: "Categories and functors",
        description: "Categories, the category of types, and functors with their laws.",
      },
      {
        id: "game_theory",
        title: "Games and equilibria",
        description:
          "A winning strategy for a subtraction game and the Nash equilibrium of the prisoner's dilemma.",
      },
    ],
  },
  {
    name: "Automata and languages",
    entries: [
      {
        id: "regular_expressions",
        title: "Regular expression derivatives",
        description: "Brzozowski's matcher, proved sound against the language of an expression.",
      },
      {
        id: "pushdown_automata",
        title: "A pushdown automaton",
        description: "A bracket-matching automaton, proved correct against a grammar.",
      },
      {
        id: "cellular_automata",
        title: "Cellular automata",
        description: "Elementary cellular automata and the linearity of rule 90.",
      },
      {
        id: "turing_machines",
        title: "Turing machines",
        description: "A tape, a step function, and an incrementer proved correct for all inputs.",
      },
    ],
  },
  {
    name: "Type theory and λ-calculus",
    entries: [
      {
        id: "lambda_calculus",
        title: "Untyped λ-calculus",
        description:
          "De Bruijn terms with substitution, β-reduction and a normaliser that records its steps.",
      },
      {
        id: "typed_lambda_calculus",
        title: "Simply typed λ-calculus",
        description: "Intrinsically typed terms with substitution and a total evaluator.",
      },
      {
        id: "combinators",
        title: "SKI combinators",
        description: "Combinatory logic, its reduction, and bracket abstraction.",
      },
      {
        id: "type_theory",
        title: "A type checker",
        description: "Type inference for a small language, proved sound and complete.",
      },
      {
        id: "hindley_milner",
        title: "Hindley–Milner inference",
        description: "Unification and let-polymorphic type inference for a small λ-calculus.",
      },
      {
        id: "monads",
        title: "Monads",
        description: "Maybe, List and State monads, with the monad laws proved.",
      },
    ],
  },
  {
    name: "Semantics",
    entries: [
      {
        id: "evaluator",
        title: "A typed evaluator",
        description: "Typed terms evaluated to the values their types promise.",
      },
      {
        id: "denotational_semantics",
        title: "Denotational semantics",
        description: "A small imperative language whose evaluation agrees with its denotation.",
      },
      {
        id: "compiler",
        title: "A verified compiler",
        description: "Arithmetic compiled to a stack machine, with a correctness proof.",
      },
    ],
  },
  {
    name: "Cubical Agda and HoTT",
    entries: [
      {
        id: "hott",
        title: "Homotopy type theory",
        description:
          "Path induction, the groupoid laws, h-levels and Hedberg's theorem for the naturals.",
      },
      {
        id: "cubical",
        title: "Paths in Cubical Agda",
        description:
          "Paths as functions on the interval, with funExt, transport and a higher inductive interval.",
      },
      {
        id: "algebraic_topology",
        title: "The circle and its loops",
        description:
          "The circle's universal cover, built with univalence, counts how often a loop winds.",
      },
    ],
  },
];

export const catalog: readonly ExampleEntry[] = [
  ...groups.flatMap(({ name, entries }) => entries.map((entry) => ({ ...entry, group: name }))),
  { id: "blank", title: "Blank module", description: "Start with an empty Agda module." },
];
