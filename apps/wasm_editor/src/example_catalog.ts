// The examples menu in reading order. Each entry names a module in
// `examples/<id>/Example.agda`. The first entry is loaded on start and
// contains one deliberate mistake, so its diagnostic is visible. Every other
// module is checked by Ag2O natively and in the browser test, and by the
// pinned upstream Agda.

export type ExampleEntry = {
  id: string;
  title: string;
  description: string;
  /** The menu's two levels: a field and a topic within it. The blank module
      has neither and closes the list. */
  group?: string;
  section?: string;
};

type Entry = Pick<ExampleEntry, "id" | "title" | "description">;
type Group = { name: string; sections: readonly { name: string; entries: readonly Entry[] }[] };

const groups: readonly Group[] = [
  {
    name: "Data structures",
    sections: [
      {
        name: "Sequences",
        entries: [
          {
            id: "vectors",
            title: "Vectors and their lengths",
            description: "A list whose length is part of its type.",
          },
          {
            id: "vector_laws",
            title: "Map and zip on vectors",
            description:
              "Vectors as a functor, an applicative and a foldable structure, with every law proved.",
          },
          {
            id: "linked_lists",
            title: "Linked lists",
            description:
              "A list library: append, reverse, maps, folds, filters, splitting and membership, with their laws.",
          },
          {
            id: "arrays",
            title: "Arrays with safe indices",
            description:
              "Fin-indexed arrays with reads, writes, swaps and tabulation, and the laws that relate them.",
          },
          {
            id: "stacks_queues",
            title: "Stacks, queues and deques",
            description:
              "A stack, a two-list queue with a proved amortized bound, and a deque, each against a list model.",
          },
          {
            id: "tensors",
            title: "Shape-indexed tensors",
            description:
              "Tensors indexed by their shape, with entrywise laws, transposition, traces and reshaping both ways.",
          },
        ],
      },
      {
        name: "Trees",
        entries: [
          {
            id: "binary_trees",
            title: "Binary trees",
            description: "Folds, mirroring, traversals and the size–height bounds of binary trees.",
          },
          {
            id: "tries",
            title: "Binary tries",
            description:
              "A dictionary keyed by bit strings, with insertion, deletion and the full set of map laws.",
          },
        ],
      },
      {
        name: "Search structures",
        entries: [
          {
            id: "search_trees",
            title: "Binary search trees",
            description:
              "Search trees ordered by their type, with insertion and deletion proved correct.",
          },
          {
            id: "balanced_trees",
            title: "AVL trees",
            description:
              "Trees balanced and ordered by their type, with insertion and deletion proved against sorted lists.",
          },
          {
            id: "red_black_trees",
            title: "Red-black trees",
            description:
              "Okasaki insertion and Kahrs deletion, typed by colour, black height and key bounds, proved correct.",
          },
        ],
      },
      {
        name: "Machine numbers",
        entries: [
          {
            id: "words",
            title: "Machine words",
            description: "64-bit machine words and the naturals they encode.",
          },
        ],
      },
    ],
  },
  {
    name: "Algorithms",
    sections: [
      {
        name: "Sorting",
        entries: [
          {
            id: "sorting",
            title: "Insertion sort",
            description: "Sorting proved to return an ordered permutation of its input.",
          },
        ],
      },
      {
        name: "Searching",
        entries: [
          {
            id: "binary_search",
            title: "Binary search",
            description: "Halving search on a sorted array, proved sound and complete.",
          },
        ],
      },
      {
        name: "Divide and conquer",
        entries: [
          {
            id: "divide_and_conquer",
            title: "Exponentiation by squaring",
            description: "A divide-and-conquer power function equal to repeated multiplication.",
          },
        ],
      },
      {
        name: "Dynamic programming",
        entries: [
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
        ],
      },
      {
        name: "Greedy algorithms",
        entries: [
          {
            id: "greedy",
            title: "Greedy change-making",
            description:
              "The largest coin first, proved feasible and optimal for the coins 1, 2 and 5.",
          },
        ],
      },
      {
        name: "Backtracking",
        entries: [
          {
            id: "backtracking",
            title: "Backtracking subset sum",
            description:
              "A search that tries each element and backtracks, proved sound and complete.",
          },
        ],
      },
    ],
  },
  {
    name: "Logic and proof",
    sections: [
      {
        name: "Induction principles",
        entries: [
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
        name: "Equational reasoning",
        entries: [
          {
            id: "arithmetic",
            title: "Arithmetic by equational reasoning",
            description:
              "The commutative semiring and total order of the naturals, proved with reasoning chains.",
          },
        ],
      },
    ],
  },
  {
    name: "Mathematics",
    sections: [
      {
        name: "Algebra",
        entries: [
          {
            id: "algebra",
            title: "Monoids, semirings and rings",
            description:
              "Algebraic structures as records, their derived laws, and lists as the free monoid.",
          },
        ],
      },
      {
        name: "Group theory",
        entries: [
          {
            id: "group_theory",
            title: "Groups, subgroups and morphisms",
            description:
              "Group laws, subgroups and cosets, and homomorphisms with their kernels, on ℤ/4.",
          },
        ],
      },
      {
        name: "Linear algebra",
        entries: [
          {
            id: "linear_algebra",
            title: "Linear algebra",
            description:
              "Vectors over a commutative semiring, the dot product, and linear maps given by matrices.",
          },
          {
            id: "matrices",
            title: "Matrices over a semiring",
            description:
              "Matrix multiplication is associative, unital and distributive, and transposition reverses it.",
          },
        ],
      },
      {
        name: "Analysis",
        entries: [
          {
            id: "analysis",
            title: "Sequences, limits and sums",
            description:
              "Limits over the naturals, plateaus of bounded monotone sequences, and discrete calculus.",
          },
        ],
      },
      {
        name: "Topology",
        entries: [
          {
            id: "topology",
            title: "Topological spaces",
            description:
              "Open sets, continuity, closed sets, subspaces, products and the Sierpiński space.",
          },
        ],
      },
      {
        name: "Category theory",
        entries: [
          {
            id: "category_theory",
            title: "Categories and functors",
            description:
              "Categories, functors and natural transformations, the category of types, and Yoneda.",
          },
        ],
      },
      {
        name: "Game theory",
        entries: [
          {
            id: "game_theory",
            title: "Games and equilibria",
            description:
              "A solved subtraction game, the prisoner's dilemma, and the minimax theorem for game trees.",
          },
        ],
      },
    ],
  },
  {
    name: "Languages and automata",
    sections: [
      {
        name: "Regular languages",
        entries: [
          {
            id: "regular_expressions",
            title: "Regular expression derivatives",
            description:
              "Brzozowski's matcher, proved sound and complete for the language of an expression.",
          },
        ],
      },
      {
        name: "Context-free languages",
        entries: [
          {
            id: "pushdown_automata",
            title: "Pushdown and finite automata",
            description:
              "Deterministic pushdown and finite automata, with closure under intersection with regular languages.",
          },
        ],
      },
      {
        name: "Machines",
        entries: [
          {
            id: "turing_machines",
            title: "Turing machines",
            description:
              "A tape, a step function, and unary and binary incrementers proved correct for all inputs.",
          },
        ],
      },
      {
        name: "Cellular automata",
        entries: [
          {
            id: "cellular_automata",
            title: "Cellular automata",
            description:
              "Wolfram's numbering, the linearity and symmetry of rule 90, and conservation of cars under rule 184.",
          },
        ],
      },
    ],
  },
  {
    name: "Type theory and λ-calculus",
    sections: [
      {
        name: "λ-calculi",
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
        ],
      },
      {
        name: "Combinatory logic",
        entries: [
          {
            id: "combinators",
            title: "SKI combinators",
            description: "Combinatory logic, its reduction, and bracket abstraction.",
          },
        ],
      },
      {
        name: "Type systems",
        entries: [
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
        ],
      },
      {
        name: "Effects",
        entries: [
          {
            id: "monads",
            title: "Monads",
            description: "Maybe, List and State monads, with the monad laws proved.",
          },
        ],
      },
    ],
  },
  {
    name: "Semantics and compilers",
    sections: [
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
        ],
      },
      {
        name: "Compilers",
        entries: [
          {
            id: "compiler",
            title: "A verified compiler",
            description: "Arithmetic compiled to a stack machine, with a correctness proof.",
          },
        ],
      },
    ],
  },
  {
    name: "Cubical Agda and HoTT",
    sections: [
      {
        name: "Homotopy type theory",
        entries: [
          {
            id: "hott",
            title: "Homotopy type theory",
            description:
              "Path induction, the groupoid laws, h-levels and Hedberg's theorem for the naturals.",
          },
        ],
      },
      {
        name: "Cubical Agda",
        entries: [
          {
            id: "cubical",
            title: "Paths in Cubical Agda",
            description:
              "Paths as functions on the interval, with funExt, transport and a higher inductive interval.",
          },
        ],
      },
      {
        name: "Algebraic topology",
        entries: [
          {
            id: "algebraic_topology",
            title: "The circle and its loops",
            description:
              "The circle's universal cover, built with univalence, counts how often a loop winds.",
          },
        ],
      },
    ],
  },
  {
    name: "Cryptography",
    sections: [
      {
        name: "Ciphers and checksums",
        entries: [
          {
            id: "cryptography",
            title: "Ciphers and checksums",
            description:
              "Stream, Caesar, Feistel and CBC ciphers that invert, a parity check and a rolling hash.",
          },
        ],
      },
    ],
  },
];

export const catalog: readonly ExampleEntry[] = [
  ...groups.flatMap(({ name: group, sections }) =>
    sections.flatMap(({ name: section, entries }) =>
      entries.map((entry) => ({ ...entry, group, section })),
    ),
  ),
  { id: "blank", title: "Blank module", description: "Start with an empty Agda module." },
];
