// Generated from examples/index.md by src/example_index.ts. Do not edit.

import type { Label } from "../example_labels";

export const fieldNames: Readonly<Record<string, string>> = {
  "foundations": "Foundations",
  "data_structures": "Data structures",
  "algorithms": "Algorithms",
  "logic_and_proof": "Logic and proof",
  "mathematics": "Mathematics",
  "languages_and_automata": "Languages and automata",
  "type_theory_and_lambda_calculus": "Type theory and λ-calculus",
  "semantics_and_compilers": "Semantics and compilers",
  "cubical_and_hott": "Cubical Agda and HoTT",
  "cryptography": "Cryptography",
  "effects_and_io": "Effects and I/O",
  "concurrency_and_resources": "Concurrency and resources",
  "machine_learning": "Machine learning",
  "solvers_and_optimization": "Solvers and optimization"
};

export const exampleLabels: Readonly<Record<string, Label>> = {
  "vectors": {
    "topic": "Agda basics",
    "title": "Vectors and their lengths",
    "description": "A list whose length is part of its type."
  },
  "words": {
    "topic": "Agda basics",
    "title": "Machine words",
    "description": "64-bit machine words and the naturals they encode."
  },
  "datatypes_and_functions": {
    "topic": "Step by step",
    "title": "Lesson 1: data types and functions",
    "description": "Declare data types and define functions on them by pattern matching and recursion."
  },
  "implicit_arguments_and_vectors": {
    "topic": "Step by step",
    "title": "Lesson 2: implicit arguments and vectors",
    "description": "Pass types implicitly, and let a vector's type carry its length."
  },
  "equality_and_induction": {
    "topic": "Step by step",
    "title": "Lesson 3: equality and induction",
    "description": "Prove equations by computation, congruence and induction."
  },
  "records_and_modules": {
    "topic": "Step by step",
    "title": "Lesson 4: records and modules",
    "description": "Group fields in records, and write modules that take parameters."
  },
  "abstraction_and_rewriting": {
    "topic": "Step by step",
    "title": "Lesson 5: with and rewrite",
    "description": "Match on intermediate values with with, and change goals with rewrite."
  },
  "mixfix_operators": {
    "topic": "Step by step",
    "title": "Lesson 6: mixfix operators",
    "description": "Declare prefix, infix, postfix and mixfix operators with precedence and associativity."
  },
  "universes_and_sigma": {
    "topic": "Step by step",
    "title": "Lesson 7: universes and dependent pairs",
    "description": "Universe levels, type families computed by recursion, and Σ types as existence."
  },
  "vector_laws": {
    "topic": "Sequences",
    "title": "Map and zip on vectors",
    "description": "Vectors as a functor, an applicative and a foldable structure, with every law proved."
  },
  "linked_lists": {
    "topic": "Sequences",
    "title": "Linked lists",
    "description": "A list library: append, reverse, maps, folds, filters, splitting and membership, with their laws."
  },
  "list_zippers": {
    "topic": "Sequences",
    "title": "List zippers",
    "description": "Move a cursor between list elements and prove that a step preserves the list and can be undone."
  },
  "arrays": {
    "topic": "Sequences",
    "title": "Arrays with safe indices",
    "description": "Fin-indexed arrays with reads, writes, swaps and tabulation, and the laws that relate them."
  },
  "stacks_queues": {
    "topic": "Sequences",
    "title": "Stacks, queues and deques",
    "description": "A stack, a two-list queue with a proved amortized bound, and a deque, each against a list model."
  },
  "tensors": {
    "topic": "Sequences",
    "title": "Shape-indexed tensors",
    "description": "Tensors indexed by their shape, with entrywise laws, transposition, traces and reshaping both ways."
  },
  "binary_trees": {
    "topic": "Trees",
    "title": "Binary trees",
    "description": "Folds, mirroring, traversals and the size–height bounds of binary trees."
  },
  "tries": {
    "topic": "Trees",
    "title": "Binary tries",
    "description": "A dictionary keyed by bit strings, with insertion, deletion and the full set of map laws."
  },
  "search_trees": {
    "topic": "Search structures",
    "title": "Binary search trees",
    "description": "Search trees ordered by their type, with insertion and deletion proved correct."
  },
  "balanced_trees": {
    "topic": "Search structures",
    "title": "AVL trees",
    "description": "Trees balanced and ordered by their type, with insertion and deletion proved against sorted lists."
  },
  "red_black_trees": {
    "topic": "Search structures",
    "title": "Red-black trees",
    "description": "Okasaki insertion and Kahrs deletion, typed by colour, black height and key bounds, proved correct."
  },
  "b_trees": {
    "topic": "Search structures",
    "title": "B-trees of order 3",
    "description": "2-3 trees balanced and ordered by their types, with insertion and search proved against a sorted list."
  },
  "hash_maps": {
    "topic": "Search structures",
    "title": "Hash maps with chaining",
    "description": "Buckets chosen by any hash function, proved to answer lookups like an association list."
  },
  "priority_queues": {
    "topic": "Priority queues",
    "title": "Leftist heaps",
    "description": "A mergeable priority queue proved heap-ordered and count-preserving, with heapsort proved correct."
  },
  "union_find": {
    "topic": "Disjoint sets",
    "title": "Union–find",
    "description": "Quick-find classes proved to be exactly the connected components of an edge list."
  },
  "multi_precision_arithmetic": {
    "topic": "Machine numbers",
    "title": "Multi-precision arithmetic",
    "description": "Limb lists in any base with carrying addition, schoolbook multiplication and short division, proved against the naturals."
  },
  "sorting": {
    "topic": "Sorting",
    "title": "Sorting algorithms",
    "description": "Insertion sort, merge sort and quicksort, each proved to return the unique sorted permutation of its input."
  },
  "binary_search": {
    "topic": "Searching",
    "title": "Binary search",
    "description": "Exact search and the insertion point on a sorted array, with complete specifications."
  },
  "quickselect": {
    "topic": "Searching",
    "title": "Quickselect",
    "description": "Partition-based selection proved to return an element of exactly the requested rank."
  },
  "string_matching": {
    "topic": "String matching",
    "title": "Knuth–Morris–Pratt matching",
    "description": "A one-pass matcher whose every report carries its occurrence, compared with a naive search proved complete."
  },
  "divide_and_conquer": {
    "topic": "Divide and conquer",
    "title": "Divide and conquer",
    "description": "Exponentiation by squaring and even–odd polynomial evaluation, each equal to its naive specification."
  },
  "prefix_sums": {
    "topic": "Sequence algorithms",
    "title": "Prefix sums in batches",
    "description": "Compute running totals and prove that carrying the last total across a batch boundary preserves every result."
  },
  "dynamic_programming": {
    "topic": "Dynamic programming",
    "title": "Dynamic programming",
    "description": "Fibonacci, Pascal's triangle and longest common subsequence, each table proved equal to its recurrence."
  },
  "longest_increasing_subsequence": {
    "topic": "Dynamic programming",
    "title": "Longest increasing subsequence",
    "description": "A quadratic dynamic program, proved to return an increasing subsequence of optimal length."
  },
  "knapsack": {
    "topic": "Dynamic programming",
    "title": "The 0/1 knapsack problem",
    "description": "A bottom-up table for the 0/1 knapsack, proved optimal against every choice of items."
  },
  "subset_sum": {
    "topic": "Dynamic programming",
    "title": "Subset sum by dynamic programming",
    "description": "A table of reachable sums, proved sound and complete, that decides subset sum."
  },
  "coin_change": {
    "topic": "Dynamic programming",
    "title": "Making change with fewest coins",
    "description": "A table of least coin counts, proved optimal for every coin system, compared with the greedy method."
  },
  "edit_distance": {
    "topic": "Dynamic programming",
    "title": "Levenshtein distance",
    "description": "The Wagner–Fischer table, proved equal to the recurrence, with identity and symmetry of the distance."
  },
  "greedy": {
    "topic": "Greedy algorithms",
    "title": "Greedy algorithms",
    "description": "Change-making for coins 1, 2 and 5 and interval scheduling, each proved feasible and optimal."
  },
  "backtracking": {
    "topic": "Backtracking",
    "title": "Backtracking search",
    "description": "Subset sum and the n-queens puzzle, each search proved sound and complete."
  },
  "graph_search": {
    "topic": "Graph algorithms",
    "title": "Breadth-first and depth-first search",
    "description": "One worklist search with a queue or a stack, proved to visit exactly the reachable vertices."
  },
  "shortest_paths": {
    "topic": "Graph algorithms",
    "title": "Shortest paths by Bellman–Ford",
    "description": "Edge relaxation whose estimates carry their paths, proved no worse than any path of at most k edges after k rounds."
  },
  "minimum_spanning_tree": {
    "topic": "Graph algorithms",
    "title": "Kruskal's minimum spanning forest",
    "description": "Union–find over sorted edges, proved to give a spanning forest that meets the path optimality condition."
  },
  "maximum_flow": {
    "topic": "Graph algorithms",
    "title": "Maximum flow by Edmonds–Karp",
    "description": "Augmenting paths proved to keep capacities and conservation, with a matching minimum cut computed."
  },
  "mathematical_induction": {
    "topic": "Induction principles",
    "title": "Mathematical induction",
    "description": "The induction principle of the naturals, with sums, divisibility, Bernoulli's inequality, strong induction and well-ordering."
  },
  "structural_induction": {
    "topic": "Induction principles",
    "title": "Structural induction",
    "description": "Induction that follows the constructors of lists, binary trees, rose trees and expression trees."
  },
  "well_founded_induction": {
    "topic": "Induction principles",
    "title": "Well-founded induction",
    "description": "Accessibility for any relation, lexicographic orders, and Euclid's algorithm and Ackermann's function by well-founded recursion."
  },
  "decidable_logic": {
    "topic": "Constructive logic",
    "title": "Deciding propositions",
    "description": "Decide a formula and return a proof or refutation of exactly the proposition it denotes."
  },
  "arithmetic": {
    "topic": "Equational reasoning",
    "title": "Arithmetic by equational reasoning",
    "description": "The commutative semiring and total order of the naturals, proved with reasoning chains."
  },
  "algebra": {
    "topic": "Algebra",
    "title": "Monoids, semirings and rings",
    "description": "Algebraic structures as records, their derived laws, and lists as the free monoid."
  },
  "group_theory": {
    "topic": "Group theory",
    "title": "Groups, subgroups and morphisms",
    "description": "Group laws, subgroups and cosets, and homomorphisms with their kernels, on ℤ/4."
  },
  "linear_algebra": {
    "topic": "Linear algebra",
    "title": "Linear algebra",
    "description": "Vectors over a commutative semiring, the dot product, and linear maps given by matrices."
  },
  "matrices": {
    "topic": "Linear algebra",
    "title": "Matrices over a semiring",
    "description": "Matrix multiplication is associative, unital and distributive, and transposition reverses it."
  },
  "analysis": {
    "topic": "Analysis",
    "title": "Sequences, limits and sums",
    "description": "Limits over the naturals, plateaus of bounded monotone sequences, and discrete calculus."
  },
  "topology": {
    "topic": "Topology",
    "title": "Topological spaces",
    "description": "Open sets, continuity, closed sets, subspaces, products and the Sierpiński space."
  },
  "category_theory": {
    "topic": "Category theory",
    "title": "Categories and functors",
    "description": "Categories, functors and natural transformations, the category of types, and Yoneda."
  },
  "yoneda_lemma": {
    "topic": "Category theory",
    "title": "The Yoneda lemma",
    "description": "Natural transformations from a representable functor correspond to elements, with both round trips and naturality proved."
  },
  "kan_extensions": {
    "topic": "Category theory",
    "title": "Kan extensions",
    "description": "Right Kan extensions as ends and left ones as coends, with their universal properties proved."
  },
  "game_theory": {
    "topic": "Game theory",
    "title": "Games and equilibria",
    "description": "A solved subtraction game, the prisoner's dilemma, and the minimax theorem for game trees."
  },
  "gcd_bezout": {
    "topic": "Number theory",
    "title": "Euclid's algorithm and Bézout",
    "description": "Subtractive Euclid returns the greatest common divisor with Bézout coefficients, proved for all inputs."
  },
  "infinitude_of_primes": {
    "topic": "Number theory",
    "title": "Infinitely many primes",
    "description": "For every n a prime above n, the least divisor of n! + 1, so no prime is the largest."
  },
  "prime_factorization": {
    "topic": "Number theory",
    "title": "Prime factorisation",
    "description": "Every n ≥ 1 is a product of primes, unique up to order: the fundamental theorem of arithmetic."
  },
  "primality_testing": {
    "topic": "Number theory",
    "title": "Primality by trial division",
    "description": "Trial division up to the square root, proved to accept exactly the primes."
  },
  "fermat_little_theorem": {
    "topic": "Number theory",
    "title": "Fermat's little theorem",
    "description": "The congruence a^p ≡ a (mod p) for every a, decided for the primes up to 13."
  },
  "pigeonhole": {
    "topic": "Combinatorics",
    "title": "The pigeonhole principle",
    "description": "Any map from n + 1 pigeons to n holes sends two different pigeons to the same hole."
  },
  "cantor_diagonal": {
    "topic": "Set theory",
    "title": "Cantor's diagonal argument",
    "description": "No surjection from a type to its predicates, via Lawvere's fixed-point theorem."
  },
  "knaster_tarski": {
    "topic": "Order theory",
    "title": "The Knaster–Tarski theorem",
    "description": "Least fixed points of monotone maps on finite lattices and on predicate lattices."
  },
  "regular_expressions": {
    "topic": "Regular languages",
    "title": "Regular expression derivatives",
    "description": "Brzozowski's matcher, proved sound and complete for the language of an expression."
  },
  "pushdown_automata": {
    "topic": "Context-free languages",
    "title": "Pushdown and finite automata",
    "description": "Deterministic pushdown and finite automata, with closure under intersection with regular languages."
  },
  "turing_machines": {
    "topic": "Machines",
    "title": "Turing machines",
    "description": "A tape, a step function, and unary and binary incrementers proved correct for all inputs."
  },
  "virtual_machine": {
    "topic": "Machines",
    "title": "A register machine",
    "description": "A four-register machine whose step function matches its step relation, with a multiplication program verified for all inputs."
  },
  "cellular_automata": {
    "topic": "Cellular automata",
    "title": "Cellular automata",
    "description": "Wolfram's numbering, the linearity and symmetry of rule 90, and conservation of cars under rule 184."
  },
  "parser_combinators": {
    "topic": "Parsing",
    "title": "Parser combinators",
    "description": "Applicative parser combinators with ordered choice, proved to read back every printed expression."
  },
  "monadic_parser_combinators": {
    "topic": "Parsing",
    "title": "Monadic parser combinators",
    "description": "A parser monad with proved laws, used to read length-prefixed netstrings back exactly."
  },
  "json_parser": {
    "topic": "Parsing",
    "title": "A verified JSON parser",
    "description": "A JSON parser and printer proved inverse, so the parser accepts exactly the printed texts."
  },
  "lambda_calculus": {
    "topic": "λ-calculi",
    "title": "Untyped λ-calculus",
    "description": "De Bruijn terms, the substitution lemma, and the Church–Rosser theorem."
  },
  "typed_lambda_calculus": {
    "topic": "λ-calculi",
    "title": "Simply typed λ-calculus",
    "description": "Intrinsically typed terms, normalised by evaluation and proved adequate."
  },
  "combinators": {
    "topic": "Combinatory logic",
    "title": "SKI combinators",
    "description": "Bracket abstraction, the translation from λ-terms, and the Church–Rosser theorem for combinatory logic."
  },
  "type_theory": {
    "topic": "Type systems",
    "title": "A type checker with type safety",
    "description": "Type inference for an annotated λ-calculus with products and sums, and proofs of type safety."
  },
  "hindley_milner": {
    "topic": "Type systems",
    "title": "Hindley–Milner inference",
    "description": "First-order unification proved most general, and sound let-polymorphic inference."
  },
  "monads": {
    "topic": "Effects",
    "title": "Monads and transformers",
    "description": "Monads with their laws, transformers, and a small interpreter."
  },
  "evaluator": {
    "topic": "Semantics",
    "title": "A typed evaluator",
    "description": "Typed terms evaluated to the values their types promise."
  },
  "denotational_semantics": {
    "topic": "Semantics",
    "title": "Three semantics that agree",
    "description": "A small imperative language whose denotation, big-step and small-step semantics are proved to agree."
  },
  "compiler": {
    "topic": "Compilers",
    "title": "A verified optimising compiler",
    "description": "A typed language with let and conditionals, compiled to a typed stack machine and optimised, with both passes proved correct."
  },
  "c_compiler": {
    "topic": "Compilers",
    "title": "A verified C compiler",
    "description": "A C subset with assignment, if and while, compiled to a jump-based stack machine, with every terminating run proved preserved."
  },
  "js_interpreter": {
    "topic": "Interpreters",
    "title": "A JavaScript interpreter",
    "description": "A JavaScript subset with heap objects and closures, whose interpreter is proved stable under more fuel and never to shrink the heap."
  },
  "hott": {
    "topic": "Homotopy type theory",
    "title": "Homotopy type theory",
    "description": "Book HoTT without K: groupoid laws, transport, paths in pairs, equivalences, h-levels and Hedberg's theorem."
  },
  "cubical": {
    "topic": "Cubical Agda",
    "title": "Paths in Cubical Agda",
    "description": "Paths as functions on the interval: funExt, path induction, the groupoid laws, univalence and higher inductive types."
  },
  "algebraic_topology": {
    "topic": "Algebraic topology",
    "title": "The fundamental group of S¹",
    "description": "The loops of the circle are the integers, proved by encode–decode, and the torus is the product of two circles."
  },
  "cryptography": {
    "topic": "Ciphers and checksums",
    "title": "Ciphers and checksums",
    "description": "Stream, Caesar, Feistel and CBC ciphers that invert, a parity check and a rolling hash."
  },
  "file_operations": {
    "topic": "I/O models",
    "title": "File operations as effects",
    "description": "A free monad of file commands with a pure handler over a file system and descriptor table, proved to read back what it writes."
  },
  "stdio_operations": {
    "topic": "I/O models",
    "title": "Standard input and output",
    "description": "Programs that read and write lines, run by a pure handler over an input stream, with cat, interact and wc proved correct."
  },
  "network_operations": {
    "topic": "I/O models",
    "title": "Sockets and a key–value protocol",
    "description": "Clients connect, send and receive over a modelled network of key–value servers, with remote calls and pipelining proved correct."
  },
  "process_operations": {
    "topic": "I/O models",
    "title": "Processes: spawn, wait and pipes",
    "description": "Child processes as pure program images in a process table, with spawn, wait, kill and shell pipelines proved correct."
  },
  "atomic_registers": {
    "topic": "Atomic operations",
    "title": "Atomic registers and compare-and-swap",
    "description": "Threads interleave atomic reads, writes and CAS on a shared register, and a CAS counter never loses an increment on any schedule."
  },
  "permission_calculus": {
    "topic": "Permissions",
    "title": "Fractional permissions and the frame rule",
    "description": "Heap cells owned in fractions, with split and join laws, soundness, the frame rule, and commuting of separately owned commands."
  },
  "linear_regression": {
    "topic": "Regression",
    "title": "Least-squares linear regression",
    "description": "A closed-form line fit whose coefficients satisfy the normal equations for every data set."
  },
  "logistic_regression": {
    "topic": "Classification",
    "title": "Logistic regression",
    "description": "A sigmoid classifier trained by gradient descent, with the exact effect of one step on a score proved."
  },
  "random_forest": {
    "topic": "Classification",
    "title": "Decision trees and random forests",
    "description": "Decision trees with a proved path semantics, stumps chosen optimally, and a forest's majority vote."
  },
  "support_vector_machine": {
    "topic": "Classification",
    "title": "Linear support vector machines",
    "description": "A linear separator with every margin at least 1, zero and minimal hinge loss, and the dual form proved equal to the primal."
  },
  "k_nearest_neighbours": {
    "topic": "Classification",
    "title": "k-nearest neighbours",
    "description": "Neighbours chosen by sorting on distance, proved closest, with the answer proved to have the most votes."
  },
  "neural_networks": {
    "topic": "Neural networks",
    "title": "Neural networks and backpropagation",
    "description": "Dimension-typed layers, the chain rule and backpropagation for linear layers, and a ReLU network that computes exclusive or."
  },
  "transformer": {
    "topic": "Neural networks",
    "title": "Transformer blocks",
    "description": "A dimension-typed attention block, proved equivariant under permutations of its tokens."
  },
  "sat_solver": {
    "topic": "Satisfiability",
    "title": "A DPLL SAT solver",
    "description": "DPLL with unit propagation, whose satisfiable and unsatisfiable answers carry their proofs."
  },
  "smt_solver": {
    "topic": "Satisfiability",
    "title": "An SMT solver for equality",
    "description": "Congruence closure for uninterpreted functions inside a DPLL(T) loop with blocking clauses, with both answers proved."
  },
  "linear_programming": {
    "topic": "Optimization",
    "title": "Linear programming with certificates",
    "description": "A simplex method whose answer is accepted only by a checker proved sound by weak duality."
  },
  "assignment_problem": {
    "topic": "Optimization",
    "title": "The assignment problem",
    "description": "The cheapest assignment of workers to jobs, found by enumerating permutations and proved optimal."
  },
  "blank": {
    "title": "Blank module",
    "description": "Start with an empty Agda module."
  }
};
