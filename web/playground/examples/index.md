# Playground examples

The examples menu of the playground, in order. Each second-level heading names a field and each third-level heading a topic; each item links to an example module and describes it. The fields' directories number them; within a field, the examples are numbered in the order listed here. The Interactive proving modules have holes to fill: they live with the editors' examples in `agda-oxide/editors/examples/`, whose suite checks every hole, and the menu lists them as the field 15_interactive_proving.

## Foundations

### Agda basics

- [Vectors and their lengths](01_foundations/vectors.agda): A list whose length is part of its type.
- [Machine words](01_foundations/words.agda): 64-bit machine words and the naturals they encode.

### Step by step

- [Lesson 1: data types and functions](01_foundations/datatypes_and_functions.agda): Declare data types and define functions on them by pattern matching and recursion.
- [Lesson 2: implicit arguments and vectors](01_foundations/implicit_arguments_and_vectors.agda): Pass types implicitly, and let a vector's type carry its length.
- [Lesson 3: equality and induction](01_foundations/equality_and_induction.agda): Prove equations by computation, congruence and induction.
- [Lesson 4: records and modules](01_foundations/records_and_modules.agda): Group fields in records, and write modules that take parameters.
- [Lesson 5: with and rewrite](01_foundations/abstraction_and_rewriting.agda): Match on intermediate values with with, and change goals with rewrite.
- [Lesson 6: mixfix operators](01_foundations/mixfix_operators.agda): Declare prefix, infix, postfix and mixfix operators with precedence and associativity.
- [Lesson 7: universes and dependent pairs](01_foundations/universes_and_sigma.agda): Universe levels, type families computed by recursion, and Σ types as existence.
- [Lesson 8: typed formatting](01_foundations/typed_formatting.agda): Parse a format string that determines the types and number of arguments, and prove that rendering agrees with joining its parts.
- [Lesson 9: instance arguments](01_foundations/recursive_instances.agda): Let Agda choose an operation and its proof, then reuse both for nested lists.

## Data structures

### Sequences

- [Map and zip on vectors](02_data_structures/vector_laws.agda): Vectors as a functor, an applicative and a foldable structure, with every law proved.
- [Linked lists](02_data_structures/linked_lists.agda): A list library: append, reverse, maps, folds, filters, splitting and membership, with their laws.
- [List zippers](02_data_structures/list_zippers.agda): Move a cursor between list elements and prove that a step preserves the list and can be undone.
- [Arrays with safe indices](02_data_structures/arrays.agda): Fin-indexed arrays with reads, writes, swaps and tabulation, and the laws that relate them.
- [Stacks, queues and deques](02_data_structures/stacks_queues.agda): A stack, a two-list queue with a proved amortized bound, and a deque, each against a list model.
- [Shape-indexed tensors](02_data_structures/tensors.agda): Tensors indexed by their shape, with entrywise laws, transposition, traces and reshaping both ways.

### Trees

- [Binary trees](02_data_structures/binary_trees.agda): Folds, mirroring, traversals and the size–height bounds of binary trees.
- [Binary tries](02_data_structures/tries.agda): A dictionary keyed by bit strings, with insertion, deletion and the full set of map laws.

### Search structures

- [Binary search trees](02_data_structures/search_trees.agda): Search trees ordered by their type, with insertion and deletion proved correct.
- [AVL trees](02_data_structures/balanced_trees.agda): Trees balanced and ordered by their type, with insertion and deletion proved against sorted lists.
- [Red-black trees](02_data_structures/red_black_trees.agda): Okasaki insertion and Kahrs deletion, typed by colour, black height and key bounds, proved correct.
- [B-trees of order 3](02_data_structures/b_trees.agda): 2-3 trees balanced and ordered by their types, with insertion and search proved against a sorted list.
- [Hash maps with chaining](02_data_structures/hash_maps.agda): Buckets chosen by any hash function, proved to answer lookups like an association list.

### Priority queues

- [Leftist heaps](02_data_structures/priority_queues.agda): A mergeable priority queue proved heap-ordered and count-preserving, with heapsort proved correct.

### Disjoint sets

- [Union–find](02_data_structures/union_find.agda): Quick-find classes proved to be exactly the connected components of an edge list.

### Machine numbers

- [Multi-precision arithmetic](02_data_structures/multi_precision_arithmetic.agda): Limb lists in any base with carrying addition, schoolbook multiplication and short division, proved against the naturals.

### Search proofs

- [Search in red-black trees](02_data_structures/red_black_search.agda): Use key bounds to prove that search finds exactly the keys with a path through the tree.

## Algorithms

### Sorting

- [Sorting algorithms](03_algorithms/sorting.agda): Insertion sort, merge sort and quicksort, each proved to return the unique sorted permutation of its input.

### Searching

- [Binary search](03_algorithms/binary_search.agda): Exact search and the insertion point on a sorted array, with complete specifications.
- [Quickselect](03_algorithms/quickselect.agda): Partition-based selection proved to return an element of exactly the requested rank.

### String matching

- [Knuth–Morris–Pratt matching](03_algorithms/string_matching.agda): A one-pass matcher whose every report carries its occurrence, compared with a naive search proved complete.

### Divide and conquer

- [Divide and conquer](03_algorithms/divide_and_conquer.agda): Exponentiation by squaring and even–odd polynomial evaluation, each equal to its naive specification.

### Sequence algorithms

- [Prefix sums in batches](03_algorithms/prefix_sums.agda): Compute running totals and prove that carrying the last total across a batch boundary preserves every result.
- [Run-length encoding](03_algorithms/run_length_encoding.agda): Encode a row of black and white pixels as alternating runs and prove both round trips.

### Dynamic programming

- [Dynamic programming](03_algorithms/dynamic_programming.agda): Fibonacci, Pascal's triangle and longest common subsequence, each table proved equal to its recurrence.
- [Longest increasing subsequence](03_algorithms/longest_increasing_subsequence.agda): A quadratic dynamic program, proved to return an increasing subsequence of optimal length.
- [The 0/1 knapsack problem](03_algorithms/knapsack.agda): A bottom-up table for the 0/1 knapsack, proved optimal against every choice of items.
- [Subset sum by dynamic programming](03_algorithms/subset_sum.agda): A table of reachable sums, proved sound and complete, that decides subset sum.
- [Making change with fewest coins](03_algorithms/coin_change.agda): A table of least coin counts, proved optimal for every coin system, compared with the greedy method.
- [Levenshtein distance](03_algorithms/edit_distance.agda): The Wagner–Fischer table, proved equal to the recurrence, with identity and symmetry of the distance.

### Greedy algorithms

- [Greedy algorithms](03_algorithms/greedy.agda): Change-making for coins 1, 2 and 5 and interval scheduling, each proved feasible and optimal.

### Backtracking

- [Backtracking search](03_algorithms/backtracking.agda): Subset sum and the n-queens puzzle, each search proved sound and complete.

### Graph algorithms

- [Breadth-first and depth-first search](03_algorithms/graph_search.agda): One worklist search with a queue or a stack, proved to visit exactly the reachable vertices.
- [Shortest paths by Bellman–Ford](03_algorithms/shortest_paths.agda): Edge relaxation whose estimates carry their paths, proved no worse than any path of at most k edges after k rounds.
- [Kruskal's minimum spanning forest](03_algorithms/minimum_spanning_tree.agda): Union–find over sorted edges, proved to give a spanning forest that meets the path optimality condition.
- [Maximum flow by Edmonds–Karp](03_algorithms/maximum_flow.agda): Augmenting paths proved to keep capacities and conservation, with a matching minimum cut computed.

## Logic and proof

### Induction principles

- [Mathematical induction](04_logic_and_proof/mathematical_induction.agda): The induction principle of the naturals, with sums, divisibility, Bernoulli's inequality, strong induction and well-ordering.
- [Structural induction](04_logic_and_proof/structural_induction.agda): Induction that follows the constructors of lists, binary trees, rose trees and expression trees.
- [Well-founded induction](04_logic_and_proof/well_founded_induction.agda): Accessibility for any relation, lexicographic orders, and Euclid's algorithm and Ackermann's function by well-founded recursion.

### Constructive logic

- [Deciding propositions](04_logic_and_proof/decidable_logic.agda): Decide a formula and return a proof or refutation of exactly the proposition it denotes.

### Equational reasoning

- [Arithmetic by equational reasoning](04_logic_and_proof/arithmetic.agda): The commutative semiring and total order of the naturals, proved with reasoning chains.

### Proof by reflection

- [Truth tables as proofs](04_logic_and_proof/truth_tables.agda): Compare two Boolean functions by computation and turn a successful check into a proof for every input.

## Mathematics

### Algebra

- [Monoids, semirings and rings](05_mathematics/algebra.agda): Algebraic structures as records, their derived laws, and lists as the free monoid.

### Group theory

- [Groups, subgroups and morphisms](05_mathematics/group_theory.agda): Group laws, subgroups and cosets, and homomorphisms with their kernels, on ℤ/4.

### Linear algebra

- [Linear algebra](05_mathematics/linear_algebra.agda): Vectors over a commutative semiring, the dot product, and linear maps given by matrices.
- [Matrices over a semiring](05_mathematics/matrices.agda): Matrix multiplication is associative, unital and distributive, and transposition reverses it.

### Analysis

- [Sequences, limits and sums](05_mathematics/analysis.agda): Limits over the naturals, plateaus of bounded monotone sequences, and discrete calculus.

### Topology

- [Topological spaces](05_mathematics/topology.agda): Open sets, continuity, closed sets, subspaces, products and the Sierpiński space.

### Category theory

- [Categories and functors](05_mathematics/category_theory.agda): Categories, functors and natural transformations, the category of types, and Yoneda.
- [The Yoneda lemma](05_mathematics/yoneda_lemma.agda): Natural transformations from a representable functor correspond to elements, with both round trips and naturality proved.
- [Kan extensions](05_mathematics/kan_extensions.agda): Right Kan extensions as ends and left ones as coends, with their universal properties proved.

### Game theory

- [Games and equilibria](05_mathematics/game_theory.agda): A solved subtraction game, the prisoner's dilemma, and the minimax theorem for game trees.

### Number theory

- [Euclid's algorithm and Bézout](05_mathematics/gcd_bezout.agda): Subtractive Euclid returns the greatest common divisor with Bézout coefficients, proved for all inputs.
- [Infinitely many primes](05_mathematics/infinitude_of_primes.agda): For every n a prime above n, the least divisor of n! + 1, so no prime is the largest.
- [Prime factorisation](05_mathematics/prime_factorization.agda): Every n ≥ 1 is a product of primes, unique up to order: the fundamental theorem of arithmetic.
- [Primality by trial division](05_mathematics/primality_testing.agda): Trial division up to the square root, proved to accept exactly the primes.
- [Fermat's little theorem](05_mathematics/fermat_little_theorem.agda): The congruence a^p ≡ a (mod p) for every a, decided for the primes up to 13.

### Combinatorics

- [The pigeonhole principle](05_mathematics/pigeonhole.agda): Any map from n + 1 pigeons to n holes sends two different pigeons to the same hole.

### Set theory

- [Cantor's diagonal argument](05_mathematics/cantor_diagonal.agda): No surjection from a type to its predicates, via Lawvere's fixed-point theorem.

### Order theory

- [The Knaster–Tarski theorem](05_mathematics/knaster_tarski.agda): Least fixed points of monotone maps on finite lattices and on predicate lattices.

## Languages and automata

### Regular languages

- [Regular expression derivatives](06_languages_and_automata/regular_expressions.agda): Brzozowski's matcher, proved sound and complete for the language of an expression.

### Context-free languages

- [Pushdown and finite automata](06_languages_and_automata/pushdown_automata.agda): Deterministic pushdown and finite automata, with closure under intersection with regular languages.

### Machines

- [Turing machines](06_languages_and_automata/turing_machines.agda): A tape, a step function, and unary and binary incrementers proved correct for all inputs.
- [A register machine](06_languages_and_automata/virtual_machine.agda): A four-register machine whose step function matches its step relation, with a multiplication program verified for all inputs.

### Cellular automata

- [Cellular automata](06_languages_and_automata/cellular_automata.agda): Wolfram's numbering, the linearity and symmetry of rule 90, and conservation of cars under rule 184.

### Parsing

- [Parser combinators](06_languages_and_automata/parser_combinators.agda): Applicative parser combinators with ordered choice, proved to read back every printed expression.
- [Monadic parser combinators](06_languages_and_automata/monadic_parser_combinators.agda): A parser monad with proved laws, used to read length-prefixed netstrings back exactly.
- [A verified JSON parser](06_languages_and_automata/json_parser.agda): Prove that parsing a printed value always recovers it, with enough fuel for nested arrays and objects.
- [Soundness of JSON parsing](06_languages_and_automata/json_soundness.agda): Prove that every accepted text prints back exactly, including the sign of negative zero.

## Type theory and λ-calculus

### λ-calculi

- [Untyped λ-calculus](07_type_theory_and_lambda_calculus/lambda_calculus.agda): De Bruijn terms, the substitution lemma, and the Church–Rosser theorem.
- [Simply typed λ-calculus](07_type_theory_and_lambda_calculus/typed_lambda_calculus.agda): Intrinsically typed terms, normalised by evaluation and proved adequate.

### Combinatory logic

- [SKI combinators](07_type_theory_and_lambda_calculus/combinators.agda): Bracket abstraction, the translation from λ-terms, and the Church–Rosser theorem for combinatory logic.

### Type systems

- [A type checker with type safety](07_type_theory_and_lambda_calculus/type_theory.agda): Type inference for an annotated λ-calculus with products and sums, and proofs of type safety.
- [Hindley–Milner inference](07_type_theory_and_lambda_calculus/hindley_milner.agda): First-order unification proved most general, and sound let-polymorphic inference.

### Effects

- [Monads and transformers](07_type_theory_and_lambda_calculus/monads.agda): Monads with their laws, transformers, and a small interpreter.

## Semantics and compilers

### Semantics

- [A typed evaluator](08_semantics_and_compilers/evaluator.agda): Typed terms evaluated to the values their types promise.
- [Three semantics that agree](08_semantics_and_compilers/denotational_semantics.agda): A small imperative language whose denotation, big-step and small-step semantics are proved to agree.

### Compilers

- [A verified optimising compiler](08_semantics_and_compilers/compiler.agda): A typed language with let and conditionals, compiled to a typed stack machine and optimised, with both passes proved correct.
- [A verified C compiler](08_semantics_and_compilers/c_compiler.agda): A C subset with assignment, if and while, compiled to a jump-based stack machine, with every terminating run proved preserved.

### Interpreters

- [A JavaScript interpreter](08_semantics_and_compilers/js_interpreter.agda): A JavaScript subset with heap objects and closures, whose interpreter is proved stable under more fuel and never to shrink the heap.

## Cubical Agda and HoTT

### Homotopy type theory

- [Homotopy type theory](09_cubical_and_hott/hott.agda): Book HoTT without K: groupoid laws, transport, paths in pairs, equivalences, h-levels and Hedberg's theorem.

### Cubical Agda

- [Paths in Cubical Agda](09_cubical_and_hott/cubical.agda): Paths as functions on the interval: funExt, path induction, the groupoid laws, univalence and higher inductive types.

### Algebraic topology

- [The fundamental group of S¹](09_cubical_and_hott/algebraic_topology.agda): The loops of the circle are the integers, proved by encode–decode, and the torus is the product of two circles.

## Cryptography

### Ciphers and checksums

- [Ciphers and checksums](10_cryptography/cryptography.agda): Stream, Caesar, Feistel and CBC ciphers that invert, a parity check and a rolling hash.

## Effects and I/O

### I/O models

- [File operations as effects](11_effects_and_io/file_operations.agda): A free monad of file commands with a pure handler over a file system and descriptor table, proved to read back what it writes.
- [Standard input and output](11_effects_and_io/stdio_operations.agda): Programs that read and write lines, run by a pure handler over an input stream, with cat, interact and wc proved correct.
- [Sockets and a key–value protocol](11_effects_and_io/network_operations.agda): Clients connect, send and receive over a modelled network of key–value servers, with remote calls and pipelining proved correct.
- [Processes: spawn, wait and pipes](11_effects_and_io/process_operations.agda): Child processes as pure program images in a process table, with spawn, wait, kill and shell pipelines proved correct.

### Error handling

- [Form validation](11_effects_and_io/form_validation.agda): Check paper, ink and copy count for a print job and prove that all errors appear in field order.

## Concurrency and resources

### Atomic operations

- [Atomic registers and compare-and-swap](12_concurrency_and_resources/atomic_registers.agda): Threads interleave atomic reads, writes and CAS on a shared register, and a CAS counter never loses an increment on any schedule.

### Permissions

- [Fractional permissions and the frame rule](12_concurrency_and_resources/permission_calculus.agda): Heap cells owned in fractions, with split and join laws, soundness, the frame rule, and commuting of separately owned commands.

### Resource pools

- [Borrowing and returning items](12_concurrency_and_resources/resource_pools.agda): Replay a loan log and prove that successful runs preserve the total stock and later events preserve the first error.

### Replicated state

- [Offline visitor counts](12_concurrency_and_resources/visitor_counts.agda): Merge arrival counts from two museum gates and prove that both updates survive a disconnect and retries never count visitors twice.

## Machine learning

### Regression

- [Least-squares linear regression](13_machine_learning/linear_regression.agda): A closed-form line fit whose coefficients satisfy the normal equations for every data set.

### Classification

- [Logistic regression](13_machine_learning/logistic_regression.agda): A sigmoid classifier trained by gradient descent, with the exact effect of one step on a score proved.
- [Decision trees and random forests](13_machine_learning/random_forest.agda): Decision trees with a proved path semantics, stumps chosen optimally, and a forest's majority vote.
- [Linear support vector machines](13_machine_learning/support_vector_machine.agda): A linear separator with every margin at least 1, zero and minimal hinge loss, and the dual form proved equal to the primal.
- [k-nearest neighbours](13_machine_learning/k_nearest_neighbours.agda): Neighbours chosen by sorting on distance, proved closest, with the answer proved to have the most votes.

### Neural networks

- [Neural networks and backpropagation](13_machine_learning/neural_networks.agda): Dimension-typed layers, the chain rule and backpropagation for linear layers, and a ReLU network that computes exclusive or.
- [Transformer blocks](13_machine_learning/transformer.agda): A dimension-typed attention block, proved equivariant under permutations of its tokens.

## Solvers and optimization

### Satisfiability

- [A DPLL SAT solver](14_solvers_and_optimization/sat_solver.agda): DPLL with unit propagation, whose satisfiable and unsatisfiable answers carry their proofs.
- [An SMT solver for equality](14_solvers_and_optimization/smt_solver.agda): Congruence closure for uninterpreted functions inside a DPLL(T) loop with blocking clauses, with both answers proved.

### Optimization

- [Linear programming with certificates](14_solvers_and_optimization/linear_programming.agda): A simplex method whose answer is accepted only by a checker proved sound by weak duality.
- [The assignment problem](14_solvers_and_optimization/assignment_problem.agda): The cheapest assignment of workers to jobs, found by enumerating permutations and proved optimal.

## Interactive proving

### Holes and goals

- [Holes, goals and give](15_interactive_proving/holes_and_give.agda): Read a goal and its context, then fill holes with give, refine and introduction.

### Case splitting

- [Case split on numbers and booleans](15_interactive_proving/case_split_on_nat.agda): Split a variable into its constructors, then fill each new clause.
- [Case split on lists](15_interactive_proving/case_split_on_lists.agda): Split lists into the empty list and a head and tail, and recurse on the tail.
- [Absurd patterns](15_interactive_proving/absurd_patterns.agda): Let a case split find that no constructor fits and write the absurd pattern.

### Data and records

- [Records and copatterns](15_interactive_proving/records_and_copatterns.agda): Build records with their constructor, refine to their fields, and define values by copatterns.
- [Dependent pairs](15_interactive_proving/dependent_pairs.agda): Give a witness with its evidence, and take pairs apart.
- [Vectors and finite indices](15_interactive_proving/vectors_and_fin.agda): Split where the lengths in the types leave out impossible cases.

### Proofs

- [Equality proofs](15_interactive_proving/equality_proofs.agda): Prove equations with refl, by splitting proofs, and by induction under cong.
- [Induction on lists](15_interactive_proving/list_induction.agda): Prove append and length laws by induction on the first list.
- [Decidable equality](15_interactive_proving/decidable_equality.agda): Decide equality and prove each answer, with absurd patterns and with.
- [Matching on intermediate results](15_interactive_proving/matching_on_results.agda): Match on a computed value with with, in a program and in a proof about it.

### Proof search

- [Programs by proof search](15_interactive_proving/auto_programs.agda): Let auto write definitions whose polymorphic types leave no choice.
- [Propositional logic by proof search](15_interactive_proving/auto_logic.agda): Prove tautologies of intuitionistic logic with auto.
- [Proof search with lemmas](15_interactive_proving/auto_lemmas.agda): Let auto apply the lemmas in scope at the right arguments, where Agda's auto needs hints.
- [Functor laws by split and search](15_interactive_proving/auto_functor_laws.agda): Split on the structure, then let auto close each case with refl.
- [Paths given by hand](15_interactive_proving/cubical_paths.agda): Give Cubical paths as functions of the interval, guided by goals and their boundaries.
- [Where proof search stops](15_interactive_proving/auto_limits.agda): Goals that auto cannot fill, and what each of them needs instead.

## Without a field

- [Blank module](blank.agda): Start with an empty Agda module.
