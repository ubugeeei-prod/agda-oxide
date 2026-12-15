# Separate projected systems, paths, and injectivity

Keep the recursive entry points in one portable record whose functions
receive the current term state explicitly. The record is constructed
once. Move the projected and Glue systems, path solving, and constructor
and arithmetic inversion into their existing judgment boundaries. The
Unify facade preserves the original entry points.

The extracted modules occupy 636, 526, and 516 lines. Unify now occupies
2,721 lines with level ordering and trials already extracted. Pinned
Agda 2.8.0 checked the three colocated specifications. All 252 native
case names and results matched. The repeated instruction counts matched
within observed variance, while one of 64 measured cases gained 48 bytes
of allocation. Recheck that case against the consolidated recursive
dispatch.

[Measurements](../bench/history/2026_12_15_unify_recursive_routes/README.md)
