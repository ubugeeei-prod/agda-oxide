# Router

`ag2o-router` derives routes from a tree of folders and page files, after
the file routes of Next.js and SvelteKit, and resolves paths to pages with
typed parameters.
[Decision 1332](../../../.x/decisions/1332_typed_declarative_ui.md)
describes how it fits the UI libraries.

| Module | Contents |
| --- | --- |
| `router.route` | Segments, the parameter type of a route, matching and shapes |
| `router.tree` | Page trees, well-formedness, the resolver and its theorems |
| `router.examples` | A routes folder resolved by both checkers |

`index` adds no segment, `[id]` is a parameter, `[...slug]` a catch-all
that takes the rest of the path, and any other name a fixed segment.
`Params r` is the type of a route's parameters: `String` for a parameter
and `List String` for a catch-all, in order. Among the matching pages the
resolver prefers fixed segments to parameters and parameters to
catch-alls, so `users/new` wins over `users/[id]` for `/users/new`.

## Theorems

| Name | Statement |
| --- | --- |
| `match-shape`, `same-shape` | A route matches exactly the paths its shape accepts; two routes of one shape match the same paths |
| `well-formed-sound` | A tree that the build check accepts has no two pages of one shape |
| `unambiguous` | Two different pages of a well-formed tree have different shapes, so the preference order ranks them strictly |
| `resolve-sound` | A resolved page belongs to the tree and its parameters are read from the path |
| `resolve-complete` | If a page matches a path, the resolver finds a page |
