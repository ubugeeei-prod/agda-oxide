# Fill goals

Write `?` or `{! !}` where a term is missing. After each edit the server
checks the file and numbers the goals in the editor.

| Chord                 | Command                  |
| --------------------- | ------------------------ |
| `C-c C-,`             | Goal type and context    |
| `C-c C-SPC`           | Give the goal's contents |
| `C-c C-r`             | Refine                   |
| `C-c C-c`             | Case split               |
| `C-c C-a`             | Auto                     |
| `C-c C-d` / `C-c C-n` | Infer type / normalise   |
| `C-c C-f` / `C-c C-b` | Next / previous goal     |

The chords are Agda's. They are bound on macOS; on Linux and Windows set
`ag2o.keybindings.agdaMode` to `always`, or run the commands from the
command palette under **Agda**.
