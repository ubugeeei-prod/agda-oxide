# Connect to `ag2o`

The extension starts `ag2o lsp`. It finds `ag2o` on `PATH`, or the
executable in the `ag2o.server.path` setting. `ag2o editor setup vscode`
installs this extension and sets that path for you.

Libraries outside the workspace go in `ag2o.server.includeDirs`, one
directory per entry, as `ag2o check --include DIR` takes them.

The status bar item on the left shows whether the server runs. Click it to
open the infoview; **Agda: Show server output** shows the server's log.
