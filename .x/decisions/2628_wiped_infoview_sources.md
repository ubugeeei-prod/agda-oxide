# Discard infoview replies for wiped sources

The combined check at `02018d05e` reached `vim.uri_from_bufnr` after
the source buffer had been wiped. A scheduled stub reply reproduces
the invalid buffer error by delivering the result after deletion.

Check the request generation before testing buffer validity. A superseded
reply leaves the newer request's callbacks intact. A wiped current source
discards its callbacks before rendering or starting the hover fallback.
The regression checks that the source stays detached and the draw callback
does not run. All 38 headless Neovim tests passed locally.
