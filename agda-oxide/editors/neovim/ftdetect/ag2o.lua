-- Agda sources and literate Markdown Agda open with the `agda` filetype.
vim.filetype.add({
  extension = { agda = "agda" },
  pattern = { [".*%.lagda%.md"] = "agda" },
})
