-- Runs the Neovim client's tests headlessly:
--   nvim --headless --clean -l test/run.lua [test files…]
-- With no arguments every `*_test.lua` beside this file runs. AG2O names a
-- built `ag2o` executable for the tests that talk to the real server.

local here = vim.fn.fnamemodify(debug.getinfo(1, "S").source:sub(2), ":p:h")
local root = vim.fn.fnamemodify(here, ":h")
vim.opt.runtimepath:prepend(root)
package.path = here .. "/?.lua;" .. package.path
vim.o.swapfile = false
vim.o.showmode = false
if vim.lsp.log and vim.lsp.log.set_level then
  vim.lsp.log.set_level("OFF")
else
  vim.lsp.set_log_level("OFF")
end
vim.o.shadafile = "NONE"
vim.cmd("runtime! plugin/ag2o.lua")
vim.cmd("runtime! ftdetect/ag2o.lua")
vim.cmd("filetype plugin on")

local files = vim.deepcopy(_G.arg or {})
if #files == 0 then
  files = vim.fn.glob(here .. "/*_test.lua", false, true)
  table.sort(files)
end
for _, file in ipairs(files) do
  local ok, err = xpcall(dofile, debug.traceback, file)
  if not ok then
    require("harness").failures = require("harness").failures + 1
    io.stderr:write("FAIL loading " .. file .. "\n" .. err .. "\n")
  end
end
require("harness").finish()
