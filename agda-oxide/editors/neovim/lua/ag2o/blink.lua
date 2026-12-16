-- A blink.cmp source offering goal context names and Unicode symbols:
-- `sources.providers.ag2o = { name = "ag2o", module = "ag2o.blink" }` and
-- add `"ag2o"` to the default sources.

local Completion = require("ag2o.completion")
local Utf16 = require("ag2o.utf16")

local Source = {}
Source.__index = Source

function Source.new(options)
  return setmetatable({ options = options or {} }, Source)
end

function Source:enabled()
  return vim.bo.filetype == "agda"
end

function Source:get_trigger_characters()
  return { "\\" }
end

function Source:get_completions(context, callback)
  local buffer = context.bufnr or vim.api.nvim_get_current_buf()
  local row = context.cursor[1] - 1
  local column = context.cursor[2]
  local found = Completion.candidates(buffer, row, column, context.line)
  for _, item in ipairs(found.items) do
    item.textEdit = {
      newText = item.insertText or item.label,
      range = {
        start = { line = row, character = Utf16.of_byte(context.line, found.start) },
        ["end"] = { line = row, character = Utf16.of_byte(context.line, column) },
      },
    }
  end
  callback({ items = found.items, is_incomplete_forward = false, is_incomplete_backward = false })
  return function() end
end

return Source
