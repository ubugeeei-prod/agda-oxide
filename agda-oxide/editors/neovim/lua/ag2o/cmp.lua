-- An nvim-cmp source offering goal context names and Unicode symbols. Enable
-- it with `require("cmp").register_source("ag2o", require("ag2o.cmp").new())`
-- and `{ name = "ag2o" }` in the buffer's sources; `require("ag2o").setup()`
-- registers it automatically when nvim-cmp is installed.

local Completion = require("ag2o.completion")

local Source = {}
Source.__index = Source

function Source.new()
  return setmetatable({}, Source)
end

function Source:is_available()
  return vim.bo.filetype == "agda"
end

function Source:get_debug_name()
  return "ag2o"
end

function Source:get_trigger_characters()
  return { "\\" }
end

function Source:get_keyword_pattern()
  return [[\%(\\[^[:space:]\\]*\|[^[:space:](){}.;"]\+\)]]
end

function Source:complete(params, callback)
  local context = params.context
  local buffer = context.bufnr
  local row = context.cursor.row - 1
  local column = context.cursor.col - 1
  local found = Completion.candidates(buffer, row, column, context.cursor_line)
  callback({ items = found.items, isIncomplete = false })
end

return Source
