-- Pickers through `vim.ui.select`, so any UI plugin that overrides it (or
-- the built-in list) presents them: goals of the buffer, and Unicode symbols
-- by abbreviation.

local Display = require("ag2o.display")
local Goals = require("ag2o.goals")
local Input = require("ag2o.input")

local M = {}

--- The picker line for [goal] in [buffer].
function M.goal_label(buffer, goal)
  local row, column = Goals.byte_range(buffer, goal)
  local label = string.format("?%s  %d:%d", tostring(goal.id), row + 1, column + 1)
  if goal.type then
    label = label .. "  : " .. Display.one_line(goal.type, 72)
  end
  return label
end

--- Lists the goals of the current buffer and jumps to the chosen one.
function M.goals()
  local buffer = vim.api.nvim_get_current_buf()
  Goals.refresh(buffer, function(goals)
    if #goals == 0 then
      return vim.notify("ag2o: no goals", vim.log.levels.INFO)
    end
    vim.ui.select(goals, {
      prompt = "Goals",
      kind = "ag2o.goal",
      format_item = function(goal)
        return M.goal_label(buffer, goal)
      end,
    }, function(goal)
      if goal then
        local row, column = Goals.byte_range(buffer, goal)
        vim.cmd("normal! m'")
        vim.api.nvim_win_set_cursor(0, { row + 1, column })
      end
    end)
  end)
end

--- The picker line for a symbol item from `Input.by_symbol`.
function M.symbol_label(item)
  local leader = Input.table().leader
  local names = {}
  for index, abbreviation in ipairs(item.abbreviations) do
    if index > 4 then
      names[#names + 1] = "…"
      break
    end
    names[#names + 1] = leader .. abbreviation
  end
  return item.symbol .. "  " .. table.concat(names, " ")
end

--- Chooses a symbol and inserts it at the cursor. In insert mode the symbol
--- goes before the cursor, in normal mode after the character under it.
function M.symbols()
  if vim.tbl_isempty(Input.table().abbreviations) then
    Input.load_bundled()
  end
  local window = vim.api.nvim_get_current_win()
  local insert = vim.api.nvim_get_mode().mode:sub(1, 1) == "i"
  vim.ui.select(Input.by_symbol(), {
    prompt = "Unicode symbol",
    kind = "ag2o.symbol",
    format_item = M.symbol_label,
  }, function(item)
    if not item or not vim.api.nvim_win_is_valid(window) then
      return
    end
    vim.api.nvim_set_current_win(window)
    local cursor = vim.api.nvim_win_get_cursor(window)
    local buffer = vim.api.nvim_win_get_buf(window)
    local column = cursor[2]
    if not insert then
      local line = vim.api.nvim_get_current_line()
      column = column + #vim.fn.strcharpart(line:sub(column + 1), 0, 1)
    end
    vim.api.nvim_buf_set_text(buffer, cursor[1] - 1, column, cursor[1] - 1, column, { item.symbol })
    vim.api.nvim_win_set_cursor(window, { cursor[1], column + #item.symbol })
  end)
end

return M
