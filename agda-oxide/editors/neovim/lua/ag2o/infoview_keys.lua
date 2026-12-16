-- Keymaps inside the infoview buffer: follow a name to its definition, case
-- split or give using the context entry under the cursor, toggle hidden
-- entries, and close the view.

local M = {}

local function infoview()
  return require("ag2o.infoview")
end

local function source_window(buffer)
  for _, window in ipairs(vim.api.nvim_tabpage_list_wins(0)) do
    if vim.api.nvim_win_get_buf(window) == buffer then
      return window
    end
  end
  return nil
end

--- The definition link under the cursor of the infoview, if any.
function M.link_at(row, column)
  local document = infoview().rendered()
  for _, link in ipairs(document and document.links or {}) do
    if link.row == row and column >= link.start and column < link.finish then
      return link
    end
  end
  return nil
end

--- The context entry on [row] of the infoview, if any.
function M.entry_at(row)
  local document = infoview().rendered()
  return document and document.entries[row] or nil
end

function M.follow()
  local cursor = vim.api.nvim_win_get_cursor(0)
  local link = M.link_at(cursor[1] - 1, cursor[2])
  if not link then
    return vim.notify("ag2o: no definition under the cursor", vim.log.levels.INFO)
  end
  local source = infoview().source()
  local window = source and source_window(source)
  if window then
    vim.api.nvim_set_current_win(window)
  else
    vim.cmd("wincmd p")
  end
  local location = link.definition
  if location.targetUri then
    location = { uri = location.targetUri, range = location.targetSelectionRange or location.targetRange }
  end
  vim.lsp.util.show_document(location, "utf-16", { focus = true })
end

-- Runs [command] in the source window on the goal that owns the entry under
-- the cursor, with the entry's name as the expression.
local function with_entry(command)
  local cursor = vim.api.nvim_win_get_cursor(0)
  local entry = M.entry_at(cursor[1] - 1)
  if not entry then
    return vim.notify("ag2o: no context entry under the cursor", vim.log.levels.INFO)
  end
  local source = infoview().source()
  local window = source and source_window(source)
  if not window then
    return vim.notify("ag2o: the goal's buffer is not visible", vim.log.levels.WARN)
  end
  local Goals = require("ag2o.goals")
  local goal
  for _, candidate in ipairs(Goals.list(source)) do
    if tostring(candidate.id) == tostring(entry.goal) then
      goal = candidate
    end
  end
  vim.api.nvim_win_call(window, function()
    require("ag2o.commands").run(command, { goal = goal or { id = entry.goal }, expression = entry.name, count = 0 })
  end)
end

function M.attach(buffer)
  local function map(lhs, rhs, description)
    vim.keymap.set("n", lhs, rhs, { buffer = buffer, nowait = true, silent = true, desc = description })
  end
  map("<CR>", M.follow, "ag2o: go to definition")
  map("gd", M.follow, "ag2o: go to definition")
  map("c", function()
    with_entry("case_split")
  end, "ag2o: case split on this variable")
  map("g<Space>", function()
    with_entry("give")
  end, "ag2o: give this name")
  map("H", function()
    local options = infoview().options()
    options.show_hidden = not options.show_hidden
    infoview().draw()
  end, "ag2o: toggle hidden context")
  map("q", function()
    infoview().close()
  end, "ag2o: close the infoview")
end

return M
