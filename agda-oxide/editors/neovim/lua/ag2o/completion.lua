-- Completion candidates computed on the client: inside a goal, the names of
-- its context ranked by how well their type fits the goal type; after the
-- input leader, Unicode symbols by abbreviation. The same candidates serve
-- Neovim's `completefunc`, nvim-cmp (`ag2o.cmp`) and blink.cmp (`ag2o.blink`).
-- The server's own `textDocument/completion` runs beside them through the
-- built-in LSP completion when it is advertised.

local Display = require("ag2o.display")
local Goals = require("ag2o.goals")
local Input = require("ag2o.input")

local M = {}

local kinds = vim.lsp.protocol.CompletionItemKind

-- Splits [text] at top-level occurrences of `→`, outside parentheses and
-- braces.
local function arrows(text)
  local parts, depth, start, index = {}, 0, 1, 1
  local arrow = "→"
  while index <= #text do
    local char = text:sub(index, index)
    if char == "(" or char == "{" or char == "[" then
      depth = depth + 1
    elseif char == ")" or char == "}" or char == "]" then
      depth = math.max(0, depth - 1)
    elseif depth == 0 and text:sub(index, index + #arrow - 1) == arrow then
      parts[#parts + 1] = vim.trim(text:sub(start, index - 1))
      start = index + #arrow
      index = start - 1
    end
    index = index + 1
  end
  parts[#parts + 1] = vim.trim(text:sub(start))
  return parts
end

--- How well an entry of type [entry_type] fits a goal of type [goal_type]:
--- 0 when it has the goal type, 1 when it returns it after arguments, 2
--- otherwise. Lower is better.
function M.fit(entry_type, goal_type)
  local wanted = vim.trim(goal_type)
  if vim.trim(entry_type) == wanted then
    return 0
  end
  local parts = arrows(entry_type)
  if #parts > 1 and parts[#parts] == wanted then
    return 1
  end
  return 2
end

--- Context candidates for [goal] as LSP completion items, best first.
function M.context_items(goal)
  local items = {}
  local goal_type = Display.text(goal.type)
  for index, entry in ipairs(goal.context or {}) do
    local entry_type = Display.text(entry.type)
    local fit = M.fit(entry_type, goal_type)
    items[#items + 1] = {
      label = entry.name,
      kind = entry.kind == "module" and kinds.Module or kinds.Variable,
      detail = Display.one_line(entry.type, 80),
      sortText = string.format("%d%04d", fit, index),
      data = { ag2o = "context", fit = fit },
    }
  end
  table.sort(items, function(a, b)
    return a.sortText < b.sortText
  end)
  return items
end

--- Symbol candidates whose abbreviation starts with [prefix].
function M.symbol_items(prefix)
  local items = {}
  local leader = Input.table().leader
  for abbreviation, symbol in pairs(Input.table().abbreviations) do
    if abbreviation:sub(1, #prefix) == prefix then
      items[#items + 1] = {
        label = leader .. abbreviation,
        filterText = leader .. abbreviation,
        insertText = symbol,
        kind = kinds.Text,
        detail = symbol,
        sortText = string.format("%03d%s", #abbreviation, abbreviation),
        data = { ag2o = "symbol" },
      }
    end
  end
  table.sort(items, function(a, b)
    return a.sortText < b.sortText
  end)
  return items
end

-- The goal with its context: the infoview's goal when it is the one under
-- the cursor, which carries the context, else the goal list's entry.
local function goal_with_context(buffer)
  local goal = Goals.at_cursor(buffer)
  if not goal then
    return nil
  end
  local ok, Infoview = pcall(require, "ag2o.infoview")
  local rendered = ok and Infoview.current_goal and Infoview.current_goal()
  if rendered and tostring(rendered.id) == tostring(goal.id) and rendered.context then
    return rendered
  end
  return goal
end

--- Candidates at byte [column] of [line] (0-based [row]) in [buffer]:
--- `{ start, items }` where [start] is the byte column the word starts at.
function M.candidates(buffer, row, column, line)
  local before = line:sub(1, column)
  local leader = Input.table().leader
  local escaped = vim.pesc(leader)
  local abbreviation = before:match(escaped .. "([^%s" .. escaped .. "]*)$")
  if abbreviation then
    return { start = column - #abbreviation - #leader, items = M.symbol_items(abbreviation) }
  end
  local word = before:match("[^%s%(%)%{%}%.;\"]*$") or ""
  local goal = goal_with_context(buffer)
  local items = goal and M.context_items(goal) or {}
  return { start = column - #word, items = items }
end

local function to_complete_item(item)
  return {
    word = item.insertText or item.label,
    abbr = item.label,
    menu = item.detail,
    kind = item.data and item.data.ag2o == "symbol" and "symbol" or "context",
    icase = 0,
    dup = 0,
  }
end

--- A `completefunc` for Agda buffers: `<C-x><C-u>` offers the candidates.
function M.completefunc(findstart, base)
  local buffer = vim.api.nvim_get_current_buf()
  local cursor = vim.api.nvim_win_get_cursor(0)
  local line = vim.api.nvim_get_current_line()
  local found = M.candidates(buffer, cursor[1] - 1, cursor[2], line)
  if findstart == 1 then
    return found.start
  end
  local result = {}
  for _, item in ipairs(found.items) do
    local key = item.filterText or item.label
    if base == "" or key:sub(1, #base) == base then
      result[#result + 1] = to_complete_item(item)
    end
  end
  return result
end

return M
