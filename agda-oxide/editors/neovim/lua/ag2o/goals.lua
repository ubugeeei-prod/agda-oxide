-- Tracks the goals of each buffer: fetches them with `ag2o/goals`, finds the
-- goal under the cursor, moves between goals, and decorates each hole with a
-- highlight and its type as virtual text. Without the protocol extension the
-- holes come from a lexical scan, without types.

local Client = require("ag2o.client")
local Display = require("ag2o.display")
local Utf16 = require("ag2o.utf16")

local M = {}

M.namespace = vim.api.nvim_create_namespace("ag2o_goals")

-- Per buffer: `{ goals, version, lexical }`.
local states = {}

local options = { virtual_text = true, type_width = 60 }

function M.configure(config)
  options = vim.tbl_extend("force", options, config or {})
end

--- Finds holes lexically in [lines]: `?` standing alone and `{! … !}`,
--- outside line and block comments. Returns goals with UTF-16 ranges and ids
--- numbered in source order.
function M.scan(lines)
  local goals, depth, open = {}, 0, nil
  for row, line in ipairs(lines) do
    local index, length = 1, #line
    while index <= length do
      local two = line:sub(index, index + 1)
      local char = line:sub(index, index)
      if depth == 0 and open == nil and two == "--" and not line:sub(index + 2, index + 2):match("[^%-%s]") then
        break
      elseif open == nil and two == "{-" then
        depth = depth + 1
        index = index + 2
      elseif depth > 0 and two == "-}" then
        depth = depth - 1
        index = index + 2
      elseif depth > 0 then
        index = index + 1
      elseif two == "{!" then
        if open == nil then
          open = { row = row - 1, column = index - 1, nesting = 1 }
        else
          open.nesting = open.nesting + 1
        end
        index = index + 2
      elseif open and two == "!}" then
        open.nesting = open.nesting - 1
        if open.nesting == 0 then
          goals[#goals + 1] = {
            range = {
              start = { line = open.row, character = Utf16.of_byte(lines[open.row + 1], open.column) },
              ["end"] = { line = row - 1, character = Utf16.of_byte(line, index + 1) },
            },
          }
          open = nil
        end
        index = index + 2
      elseif open == nil and char == "?" then
        local before = index == 1 and " " or line:sub(index - 1, index - 1)
        local after = index == length and " " or line:sub(index + 1, index + 1)
        if before:match("[%s%(%)%{%}]") and after:match("[%s%(%)%{%}]") then
          local column = Utf16.of_byte(line, index - 1)
          goals[#goals + 1] = {
            range = { start = { line = row - 1, character = column }, ["end"] = { line = row - 1, character = column + 1 } },
          }
        end
        index = index + 1
      else
        index = index + 1
      end
    end
  end
  for index, goal in ipairs(goals) do
    goal.id = tostring(index - 1)
  end
  return goals
end

--- The byte range `{ srow, scol, erow, ecol }` of [goal] in [buffer].
function M.byte_range(buffer, goal)
  local srow, scol = Utf16.cursor(buffer, goal.range.start)
  local erow, ecol = Utf16.cursor(buffer, goal.range["end"])
  return srow, scol, erow, ecol
end

--- Whether the 0-based [row] and byte [column] lie in [goal], ends included.
function M.contains(buffer, goal, row, column)
  local srow, scol, erow, ecol = M.byte_range(buffer, goal)
  if row < srow or row > erow then
    return false
  end
  return not (row == srow and column < scol) and not (row == erow and column > ecol)
end

--- The goals of [buffer] as last fetched or scanned.
function M.list(buffer)
  local state = states[buffer]
  return state and state.goals or {}
end

function M.state(buffer)
  return states[buffer]
end

--- The goal under the cursor of the current window showing [buffer].
function M.at_cursor(buffer)
  local cursor = vim.api.nvim_win_get_cursor(0)
  for _, goal in ipairs(M.list(buffer)) do
    if M.contains(buffer, goal, cursor[1] - 1, cursor[2]) then
      return goal
    end
  end
  return nil
end

--- The text inside [goal]: the server's `contents`, or the source between
--- `{!` and `!}` trimmed. A bare `?` has no contents.
function M.contents(buffer, goal)
  if type(goal.contents) == "string" then
    return vim.trim(goal.contents)
  end
  local srow, scol, erow, ecol = M.byte_range(buffer, goal)
  local text = table.concat(vim.api.nvim_buf_get_text(buffer, srow, scol, erow, ecol, {}), "\n")
  local inner = text:match("^{!(.*)!}$")
  return vim.trim(inner or "")
end

local function decorate(buffer)
  if not vim.api.nvim_buf_is_valid(buffer) then
    return
  end
  vim.api.nvim_buf_clear_namespace(buffer, M.namespace, 0, -1)
  local line_count = vim.api.nvim_buf_line_count(buffer)
  for _, goal in ipairs(M.list(buffer)) do
    local srow, scol, erow, ecol = M.byte_range(buffer, goal)
    if srow < line_count and erow < line_count then
      pcall(vim.api.nvim_buf_set_extmark, buffer, M.namespace, srow, scol, {
        end_row = erow,
        end_col = ecol,
        hl_group = "Ag2oGoalText",
        priority = 150,
      })
      if options.virtual_text then
        local chunks = { { " ?" .. goal.id, "Ag2oGoal" } }
        if goal.type then
          chunks[#chunks + 1] = { " : " .. Display.one_line(goal.type, options.type_width), "Ag2oGoalType" }
        end
        pcall(vim.api.nvim_buf_set_extmark, buffer, M.namespace, erow, 0, {
          virt_text = chunks,
          virt_text_pos = "eol",
          priority = 150,
        })
      end
    end
  end
end

local function store(buffer, goals, version, lexical)
  states[buffer] = { goals = goals, version = version, lexical = lexical }
  decorate(buffer)
end

--- Fetches the goals of [buffer] and calls [callback] with the list.
function M.refresh(buffer, callback)
  callback = callback or function() end
  local client = Client.get(buffer)
  if not (client and Client.supports(client, "infoview")) then
    store(buffer, M.scan(vim.api.nvim_buf_get_lines(buffer, 0, -1, false)), nil, true)
    return callback(M.list(buffer))
  end
  Client.request(client, "ag2o/goals", { textDocument = Client.document(buffer) }, function(err, result)
    if err or type(result) ~= "table" then
      store(buffer, M.scan(vim.api.nvim_buf_get_lines(buffer, 0, -1, false)), nil, true)
    else
      store(buffer, result.goals or {}, result.version, false)
    end
    callback(M.list(buffer))
  end, buffer)
end

--- Moves the cursor to the next goal after it, or the previous one when
--- [direction] is negative, wrapping around.
function M.jump(buffer, direction)
  local goals = M.list(buffer)
  if #goals == 0 then
    vim.notify("ag2o: no goals", vim.log.levels.INFO)
    return
  end
  local cursor = vim.api.nvim_win_get_cursor(0)
  local here = { cursor[1] - 1, cursor[2] }
  local positions = {}
  for _, goal in ipairs(goals) do
    local srow, scol = M.byte_range(buffer, goal)
    positions[#positions + 1] = { srow, scol }
  end
  table.sort(positions, function(a, b)
    return a[1] < b[1] or (a[1] == b[1] and a[2] < b[2])
  end)
  local function after(a, b)
    return a[1] > b[1] or (a[1] == b[1] and a[2] > b[2])
  end
  local target
  if direction >= 0 then
    for _, position in ipairs(positions) do
      if after(position, here) then
        target = position
        break
      end
    end
    target = target or positions[1]
  else
    for index = #positions, 1, -1 do
      if after(here, positions[index]) then
        target = positions[index]
        break
      end
    end
    target = target or positions[#positions]
  end
  vim.cmd("normal! m'")
  vim.api.nvim_win_set_cursor(0, { target[1] + 1, target[2] })
end

function M.forget(buffer)
  states[buffer] = nil
end

return M
