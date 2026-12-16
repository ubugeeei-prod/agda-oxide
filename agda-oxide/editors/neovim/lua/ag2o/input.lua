-- Unicode input: typing the leader `\` starts an abbreviation that becomes
-- its symbol as soon as no longer abbreviation can extend it, or when the
-- next character cannot continue it, as Agda's input method does: `\to`
-- gives `→`, `\r` waits for `\rho`, and `\r ` gives `→ `. The table is the
-- server's `ag2o/abbreviations` reply when offered, otherwise the bundled
-- `abbreviations.json`.

local M = {}

M.namespace = vim.api.nvim_create_namespace("ag2o_input")

local current = { leader = "\\", abbreviations = {}, prefixes = {} }

-- Each buffer's pending abbreviation: `{ row, col }` of its leader.
local pending = {}

local function plugin_root()
  local source = debug.getinfo(1, "S").source:sub(2)
  return vim.fn.fnamemodify(source, ":p:h:h:h")
end

--- Installs [abbreviations], a map from abbreviation to symbol, with
--- [leader] starting each one.
function M.set_table(abbreviations, leader)
  local prefixes = {}
  for key in pairs(abbreviations) do
    for length = 1, #key - 1 do
      prefixes[key:sub(1, length)] = true
    end
  end
  current = { leader = leader or "\\", abbreviations = abbreviations, prefixes = prefixes }
end

--- Reads the bundled table. Returns false when it is missing or malformed.
function M.load_bundled()
  local path = plugin_root() .. "/abbreviations.json"
  local file = io.open(path, "rb")
  if not file then
    return false
  end
  local ok, data = pcall(vim.json.decode, file:read("*a"))
  file:close()
  if not (ok and type(data) == "table" and type(data.abbreviations) == "table") then
    return false
  end
  M.set_table(data.abbreviations, data.leader)
  return true
end

function M.table()
  return current
end

--- The symbol for [abbreviation], or nil.
function M.lookup(abbreviation)
  return current.abbreviations[abbreviation]
end

--- Decides what the text [typed] after the leader becomes. Returns
--- `"wait"`, `"abort"`, or `"replace", symbol, rest` where [rest] is the
--- trailing text that is kept after the symbol.
function M.decide(typed)
  if typed == "" or current.prefixes[typed] then
    return "wait"
  end
  local symbol = current.abbreviations[typed]
  if symbol then
    return "replace", symbol, ""
  end
  local characters = vim.fn.strchars(typed)
  local head = vim.fn.strcharpart(typed, 0, characters - 1)
  local tail = vim.fn.strcharpart(typed, characters - 1)
  symbol = current.abbreviations[head]
  if symbol and head ~= "" then
    return "replace", symbol, tail
  end
  return "abort"
end

local function clear(buffer)
  pending[buffer] = nil
  vim.api.nvim_buf_clear_namespace(buffer, M.namespace, 0, -1)
end

local function start(buffer, row, col)
  pending[buffer] = { row = row, col = col }
end

-- The conversion InsertCharPre decided on; `<Cmd>` applies it outside the
-- text lock, before the next typed key.
local queued = {}

local function highlight(buffer, state, finish)
  vim.schedule(function()
    if pending[buffer] == state and vim.api.nvim_buf_is_valid(buffer) then
      vim.api.nvim_buf_clear_namespace(buffer, M.namespace, 0, -1)
      pcall(vim.api.nvim_buf_set_extmark, buffer, M.namespace, state.row, state.col, {
        end_col = finish,
        hl_group = "Ag2oAbbreviation",
      })
    end
  end)
end

--- Applies the conversion queued for [buffer].
function M.apply(buffer)
  local job = queued[buffer]
  queued[buffer] = nil
  if not job then
    return
  end
  vim.api.nvim_buf_set_text(buffer, job.row, job.col, job.row, job.finish, { job.symbol .. job.rest })
  local column = job.col + #job.symbol + #job.rest
  vim.api.nvim_win_set_cursor(0, { job.row + 1, column })
  clear(buffer)
  if job.rest == current.leader then
    start(buffer, job.row, column - #job.rest)
  end
end

--- Handles [char] about to be inserted at the cursor of [buffer]: starts an
--- abbreviation at the leader, or decides what the pending one becomes.
--- A conversion suppresses [char] and queues `apply` before the next key.
function M.on_char(buffer, char)
  local state = pending[buffer]
  local cursor = vim.api.nvim_win_get_cursor(0)
  local row, column = cursor[1] - 1, cursor[2]
  if state then
    local line = vim.api.nvim_buf_get_lines(buffer, row, row + 1, false)[1] or ""
    local leader_end = state.col + #current.leader
    if row == state.row and column >= leader_end and line:sub(state.col + 1, leader_end) == current.leader then
      local action, symbol, rest = M.decide(line:sub(leader_end + 1, column) .. char)
      if action == "replace" then
        vim.v.char = ""
        queued[buffer] = { row = row, col = state.col, finish = column, symbol = symbol, rest = rest }
        local command = string.format("<Cmd>lua require('ag2o.input').apply(%d)<CR>", buffer)
        vim.api.nvim_feedkeys(vim.api.nvim_replace_termcodes(command, true, false, true), "in", false)
        return
      elseif action == "wait" then
        return highlight(buffer, state, column + #char)
      end
    end
    clear(buffer)
  end
  if char == current.leader then
    start(buffer, row, column)
    highlight(buffer, pending[buffer], column + #char)
  end
end

--- Converts a complete pending abbreviation when insert mode ends.
function M.on_leave(buffer)
  local state = pending[buffer]
  if not state then
    return
  end
  local line = vim.api.nvim_buf_get_lines(buffer, state.row, state.row + 1, false)[1] or ""
  local typed = line:sub(state.col + #current.leader + 1):match("^[^%s]*")
  local symbol = current.abbreviations[typed]
  if symbol and typed ~= "" then
    vim.api.nvim_buf_set_text(buffer, state.row, state.col, state.row, state.col + #current.leader + #typed, { symbol })
  end
  clear(buffer)
end

--- Enables abbreviation input in [buffer].
function M.attach(buffer)
  if vim.tbl_isempty(current.abbreviations) then
    M.load_bundled()
  end
  local group = vim.api.nvim_create_augroup("ag2o_input_" .. buffer, { clear = true })
  vim.api.nvim_create_autocmd("InsertCharPre", {
    group = group,
    buffer = buffer,
    callback = function()
      M.on_char(buffer, vim.v.char)
    end,
  })
  vim.api.nvim_create_autocmd("InsertLeave", {
    group = group,
    buffer = buffer,
    callback = function()
      M.on_leave(buffer)
    end,
  })
end

--- The abbreviations producing each symbol, sorted, for pickers.
function M.by_symbol()
  local symbols = {}
  for abbreviation, symbol in pairs(current.abbreviations) do
    symbols[symbol] = symbols[symbol] or {}
    table.insert(symbols[symbol], abbreviation)
  end
  local items = {}
  for symbol, abbreviations in pairs(symbols) do
    table.sort(abbreviations, function(a, b)
      return #a < #b or (#a == #b and a < b)
    end)
    items[#items + 1] = { symbol = symbol, abbreviations = abbreviations }
  end
  table.sort(items, function(a, b)
    return a.abbreviations[1] < b.abbreviations[1]
  end)
  return items
end

return M
