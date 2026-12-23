-- The infoview: a split or floating window that follows the cursor of the
-- current Agda buffer and shows the goal, its context with differences from
-- the goal's previous state, the term type under the cursor, diagnostics and
-- the result of the last query command. Names with a definition jump to it.

local Client = require("ag2o.client")
local Goals = require("ag2o.goals")
local Render = require("ag2o.render")
local Utf16 = require("ag2o.utf16")

local M = {}

M.namespace = vim.api.nvim_create_namespace("ag2o_infoview")

local options = {
  layout = "split", -- "split" | "float"
  position = "right", -- split side: "right" | "left" | "top" | "bottom"
  width = 56,
  height = 14,
  auto_open = true,
  debounce = 80,
  diff = true,
  show_hidden = false,
}

local view = {
  buffer = nil,
  window = nil,
  source = nil, -- the Agda buffer the view describes
  state = {},
  rendered = nil,
  history = {}, -- uri .. goal id -> { shown, base }
  timer = nil,
  generation = 0,
  dismissed = false, -- closed by the user; automatic opening stops
}

function M.configure(config)
  options = vim.tbl_extend("force", options, config or {})
end

function M.options()
  return options
end

local function valid_window()
  return view.window and vim.api.nvim_win_is_valid(view.window)
end

local function ensure_buffer()
  if view.buffer and vim.api.nvim_buf_is_valid(view.buffer) then
    return view.buffer
  end
  local buffer = vim.api.nvim_create_buf(false, true)
  vim.bo[buffer].bufhidden = "hide"
  vim.bo[buffer].buftype = "nofile"
  vim.bo[buffer].swapfile = false
  vim.bo[buffer].filetype = "ag2o-infoview"
  pcall(vim.api.nvim_buf_set_name, buffer, "ag2o://infoview")
  view.buffer = buffer
  require("ag2o.infoview_keys").attach(buffer)
  return buffer
end

local function configure_window(window)
  local window_options = {
    wrap = true,
    linebreak = true,
    number = false,
    relativenumber = false,
    signcolumn = "yes:1",
    foldmethod = "manual",
    foldcolumn = "1",
    foldenable = true,
    cursorline = false,
    spell = false,
    list = false,
    winfixwidth = true,
  }
  for name, value in pairs(window_options) do
    vim.wo[window][name] = value
  end
end

--- Opens the infoview without moving the cursor.
function M.open()
  view.dismissed = false
  if valid_window() then
    return view.window
  end
  local buffer = ensure_buffer()
  local current = vim.api.nvim_get_current_win()
  if options.layout == "float" then
    local width = math.min(options.width, math.max(20, vim.o.columns - 4))
    view.window = vim.api.nvim_open_win(buffer, false, {
      relative = "editor",
      anchor = "NE",
      row = 1,
      col = vim.o.columns - 1,
      width = width,
      height = math.max(3, math.min(options.height * 2, vim.o.lines - 4)),
      style = "minimal",
      border = "rounded",
      title = " ag2o ",
      title_pos = "center",
      focusable = true,
    })
  else
    local vertical = options.position == "right" or options.position == "left"
    local modifier = (options.position == "left" or options.position == "top") and "topleft" or "botright"
    vim.cmd(string.format("%s %s%s", modifier, vertical and "vertical " or "", "split"))
    view.window = vim.api.nvim_get_current_win()
    vim.api.nvim_win_set_buf(view.window, buffer)
    if vertical then
      vim.api.nvim_win_set_width(view.window, options.width)
    else
      vim.api.nvim_win_set_height(view.window, options.height)
    end
    vim.api.nvim_set_current_win(current)
  end
  configure_window(view.window)
  M.draw()
  return view.window
end

function M.close()
  if valid_window() then
    pcall(vim.api.nvim_win_close, view.window, true)
  end
  view.window = nil
  view.dismissed = true
end

function M.toggle()
  if valid_window() then
    M.close()
  else
    M.open()
  end
end

function M.is_open()
  return valid_window() and true or false
end

-- The previous distinct snapshot of the goal for differences: it stays until
-- the goal changes again, so a diff survives cursor moves inside the goal.
local function previous_for(goal)
  if not (goal and options.diff) then
    return nil
  end
  local key = (view.state.uri or "") .. "#" .. tostring(goal.id)
  local entry = view.history[key]
  local now = Render.render({ goal = goal }, {}).snapshot
  if not entry then
    view.history[key] = { shown = now }
    return nil
  elseif not vim.deep_equal(entry.shown, now) then
    entry.base, entry.shown = entry.shown, now
  end
  return entry.base
end

--- Renders the current state into the infoview buffer and returns the
--- rendered document.
function M.draw()
  local buffer = ensure_buffer()
  local state = vim.tbl_extend("force", {}, view.state)
  state.previous = previous_for(state.goal)
  local document = Render.render(state, options)
  view.rendered = document
  vim.bo[buffer].modifiable = true
  vim.api.nvim_buf_set_lines(buffer, 0, -1, false, document.lines)
  vim.bo[buffer].modifiable = false
  vim.api.nvim_buf_clear_namespace(buffer, M.namespace, 0, -1)
  for _, mark in ipairs(document.marks) do
    pcall(vim.api.nvim_buf_set_extmark, buffer, M.namespace, mark.row, mark.start, {
      end_row = mark.row,
      end_col = mark.finish,
      hl_group = mark.group,
      priority = mark.group:find("Diff") and 90 or 110,
    })
  end
  local signs = { added = "+", changed = "~", removed = "-" }
  for _, diff in ipairs(document.diffs) do
    pcall(vim.api.nvim_buf_set_extmark, buffer, M.namespace, diff.row, 0, {
      sign_text = signs[diff.kind],
      sign_hl_group = diff.kind == "added" and "Ag2oDiffAdded" or diff.kind == "removed" and "Ag2oDiffRemoved" or "Ag2oDiffChanged",
    })
  end
  if valid_window() then
    vim.api.nvim_win_call(view.window, function()
      vim.cmd("silent! normal! zE")
      for _, fold in ipairs(document.folds) do
        if fold.finish > fold.start then
          vim.cmd(string.format("silent! %d,%dfold", fold.start + 1, fold.finish + 1))
          if not fold.closed then
            vim.cmd(string.format("silent! %dfoldopen", fold.start + 1))
          end
        end
      end
    end)
  end
  return document
end

--- The rendered document, for keymaps and tests.
function M.rendered()
  return view.rendered
end

function M.source()
  return view.source
end

--- The goal the infoview shows, with its context.
function M.current_goal()
  return view.state.goal
end

--- Replaces part of the infoview state and redraws.
function M.set(fields)
  for key, value in pairs(fields) do
    view.state[key] = value
  end
  return M.draw()
end

--- Shows a query command's [display] under [title] until the cursor leaves
--- the current goal.
function M.show_result(title, display)
  M.open()
  return M.set({ result = { title = title, display = display } })
end

local function fallback(buffer, client, position, done)
  local row = position.line
  local diagnostics = {}
  for _, diagnostic in ipairs(vim.diagnostic.get(buffer, { lnum = row })) do
    diagnostics[#diagnostics + 1] = {
      severity = diagnostic.severity,
      message = diagnostic.message,
      range = { start = { line = diagnostic.lnum, character = diagnostic.col } },
    }
  end
  local goal = Goals.at_cursor(buffer)
  if not (client and Client.has_capability(client, "hoverProvider")) then
    return done({ goal = goal, diagnostics = diagnostics, supported = client and false or nil })
  end
  local params = { textDocument = Client.document(buffer), position = position }
  Client.request(client, "textDocument/hover", params, function(_, result)
    local hover
    if type(result) == "table" and result.contents then
      local lines = vim.lsp.util.convert_input_to_markdown_lines(result.contents)
      hover = vim.trim(table.concat(lines, "\n"))
    end
    done({ goal = goal, diagnostics = diagnostics, hover = hover, supported = false })
  end, buffer)
end

--- [goal] with its previous type, which `goalDiffs` puts on the entry of the
--- goal list.
local function with_previous(goal, goals)
  if not goal or goal.previous ~= nil then
    return goal
  end
  for _, listed in ipairs(goals and goals.goals or {}) do
    if listed.id == goal.id and listed.previous then
      goal = vim.tbl_extend("force", {}, goal, { previous = listed.previous })
    end
  end
  return goal
end

--- What the infoview shows for [reply]. A command's result stays while the
--- cursor stays in the goal [previous] of the same document.
local function shown_state(buffer, reply, previous)
  local goals = Goals.state(buffer)
  local checked = goals and not goals.lexical and goals.goals or nil
  local goal = with_previous(reply.goal, goals)
  local uri = vim.uri_from_bufnr(buffer)
  local keep_result = previous and goal and previous.id == goal.id and view.state.uri == uri
  return {
    uri = uri,
    goal = goal,
    term = reply.term,
    diagnostics = reply.diagnostics or {},
    messages = reply.messages or {},
    hover = reply.hover,
    supported = reply.supported,
    goal_count = checked and #checked,
    all_goals = checked,
    result = keep_result and view.state.result or nil,
  }
end

--- Queries the server for the cursor position of the current window, which
--- shows [buffer], and redraws. [done] receives the drawn document. Only the
--- newest reply is drawn; a newer update calls the [done] of the updates it
--- superseded with its own document.
function M.update(buffer, done)
  buffer = buffer or vim.api.nvim_get_current_buf()
  local cursor = vim.api.nvim_win_get_cursor(0)
  local position = Utf16.position(buffer, cursor[1] - 1, cursor[2])
  local client = Client.get(buffer)
  view.generation = view.generation + 1
  local generation = view.generation
  view.waiting = view.waiting or {}
  if done then
    table.insert(view.waiting, done)
  end
  local previous_goal = view.state.goal
  local function current()
    if generation ~= view.generation then
      return false
    end
    if not vim.api.nvim_buf_is_valid(buffer) then
      view.waiting = {}
      return false
    end
    return true
  end
  local function apply(reply)
    if not current() then
      return
    end
    local waiting = view.waiting
    view.waiting = {}
    view.source = buffer
    view.state = shown_state(buffer, reply, previous_goal)
    local document = M.draw()
    for _, callback in ipairs(waiting) do
      callback(document)
    end
  end
  if client and Client.supports(client, "infoview") then
    local params = { textDocument = Client.document(buffer), position = position }
    Client.request(client, "ag2o/infoview", params, function(err, result)
      if err or type(result) ~= "table" then
        if not current() then
          return
        end
        return fallback(buffer, client, position, apply)
      end
      apply(result)
    end, buffer)
  else
    fallback(buffer, client, position, apply)
  end
end

-- Whether the server's browser infoview is open; the cursor is then sent
-- to the server as `ag2o/cursor`.
M.browser_active = false

--- Tells the server's browser infoview where the cursor of [buffer] is.
function M.send_cursor(buffer)
  local client = Client.get(buffer)
  if client then
    local cursor = vim.api.nvim_win_get_cursor(0)
    Client.notify(client, "ag2o/cursor", {
      textDocument = Client.document(buffer),
      position = Utf16.position(buffer, cursor[1] - 1, cursor[2]),
    })
  end
end

--- Opens the infoview `ag2o lsp` serves in a browser. The server answers
--- with `window/showDocument`, which Neovim opens with `vim.ui.open`.
function M.open_browser(buffer, done)
  buffer = buffer or vim.api.nvim_get_current_buf()
  local client = Client.get(buffer)
  if not (client and Client.supports(client, "ag2o.openInfoview")) then
    return vim.notify("ag2o: this server does not serve the browser infoview", vim.log.levels.WARN)
  end
  local params = {
    command = "ag2o.openInfoview",
    arguments = { { uri = vim.uri_from_bufnr(buffer), version = Client.version(buffer) } },
  }
  Client.request(client, "workspace/executeCommand", params, function(err)
    if err then
      vim.notify("ag2o: " .. (err.message or "the browser infoview did not open"), vim.log.levels.ERROR)
    else
      M.browser_active = true
      if vim.api.nvim_buf_is_valid(buffer) and vim.api.nvim_get_current_buf() == buffer then
        M.send_cursor(buffer)
      end
    end
    if done then
      done(err)
    end
  end, buffer)
end

--- Schedules an update after the configured debounce delay.
function M.schedule(buffer)
  if M.browser_active then
    vim.schedule(function()
      if vim.api.nvim_buf_is_valid(buffer) and vim.api.nvim_get_current_buf() == buffer then
        M.send_cursor(buffer)
      end
    end)
  end
  local automatic = options.auto_open and not view.dismissed
  if not (M.is_open() or automatic) then
    return
  end
  view.timer = view.timer or vim.uv.new_timer()
  view.timer:stop()
  view.timer:start(options.debounce, 0, vim.schedule_wrap(function()
    if vim.api.nvim_buf_is_valid(buffer) and vim.api.nvim_get_current_buf() == buffer then
      if automatic and not M.is_open() then
        M.open()
      end
      M.update(buffer)
    end
  end))
end

return M
