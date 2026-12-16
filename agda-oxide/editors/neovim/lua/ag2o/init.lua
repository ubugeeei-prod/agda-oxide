-- ag2o for Neovim: starts `ag2o lsp` for Agda buffers and adds the infoview,
-- goal decorations, interaction commands, Unicode input and completion.
--
--   require("ag2o").setup({ ... })   -- optional; defaults work unchanged
--
-- See README.md beside this plugin for options, keymaps and commands.

local Client = require("ag2o.client")
local Display = require("ag2o.display")
local Goals = require("ag2o.goals")
local Infoview = require("ag2o.infoview")
local Input = require("ag2o.input")

local M = {}

M.defaults = {
  -- The server command; a function returning an RPC client also works.
  cmd = { "ag2o", "lsp" },
  -- Extra `--include` directories passed to the server.
  include = {},
  -- Files whose directory is the project root.
  root_markers = { ".agda-lib", ".git" },
  -- Buffer-local keymaps under `<LocalLeader>`; false disables them. A
  -- key the user already mapped is left alone.
  keymaps = true,
  -- `]g` and `[g` move between goals when they are free.
  goal_motions = true,
  -- Unicode input with the `\` leader.
  input = true,
  -- Standard LSP features enabled when the server advertises them.
  inlay_hints = true,
  code_lens = true,
  completion = true,
  infoview = {},
  goals = {},
  -- Called as on_attach(client, buffer) after ag2o's own setup.
  on_attach = nil,
  capabilities = nil,
}

M.config = vim.deepcopy(M.defaults)

-- The keymaps under `<LocalLeader>`: suffix, action, description.
M.keymaps = {
  { "l", "load", "load (check) the file" },
  { ",", "goal_type_and_context", "goal type and context" },
  { "<Space>", "give", "give" },
  { "r", "refine", "refine" },
  { "c", "case_split", "case split" },
  { "d", "infer_type", "infer type" },
  { "n", "normalize", "normalize" },
  { "a", "auto", "give the cheapest proof search fill" },
  { "s", "solve_one", "solve: give the only fill" },
  { "p", "fills", "choose a proof search fill" },
  { "e", "elaborate_and_give", "elaborate and give" },
  { "f", "next_goal", "next goal" },
  { "b", "previous_goal", "previous goal" },
  { "?", "goals", "list goals" },
  { "i", "infoview", "toggle the infoview" },
  { "u", "symbols", "insert a Unicode symbol" },
  { "w", "browser", "open the browser infoview" },
}

-- Every action by name, shared by keymaps and `:Ag2o`.
M.actions = {
  load = function()
    require("ag2o.commands").load()
  end,
  next_goal = function()
    Goals.jump(vim.api.nvim_get_current_buf(), 1)
  end,
  previous_goal = function()
    Goals.jump(vim.api.nvim_get_current_buf(), -1)
  end,
  goals = function()
    require("ag2o.picker").goals()
  end,
  symbols = function()
    require("ag2o.picker").symbols()
  end,
  infoview = function()
    Infoview.toggle()
    if Infoview.is_open() then
      Infoview.update(vim.api.nvim_get_current_buf())
    end
  end,
  fills = function()
    require("ag2o.commands").fills()
  end,
  browser = function()
    Infoview.open_browser()
  end,
  restart = function()
    for _, client in ipairs(vim.lsp.get_clients({ name = Client.name })) do
      Client.stop(client)
    end
    vim.defer_fn(function()
      vim.cmd("edit")
    end, 200)
  end,
}
for _, name in ipairs({ "give", "refine", "case_split", "infer_type", "normalize", "auto", "solve_one", "elaborate_and_give", "goal_type_and_context" }) do
  M.actions[name] = function(options)
    require("ag2o.commands").run(name, options)
  end
end

-- Maps [lhs] in [buffer] unless the user already mapped it, globally or in
-- the buffer: ag2o never shadows an existing mapping.
local function map_free(buffer, lhs, rhs, description)
  local existing = vim.fn.maparg(lhs, "n", false, true)
  if type(existing) == "table" and existing.lhs ~= nil and existing.buffer ~= 1 then
    return false
  end
  if type(existing) == "table" and existing.buffer == 1 and not (existing.desc or ""):match("^ag2o: ") then
    return false
  end
  vim.keymap.set("n", lhs, rhs, { buffer = buffer, silent = true, desc = "ag2o: " .. description })
  return true
end

local function map_keys(buffer)
  for _, entry in ipairs(M.keymaps) do
    map_free(buffer, "<LocalLeader>" .. entry[1], function()
      M.actions[entry[2]]()
    end, entry[3])
  end
  if M.config.goal_motions then
    map_free(buffer, "]g", M.actions.next_goal, "next goal")
    map_free(buffer, "[g", M.actions.previous_goal, "previous goal")
  end
end

local function root_dir(buffer)
  local markers = M.config.root_markers
  local root = vim.fs.root(buffer, function(name)
    for _, marker in ipairs(markers) do
      if name == marker or (marker:sub(1, 1) == "." and name:sub(-#marker) == marker) then
        return true
      end
    end
    return false
  end)
  return root or vim.fs.dirname(vim.api.nvim_buf_get_name(buffer))
end

local function command(config)
  if type(config.cmd) == "function" then
    return config.cmd
  end
  local cmd = vim.deepcopy(config.cmd)
  for _, directory in ipairs(config.include or {}) do
    vim.list_extend(cmd, { "--include", directory })
  end
  return cmd
end

local function buffer_for(uri)
  local buffer = vim.uri_to_bufnr(uri)
  return vim.api.nvim_buf_is_loaded(buffer) and buffer or nil
end

M.handlers = {
  ["ag2o/didCheck"] = function(_, params)
    local buffer = params and params.uri and buffer_for(params.uri)
    if buffer then
      Goals.refresh(buffer, function()
        if vim.api.nvim_get_current_buf() == buffer then
          Infoview.schedule(buffer)
        end
      end)
    end
  end,
}

local function enable_standard_features(client, buffer)
  local config = M.config
  if config.inlay_hints and Client.has_capability(client, "inlayHintProvider") then
    pcall(vim.lsp.inlay_hint.enable, true, { bufnr = buffer })
  end
  if config.code_lens and Client.has_capability(client, "codeLensProvider") then
    if vim.fn.has("nvim-0.12") == 1 then
      pcall(vim.lsp.codelens.enable, true, { bufnr = buffer })
    else
      pcall(vim.lsp.codelens.refresh, { bufnr = buffer })
      vim.api.nvim_create_autocmd({ "BufEnter", "InsertLeave", "BufWritePost" }, {
        group = vim.api.nvim_create_augroup("ag2o_codelens_" .. buffer, { clear = true }),
        buffer = buffer,
        callback = function()
          pcall(vim.lsp.codelens.refresh, { bufnr = buffer })
        end,
      })
    end
  end
  if config.completion and vim.lsp.completion and Client.has_capability(client, "completionProvider") then
    -- A completion plugin already shows LSP items as the user types.
    local plugin = package.loaded["cmp"] ~= nil or package.loaded["blink.cmp"] ~= nil
    pcall(vim.lsp.completion.enable, true, client.id, buffer, { autotrigger = not plugin })
  end
end

local function fetch_abbreviations(client, buffer)
  if not (M.config.input and Client.supports(client, "abbreviations")) then
    return
  end
  Client.request(client, "ag2o/abbreviations", {}, function(err, result)
    if not err and type(result) == "table" and type(result.abbreviations) == "table" then
      Input.set_table(result.abbreviations, result.leader)
    end
  end, buffer)
end

--- Sets up ag2o for [buffer] once its client is attached.
function M.on_attach(client, buffer)
  enable_standard_features(client, buffer)
  fetch_abbreviations(client, buffer)
  Goals.refresh(buffer, function()
    Infoview.schedule(buffer)
  end)
  if M.config.on_attach then
    M.config.on_attach(client, buffer)
  end
end

--- Starts or reuses the server for [buffer] and installs the buffer's
--- keymaps, input method and cursor tracking.
function M.attach(buffer)
  buffer = buffer or vim.api.nvim_get_current_buf()
  if vim.b[buffer].ag2o_attached then
    return
  end
  vim.b[buffer].ag2o_attached = true
  local config = M.config
  local capabilities = config.capabilities or vim.lsp.protocol.make_client_capabilities()
  capabilities.experimental = vim.tbl_extend("force", capabilities.experimental or {}, { ag2o = { version = 1 } })
  vim.lsp.start({
    name = Client.name,
    cmd = command(config),
    root_dir = root_dir(buffer),
    capabilities = capabilities,
    handlers = M.handlers,
    on_attach = M.on_attach,
  }, { bufnr = buffer })
  if config.keymaps then
    map_keys(buffer)
  end
  if config.input then
    Input.attach(buffer)
  end
  vim.bo[buffer].completefunc = "v:lua.require'ag2o.completion'.completefunc"
  local group = vim.api.nvim_create_augroup("ag2o_buffer_" .. buffer, { clear = true })
  vim.api.nvim_create_autocmd({ "CursorMoved", "CursorMovedI" }, {
    group = group,
    buffer = buffer,
    callback = function()
      Infoview.schedule(buffer)
    end,
  })
  vim.api.nvim_create_autocmd({ "TextChanged", "InsertLeave" }, {
    group = group,
    buffer = buffer,
    callback = function()
      local state = Goals.state(buffer)
      if not state or state.lexical then
        Goals.refresh(buffer)
      end
    end,
  })
  vim.api.nvim_create_autocmd({ "BufUnload", "BufWipeout" }, {
    group = group,
    buffer = buffer,
    callback = function()
      Goals.forget(buffer)
    end,
  })
end

--- A short status for the statusline: `?3` with three open goals, `✓`
--- when the checked buffer has none, and the empty string otherwise. Use
--- `%{v:lua.require'ag2o'.statusline()}` in 'statusline'.
function M.statusline(buffer)
  local state = Goals.state(buffer or vim.api.nvim_get_current_buf())
  if not state or state.lexical then
    return ""
  end
  return #state.goals == 0 and "✓" or ("?" .. #state.goals)
end

--- Merges [options] into the configuration. Calling it is optional.
function M.setup(options)
  M.config = vim.tbl_deep_extend("force", vim.deepcopy(M.defaults), options or {})
  Infoview.configure(M.config.infoview)
  Goals.configure(M.config.goals)
  Display.setup_highlights()
  local ok, cmp = pcall(require, "cmp")
  if ok and type(cmp.register_source) == "function" then
    pcall(cmp.register_source, "ag2o", require("ag2o.cmp").new())
  end
end

return M
