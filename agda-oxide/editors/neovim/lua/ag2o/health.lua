-- `:checkhealth ag2o`: the Neovim version, the server executable, the
-- attached client and the protocol features it advertises, the Unicode
-- table and the optional completion plugins.

local Client = require("ag2o.client")

local M = {}

local health = vim.health

local capabilities = {
  "hoverProvider",
  "inlayHintProvider",
  "codeLensProvider",
  "completionProvider",
  "codeActionProvider",
  "semanticTokensProvider",
}

local function check_editor()
  health.start("ag2o: editor")
  if vim.fn.has("nvim-0.10") == 1 then
    health.ok("Neovim " .. tostring(vim.version()))
  else
    health.error("Neovim 0.10 or later is required")
  end
end

local function check_executable(executable)
  local path = vim.fn.exepath(executable)
  if path == "" then
    health.error(executable .. " is not on PATH", { "Install ag2o and run `ag2o editor setup neovim`", "or set `cmd` in require('ag2o').setup()" })
    return
  end
  health.ok(executable .. " found at " .. path)
  local ok, result = pcall(vim.system, { path, "--version" }, { text = true })
  local done = ok and result:wait(3000)
  if done and done.code == 0 then
    health.ok("version: " .. vim.trim(done.stdout))
  else
    health.warn("`" .. executable .. " --version` did not answer")
  end
end

local function check_client(client)
  local extension = Client.extension(client)
  if extension then
    health.ok(string.format("client %d speaks the ag2o protocol, version %s", client.id, tostring(extension.version)))
    health.info("infoview: " .. tostring(Client.supports(client, "infoview")))
    health.info("commands: " .. table.concat(extension.commands or {}, ", "))
  else
    health.warn(string.format("client %d advertises no ag2o protocol: goals and commands fall back to plain LSP", client.id))
  end
  for _, capability in ipairs(capabilities) do
    health.info(capability .. ": " .. tostring(Client.has_capability(client, capability)))
  end
end

local function check_server()
  health.start("ag2o: server")
  local cmd = require("ag2o").config.cmd
  if type(cmd) == "function" then
    health.info("the server is an in-process function")
  else
    check_executable(cmd[1])
  end
  local clients = vim.lsp.get_clients({ name = Client.name })
  if #clients == 0 then
    health.info("no ag2o client is running; open an .agda file to start one")
  end
  for _, client in ipairs(clients) do
    check_client(client)
  end
end

local function check_input()
  health.start("ag2o: input and completion")
  local Input = require("ag2o.input")
  if vim.tbl_isempty(Input.table().abbreviations) then
    Input.load_bundled()
  end
  local count = vim.tbl_count(Input.table().abbreviations)
  if count > 0 then
    health.ok(string.format("%d abbreviations with leader %s", count, Input.table().leader))
  else
    health.error("the abbreviation table is missing: abbreviations.json was not installed")
  end
  for _, plugin in ipairs({ "cmp", "blink.cmp" }) do
    if pcall(require, plugin) then
      health.info(plugin .. " found; the ag2o source is available")
    end
  end
end

function M.check()
  check_editor()
  check_server()
  check_input()
end

return M
