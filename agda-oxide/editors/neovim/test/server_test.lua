-- The client against the real `ag2o lsp` named by AG2O. Without AG2O the
-- suite reports itself skipped; the Dune `editors` alias always sets it.

local H = require("harness")

local executable = os.getenv("AG2O")
if not executable or executable == "" then
  io.stdout:write("server_test: skipped, AG2O is not set\n")
  return
end
executable = vim.fn.fnamemodify(executable, ":p")

local Client = require("ag2o.client")
local Goals = require("ag2o.goals")
local Infoview = require("ag2o.infoview")

local source = {
  "module Server where",
  "",
  "open import Agda.Builtin.Nat using (Nat; suc; zero)",
  "",
  "double : Nat → Nat",
  "double zero = zero",
  "double (suc n) = suc (suc (double n))",
  "",
  "hole : Nat → Nat",
  "hole n = ?",
}

H.describe("ag2o client with the real server", function(it)
  local directory = vim.fn.tempname()
  vim.fn.mkdir(directory, "p")
  local path = directory .. "/Server.agda"
  vim.fn.writefile(source, path)
  require("ag2o").setup({ cmd = { executable, "lsp" }, infoview = { debounce = 1 } })
  vim.cmd("edit " .. vim.fn.fnameescape(path))
  local buffer = vim.api.nvim_get_current_buf()

  it("should start the server and negotiate the protocol", function()
    H.wait_for(function()
      local client = Client.get(buffer)
      return client ~= nil and client.initialized and Goals.state(buffer) ~= nil
    end, "the server", 20000)
    local client = Client.get(buffer)
    local extension = Client.extension(client)
    H.assert_true(extension ~= nil, "the server advertises experimental.ag2o version 1")
    H.assert_eq(1, extension.version)
  end)

  it("should install the server's abbreviation table", function()
    local client = Client.get(buffer)
    if not Client.supports(client, "abbreviations") then
      return
    end
    H.wait_for(function()
      local table = require("ag2o.input").table()
      return table.abbreviations["bN"] == "ℕ" and table.abbreviations["to"] == "→"
    end, "the table")
  end)

  it("should publish the unsolved goal as a diagnostic", function()
    H.wait_for(function()
      return #vim.diagnostic.get(buffer) > 0
    end, "diagnostics", 20000)
    local diagnostic = vim.diagnostic.get(buffer)[1]
    H.assert_eq(9, diagnostic.lnum)
  end)

  it("should hover a name with its type", function()
    local client = Client.get(buffer)
    local reply
    Client.request(client, "textDocument/hover", {
      textDocument = Client.document(buffer),
      position = { line = 6, character = 22 },
    }, function(err, result)
      reply = { err = err, result = result }
    end, buffer)
    H.wait_for(function()
      return reply ~= nil
    end, "hover", 10000)
    H.assert_eq(nil, reply.err)
    local text = vim.lsp.util.convert_input_to_markdown_lines(reply.result.contents)
    H.assert_contains("Nat → Nat", table.concat(text, "\n"))
  end)

  it("should list the hole and show it in the infoview when the server serves goals", function()
    local client = Client.get(buffer)
    if not Client.supports(client, "infoview") then
      return
    end
    local listed
    Goals.refresh(buffer, function(goals)
      listed = goals
    end)
    H.wait_for(function()
      return listed ~= nil
    end, "goals", 10000)
    H.assert_eq(1, #listed)
    H.assert_eq("Nat", require("ag2o.display").text(listed[1].type))
    vim.api.nvim_win_set_cursor(0, { 10, 9 })
    local drawn
    Infoview.update(buffer, function(document)
      drawn = document
    end)
    H.wait_for(function()
      return drawn ~= nil
    end, "the infoview", 10000)
    H.assert_contains("n : Nat", table.concat(drawn.lines, "\n"))
    H.assert_contains("⊢ Nat", table.concat(drawn.lines, "\n"))
  end)

  Infoview.close()
  vim.cmd("silent! %bwipeout!")
end)
