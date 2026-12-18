local H = require("harness")
local Stub = require("stub_server")
local Goals = require("ag2o.goals")
local Infoview = require("ag2o.infoview")

local source = {
  "module A where",
  "open import Agda.Builtin.Nat using (Nat; suc)",
  "f : Nat → Nat",
  "f n = {! suc n !}",
  "g : Nat",
  "g = ?",
}

local function goal_range(row, from, to)
  return { start = { line = row, character = from }, ["end"] = { line = row, character = to } }
end

local goals = {
  {
    id = "0",
    range = goal_range(3, 6, 17),
    type = { text = "Nat", spans = { { start = 0, ["end"] = 3, kind = "datatype", definition = { uri = "file:///Builtin.agda", range = goal_range(0, 5, 8) } } } },
    context = { { name = "n", type = { text = "Nat" }, kind = "local" } },
  },
  { id = "1", range = goal_range(5, 4, 5), type = { text = "Nat" }, context = {} },
}

local function open_buffer(stub)
  local directory = vim.fn.tempname()
  vim.fn.mkdir(directory, "p")
  local path = directory .. "/A.agda"
  vim.fn.writefile(source, path)
  require("ag2o").setup({ cmd = stub.cmd, infoview = { debounce = 1 } })
  vim.cmd("edit " .. vim.fn.fnameescape(path))
  local buffer = vim.api.nvim_get_current_buf()
  H.wait_for(function()
    return require("ag2o.client").get(buffer) ~= nil and Goals.state(buffer) ~= nil
  end, "the client to attach and fetch goals")
  return buffer
end

local function close_all()
  Infoview.close()
  for _, client in ipairs(vim.lsp.get_clients()) do
    require("ag2o.client").stop(client)
  end
  vim.cmd("silent! %bwipeout!")
end

H.describe("ag2o client session", function(it)
  it("should detect the agda filetype for Agda and literate Markdown files", function()
    H.assert_eq("agda", vim.filetype.match({ filename = "A.agda" }))
    H.assert_eq("agda", vim.filetype.match({ filename = "A.lagda.md" }))
  end)

  it("should discard a late infoview reply after wiping its source", function()
    local replied, drawn = false, false
    local stub = Stub.new(Stub.ag2o_capabilities(), {
      ["ag2o/goals"] = function()
        return { version = 0, goals = {} }
      end,
      ["ag2o/infoview"] = function()
        replied = true
        return { version = 0, diagnostics = {}, messages = {} }
      end,
    })
    local buffer = open_buffer(stub)
    replied = false
    Infoview.update(buffer, function()
      drawn = true
    end)
    vim.api.nvim_buf_delete(buffer, { force = true })
    H.wait_for(function()
      return replied
    end, "the late infoview reply")
    H.assert_true(Infoview.source() ~= buffer)
    H.assert_true(not drawn)
    close_all()
  end)

  it("should decorate goals with their types and follow the cursor in the infoview", function()
    local stub = Stub.new(Stub.ag2o_capabilities(), {
      ["ag2o/goals"] = function()
        return { version = 0, goals = goals }
      end,
      ["ag2o/infoview"] = function(params)
        local goal = params.position.line == 3 and goals[1] or nil
        return { version = 0, goal = goal, diagnostics = {}, messages = {} }
      end,
    })
    local buffer = open_buffer(stub)
    H.assert_eq({ version = 1 }, stub.requests[1].params.capabilities.experimental.ag2o)
    H.wait_for(function()
      return #Goals.list(buffer) == 2
    end, "goals")
    local marks = vim.api.nvim_buf_get_extmarks(buffer, Goals.namespace, 0, -1, { details = true })
    local virtual = {}
    for _, mark in ipairs(marks) do
      if mark[4].virt_text then
        virtual[#virtual + 1] = mark[4].virt_text[1][1] .. mark[4].virt_text[2][1]
      end
    end
    H.assert_eq({ " ?0 : Nat", " ?1 : Nat" }, virtual)
    H.assert_eq("?2", require("ag2o").statusline(buffer))

    vim.api.nvim_win_set_cursor(0, { 4, 10 })
    H.assert_eq("0", Goals.at_cursor(buffer).id)
    local drawn
    Infoview.open()
    Infoview.update(buffer, function(document)
      drawn = document
    end)
    H.wait_for(function()
      return drawn ~= nil
    end, "the infoview")
    H.assert_eq({ "Goal ?0 · 4:7", "  n : Nat", "  ────────────────────────", "  ⊢ Nat" }, drawn.lines)
    H.assert_eq(4, vim.api.nvim_buf_line_count(vim.api.nvim_win_get_buf(Infoview.open())))
    local positions = vim.tbl_map(function(request)
      return request.params.position
    end, stub.sent("ag2o/infoview"))
    H.assert_true(vim.iter(positions):any(function(position)
      return vim.deep_equal(position, { line = 3, character = 10 })
    end), "the infoview asked for the cursor position")

    Goals.jump(buffer, 1)
    H.assert_eq({ 6, 4 }, vim.api.nvim_win_get_cursor(0))
    Goals.jump(buffer, 1)
    H.assert_eq({ 4, 6 }, vim.api.nvim_win_get_cursor(0))
    Goals.jump(buffer, -1)
    H.assert_eq({ 6, 4 }, vim.api.nvim_win_get_cursor(0))
    close_all()
  end)

  it("should show the previous type the goal list carries", function()
    local listed = vim.deepcopy(goals)
    listed[1].previous = { text = "Bool" }
    local capabilities = Stub.ag2o_capabilities()
    capabilities.experimental.ag2o.goalDiffs = true
    local stub = Stub.new(capabilities, {
      ["ag2o/goals"] = function()
        return { version = 0, goals = listed }
      end,
      ["ag2o/infoview"] = function()
        return { version = 0, goal = goals[1], diagnostics = {}, messages = {} }
      end,
    })
    local buffer = open_buffer(stub)
    H.wait_for(function()
      return #Goals.list(buffer) == 2
    end, "goals")
    vim.api.nvim_win_set_cursor(0, { 4, 8 })
    local drawn
    Infoview.update(buffer, function(document)
      drawn = document
    end)
    H.wait_for(function()
      return drawn ~= nil
    end, "the infoview")
    H.assert_eq({ "  ⊢ Nat", "  ⊢ Bool" }, { drawn.lines[4], drawn.lines[5] })
    close_all()
  end)

  it("should give the hole contents and apply the server's edit", function()
    local stub
    stub = Stub.new(Stub.ag2o_capabilities(), {
      ["ag2o/goals"] = function()
        return { version = 0, goals = goals }
      end,
      ["ag2o/infoview"] = function()
        return { version = 0, diagnostics = {}, messages = {} }
      end,
      ["workspace/executeCommand"] = function(params)
        local argument = params.arguments[1]
        local edit = {
          documentChanges = {
            {
              textDocument = { uri = argument.uri, version = argument.version },
              edits = { { range = goals[1].range, newText = "(" .. argument.expression .. ")" } },
            },
          },
        }
        local result = stub.server_request("workspace/applyEdit", { edit = edit })
        return result
      end,
    })
    local buffer = open_buffer(stub)
    vim.api.nvim_win_set_cursor(0, { 4, 8 })
    local reply
    require("ag2o.commands").run("give", {
      done = function(_, result)
        reply = result
      end,
    })
    H.wait_for(function()
      return reply ~= nil
    end, "the give reply")
    local command = stub.sent("workspace/executeCommand")[1].params
    H.assert_eq("ag2o.give", command.command)
    H.assert_eq({ uri = vim.uri_from_bufnr(buffer), version = command.arguments[1].version, goal = "0", expression = "suc n" }, command.arguments[1])
    H.assert_eq({ applied = true }, reply)
    H.assert_eq("f n = (suc n)", vim.api.nvim_buf_get_lines(buffer, 3, 4, false)[1])
    close_all()
  end)

  it("should offer the proof search's fills and give the chosen one", function()
    local capabilities = Stub.ag2o_capabilities()
    capabilities.experimental.ag2o.synthesis = true
    local stub = Stub.new(capabilities, {
      ["ag2o/goals"] = function()
        return { version = 0, goals = goals }
      end,
      ["ag2o/infoview"] = function()
        return { version = 0, diagnostics = {}, messages = {} }
      end,
      ["ag2o/fills"] = function()
        return { version = 0, fills = { { text = "n", replacement = "n", cost = 0 }, { text = "suc n", replacement = "(suc n)", cost = 3 } } }
      end,
      ["workspace/executeCommand"] = function()
        return { applied = true }
      end,
    })
    open_buffer(stub)
    vim.api.nvim_win_set_cursor(0, { 4, 8 })
    local select = vim.ui.select
    local offered
    vim.ui.select = function(items, options, choose)
      offered = vim.tbl_map(options.format_item, items)
      choose(items[2])
    end
    local done = false
    require("ag2o.commands").fills(function()
      done = true
    end)
    H.wait_for(function()
      return done
    end, "the give")
    vim.ui.select = select
    H.assert_eq({ "n  (cost 0)", "suc n  (cost 3)" }, offered)
    local argument = stub.sent("workspace/executeCommand")[1].params.arguments[1]
    H.assert_eq({ "ag2o.give", "suc n", "0" }, { stub.sent("workspace/executeCommand")[1].params.command, argument.expression, argument.goal })
    H.assert_eq({ line = 3, character = 8 }, stub.sent("ag2o/fills")[1].params.position)
    close_all()
  end)

  it("should show a query command's result in the infoview", function()
    local stub = Stub.new(Stub.ag2o_capabilities(), {
      ["ag2o/goals"] = function()
        return { version = 0, goals = goals }
      end,
      ["ag2o/infoview"] = function()
        return { version = 0, goal = goals[1], diagnostics = {}, messages = {} }
      end,
      ["workspace/executeCommand"] = function()
        return { result = { text = "Nat → Nat" } }
      end,
    })
    open_buffer(stub)
    vim.api.nvim_win_set_cursor(0, { 4, 8 })
    local done = false
    require("ag2o.commands").run("infer_type", {
      expression = "suc",
      done = function()
        done = true
      end,
    })
    H.wait_for(function()
      return done
    end, "the infer reply")
    local lines = Infoview.rendered().lines
    H.assert_contains("Inferred type", table.concat(lines, "\n"))
    H.assert_contains("  Nat → Nat", table.concat(lines, "\n"))
    H.assert_eq("suc", stub.sent("workspace/executeCommand")[1].params.arguments[1].expression)
    close_all()
  end)

  it("should refresh goals when the server reports a check", function()
    local count = 0
    local stub = Stub.new(Stub.ag2o_capabilities(), {
      ["ag2o/goals"] = function()
        count = count + 1
        return { version = count, goals = count == 1 and goals or { goals[2] } }
      end,
      ["ag2o/infoview"] = function()
        return { version = 0, diagnostics = {}, messages = {} }
      end,
    })
    local buffer = open_buffer(stub)
    H.wait_for(function()
      return #Goals.list(buffer) == 2
    end, "first goals")
    stub.notify("ag2o/didCheck", { uri = vim.uri_from_bufnr(buffer), version = 2, goalCount = 1 })
    H.wait_for(function()
      return #Goals.list(buffer) == 1
    end, "refreshed goals")
    close_all()
  end)

  it("should install the server's abbreviation table when it is advertised", function()
    local capabilities = Stub.ag2o_capabilities()
    capabilities.experimental.ag2o.abbreviations = true
    local stub = Stub.new(capabilities, {
      ["ag2o/goals"] = function()
        return { version = 0, goals = {} }
      end,
      ["ag2o/abbreviations"] = function()
        return { leader = "\\", abbreviations = { zz = "ℤ" } }
      end,
    })
    open_buffer(stub)
    H.wait_for(function()
      return require("ag2o.input").lookup("zz") == "ℤ"
    end, "the server table")
    require("ag2o.input").load_bundled()
    close_all()
  end)

  it("should ignore an unknown protocol version", function()
    local capabilities = Stub.ag2o_capabilities()
    capabilities.experimental.ag2o.version = 2
    local stub = Stub.new(capabilities, {})
    local buffer = open_buffer(stub)
    H.assert_eq(0, #stub.sent("ag2o/goals"))
    H.assert_true(Goals.state(buffer).lexical)
    close_all()
  end)

  it("should open the browser infoview and then send the cursor", function()
    local capabilities = Stub.ag2o_capabilities()
    table.insert(capabilities.experimental.ag2o.commands, "ag2o.openInfoview")
    local stub = Stub.new(capabilities, {
      ["ag2o/goals"] = function()
        return { version = 0, goals = goals }
      end,
      ["ag2o/infoview"] = function()
        return { version = 0, diagnostics = {}, messages = {} }
      end,
      ["workspace/executeCommand"] = function()
        return vim.NIL
      end,
    })
    local buffer = open_buffer(stub)
    vim.api.nvim_win_set_cursor(0, { 3, 4 })
    local opened = false
    Infoview.open_browser(buffer, function()
      opened = true
    end)
    H.wait_for(function()
      return opened
    end, "the command")
    H.assert_eq("ag2o.openInfoview", stub.sent("workspace/executeCommand")[1].params.command)
    local function cursor_notes()
      return vim.tbl_filter(function(note)
        return note.method == "ag2o/cursor"
      end, stub.notifications)
    end
    H.assert_eq({ line = 2, character = 4 }, cursor_notes()[1].params.position)
    vim.api.nvim_win_set_cursor(0, { 4, 2 })
    Infoview.schedule(buffer)
    H.wait_for(function()
      return #cursor_notes() >= 2
    end, "a second cursor notification")
    H.assert_eq({ line = 3, character = 2 }, cursor_notes()[#cursor_notes()].params.position)
    Infoview.browser_active = false
    close_all()
  end)

  it("should fall back to lexical goals and hover without the protocol", function()
    local stub = Stub.new({ textDocumentSync = { openClose = true, change = 2 }, hoverProvider = true }, {
      ["textDocument/hover"] = function()
        return { contents = { kind = "plaintext", value = "f : Nat → Nat" } }
      end,
    })
    local buffer = open_buffer(stub)
    H.assert_eq(0, #stub.sent("ag2o/goals"))
    H.assert_eq(2, #Goals.list(buffer))
    H.assert_true(Goals.state(buffer).lexical)
    vim.api.nvim_win_set_cursor(0, { 4, 8 })
    local drawn
    Infoview.update(buffer, function(document)
      drawn = document
    end)
    H.wait_for(function()
      return drawn ~= nil
    end, "the fallback infoview")
    H.assert_contains("f : Nat → Nat", table.concat(drawn.lines, "\n"))
    H.assert_contains("Goal ?0", drawn.lines[1])
    close_all()
  end)
end)

H.describe("ag2o keymaps", function(it)
  it("should keep standard motions and the user's own mappings", function()
    vim.g.maplocalleader = ","
    vim.keymap.set("n", ",l", "<Cmd>let g:user_mapping = 1<CR>")
    local stub = Stub.new(Stub.ag2o_capabilities(), {
      ["ag2o/goals"] = function()
        return { version = 0, goals = goals }
      end,
      ["ag2o/infoview"] = function()
        return { version = 0, diagnostics = {}, messages = {} }
      end,
    })
    local buffer = open_buffer(stub)
    H.assert_eq("<Cmd>let g:user_mapping = 1<CR>", vim.fn.maparg(",l", "n"))
    H.assert_true(vim.fn.maparg(",r", "n", false, true).buffer == 1, "free keys are mapped in the buffer")
    for _, key in ipairs({ "w", "b", "e", "<C-Right>", "<C-Left>", "<S-Right>", "<M-b>", "<M-f>", "0", "$", "j", "k" }) do
      H.assert_eq({}, vim.fn.maparg(key, "n", false, true), key .. " stays unmapped")
    end
    vim.api.nvim_win_set_cursor(0, { 3, 0 })
    vim.cmd("normal! w")
    H.assert_eq({ 3, 2 }, vim.api.nvim_win_get_cursor(0), "w moves by Vim words")
    vim.cmd("normal! ww")
    H.assert_eq({ 3, 8 }, vim.api.nvim_win_get_cursor(0), "a Unicode arrow is its own word")
    vim.api.nvim_feedkeys(vim.api.nvim_replace_termcodes("A x<C-Left><C-Left>y<Esc>", true, false, true), "xt", false)
    H.assert_eq("f : Nat → yNat x", vim.api.nvim_buf_get_lines(buffer, 2, 3, false)[1])
    vim.keymap.del("n", ",l")
    vim.g.maplocalleader = nil
    close_all()
  end)
end)
