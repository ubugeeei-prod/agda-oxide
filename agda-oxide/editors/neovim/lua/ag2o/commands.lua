-- Agda-mode interaction commands: each finds the goal under the cursor,
-- takes the expression from the hole or a prompt, and runs the matching
-- `ag2o.*` command through `workspace/executeCommand`. Edit commands apply
-- through the server's `workspace/applyEdit`; query commands show their
-- result in the infoview.

local Client = require("ag2o.client")
local Display = require("ag2o.display")
local Goals = require("ag2o.goals")

local M = {}

-- How each command takes its expression and reports its result.
-- `expression`: "none" sends none, "optional" sends the hole contents when
-- present, "required" prompts when the hole is empty. Protocol version 1
-- runs every command in a goal.
M.specs = {
  give = { command = "ag2o.give", expression = "required", goal = "required", prompt = "Give: ", edit = true },
  refine = { command = "ag2o.refine", expression = "optional", goal = "required", edit = true },
  -- An empty answer splits on nothing: the server binds the goal's arguments.
  case_split = { command = "ag2o.caseSplit", expression = "required", goal = "required", prompt = "Split on: ", edit = true, allow_empty = true },
  elaborate_and_give = { command = "ag2o.elaborateAndGive", expression = "required", goal = "required", prompt = "Elaborate and give: ", edit = true },
  auto = { command = "ag2o.auto", expression = "optional", goal = "required", edit = true },
  solve_one = { command = "ag2o.solveOne", expression = "none", goal = "required", edit = true },
  infer_type = { command = "ag2o.inferType", expression = "required", goal = "required", prompt = "Infer type of: ", title = "Inferred type" },
  normalize = { command = "ag2o.normalize", expression = "required", goal = "required", prompt = "Normalize: ", title = "Normal form", mode = "normalised" },
  goal_type_and_context = { command = "ag2o.goalTypeAndContext", expression = "none", goal = "required", title = "Goal type and context" },
}

-- Agda's prefix arguments: no count, one, two and three C-u.
M.modes = { [1] = "instantiated", [2] = "normalised", [3] = "headNormal" }

--- The `workspace/executeCommand` parameters for [name] with the fields of
--- [request]: `uri`, `version`, `goal`, `expression` and `count`.
function M.build(name, request)
  local spec = assert(M.specs[name], "unknown command " .. tostring(name))
  local argument = { uri = request.uri, version = request.version }
  if request.goal ~= nil then
    argument.goal = tostring(request.goal)
  end
  if spec.expression ~= "none" and request.expression and request.expression ~= "" then
    argument.expression = request.expression
  end
  local mode = M.modes[request.count or 0] or spec.mode
  if mode then
    argument.mode = mode
  end
  return { command = request.command or spec.command, arguments = { argument } }
end

local function report(message, level)
  vim.notify("ag2o: " .. message, level or vim.log.levels.WARN)
end

local function finish(name, buffer, err, result)
  local spec = M.specs[name]
  if err then
    return report(err.message or vim.inspect(err), vim.log.levels.ERROR)
  end
  if spec.edit then
    if type(result) == "table" and result.applied == false then
      report((result.failureReason or "the edit was not applied"), vim.log.levels.WARN)
    end
    Goals.refresh(buffer, function()
      require("ag2o.infoview").schedule(buffer)
    end)
  elseif type(result) == "table" and result.result then
    require("ag2o.infoview").show_result(spec.title, result.result)
  elseif result ~= nil and result ~= vim.NIL then
    require("ag2o.infoview").show_result(spec.title, { text = Display.text(result) })
  end
end

--- Sends [name] for [buffer] with [request] fields already resolved.
function M.execute(name, buffer, request, done)
  local client = Client.get(buffer)
  local spec = M.specs[name]
  if not client then
    return report("no language server is attached to this buffer")
  end
  local command = spec.command
  if not Client.supports(client, command) and spec.fallback and Client.supports(client, spec.fallback) then
    command = spec.fallback
  elseif not Client.supports(client, command) then
    return report(command .. " is not offered by this server")
  end
  request.command = command
  request.uri = request.uri or vim.uri_from_bufnr(buffer)
  request.version = request.version or Client.version(buffer)
  local params = M.build(name, request)
  Client.request(client, "workspace/executeCommand", params, function(err, result)
    finish(name, buffer, err, result)
    if done then
      done(err, result)
    end
  end, buffer)
end

--- Runs the interaction command [name] at the cursor. [options] may give
--- `expression` (skipping the hole and prompt) and `count` (the mode).
function M.run(name, options)
  options = options or {}
  local buffer = vim.api.nvim_get_current_buf()
  local spec = M.specs[name]
  local goal = options.goal or Goals.at_cursor(buffer)
  if spec.goal == "required" and not goal then
    return report("place the cursor in a goal")
  end
  local request = { goal = goal and goal.id, count = options.count or vim.v.count }
  local expression = options.expression
  if expression == nil and goal and spec.expression ~= "none" then
    expression = Goals.contents(buffer, goal)
  end
  if spec.expression == "required" and (expression == nil or expression == "") then
    return vim.ui.input({ prompt = spec.prompt }, function(input)
      if input and (input ~= "" or spec.allow_empty) then
        request.expression = input
        M.execute(name, buffer, request, options.done)
      end
    end)
  end
  request.expression = expression
  M.execute(name, buffer, request, options.done)
end

--- The picker line for a fill of `ag2o/fills`.
function M.fill_label(fill)
  return string.format("%s  (cost %s)", fill.text, tostring(fill.cost))
end

--- Lists the checked fills of the goal at the cursor (`ag2o/fills`) and
--- gives the chosen one through `ag2o.give`, so the server applies it.
function M.fills(done)
  local buffer = vim.api.nvim_get_current_buf()
  local client = Client.get(buffer)
  if not (client and Client.supports(client, "synthesis")) then
    return report("this server offers no proof search")
  end
  local goal = Goals.at_cursor(buffer)
  if not goal then
    return report("place the cursor in a goal")
  end
  local cursor = vim.api.nvim_win_get_cursor(0)
  local params = {
    textDocument = Client.document(buffer),
    position = require("ag2o.utf16").position(buffer, cursor[1] - 1, cursor[2]),
  }
  Client.request(client, "ag2o/fills", params, function(err, result)
    if err or type(result) ~= "table" then
      return report(err and err.message or "the search failed", vim.log.levels.ERROR)
    end
    local fills = result.fills or {}
    if #fills == 0 then
      local reason = result.error or (result.exhausted and "the search budget ran out") or "no checked fill"
      return report(reason, vim.log.levels.INFO)
    end
    vim.ui.select(fills, { prompt = "Fill goal ?" .. tostring(goal.id), kind = "ag2o.fill", format_item = M.fill_label }, function(fill)
      if fill then
        M.execute("give", buffer, { goal = goal.id, expression = fill.text }, done)
      end
    end)
  end, buffer)
end

--- Rechecks [buffer]: saves nothing, refreshes goals and the infoview.
function M.load(buffer)
  buffer = buffer or vim.api.nvim_get_current_buf()
  Goals.refresh(buffer, function(goals)
    local Infoview = require("ag2o.infoview")
    Infoview.open()
    Infoview.update(buffer)
    vim.notify(string.format("ag2o: %d goal%s", #goals, #goals == 1 and "" or "s"), vim.log.levels.INFO)
  end)
end

return M
