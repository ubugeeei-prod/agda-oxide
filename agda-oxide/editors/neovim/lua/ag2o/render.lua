-- Renders the infoview state as buffer lines, highlights, folds, definition
-- links and context entries. Rendering is pure so the headless tests can
-- check it without a window.

local Display = require("ag2o.display")

local M = {}

local severities = {
  [1] = { "✖", "Ag2oError" },
  [2] = { "▲", "Ag2oWarning" },
  [3] = { "●", "Ag2oInfo" },
  [4] = { "○", "Ag2oHint" },
}

local function position_label(range)
  if type(range) ~= "table" or type(range.start) ~= "table" then
    return ""
  end
  return string.format("%d:%d", range.start.line + 1, range.start.character + 1)
end

-- An accumulating document: lines plus marks in absolute rows.
local function new_document()
  local document = { lines = {}, marks = {}, folds = {}, links = {}, entries = {}, diffs = {} }

  function document.line(text, group)
    document.lines[#document.lines + 1] = text
    if group then
      document.marks[#document.marks + 1] = { row = #document.lines - 1, start = 0, finish = #text, group = group }
    end
    return #document.lines - 1
  end

  function document.display(display, prefix, indent)
    local laid = Display.lay_out(display, prefix, indent)
    local first = #document.lines
    for _, text in ipairs(laid.lines) do
      document.lines[#document.lines + 1] = text
    end
    for _, mark in ipairs(laid.marks) do
      mark.row = mark.row + first
      document.marks[#document.marks + 1] = mark
      if mark.definition then
        document.links[#document.links + 1] = mark
      end
    end
    return first, #document.lines - 1
  end

  function document.header(text)
    if #document.lines > 0 then
      document.line("")
    end
    return document.line(text, "Ag2oHeader")
  end

  return document
end

-- The previous snapshot of a goal: its type text and each entry's text.
local function snapshot(goal)
  local entries = {}
  for _, entry in ipairs(goal.context or {}) do
    entries[entry.name] = Display.text(entry.type) .. "\0" .. Display.text(entry.value)
  end
  return { id = goal.id, type = Display.text(goal.type), entries = entries }
end

local function mark_diff(document, first, last, kind)
  for row = first, last do
    document.diffs[#document.diffs + 1] = { row = row, kind = kind }
    document.marks[#document.marks + 1] = {
      row = row,
      start = 0,
      finish = #document.lines[row + 1],
      group = kind == "added" and "Ag2oDiffAdded" or kind == "removed" and "Ag2oDiffRemoved" or "Ag2oDiffChanged",
    }
  end
end

local function render_entry(document, goal, entry, before)
  local name = entry.name or "_"
  local lead = "  " .. name
  local first, last
  if entry.value then
    first = document.display(entry.value, lead .. " = ", string.rep(" ", #lead + 3))
    last = select(2, document.display(entry.type, string.rep(" ", #lead) .. " : ", string.rep(" ", #lead + 3)))
  else
    first, last = document.display(entry.type, lead .. " : ", string.rep(" ", #lead + 3))
  end
  document.marks[#document.marks + 1] = { row = first, start = 2, finish = 2 + #name, group = "Ag2oBound" }
  for row = first, last do
    document.entries[row] = { name = name, goal = goal.id, kind = entry.kind }
  end
  if before then
    local now = Display.text(entry.type) .. "\0" .. Display.text(entry.value)
    if before.entries[name] == nil then
      mark_diff(document, first, last, "added")
    elseif before.entries[name] ~= now then
      mark_diff(document, first, last, "changed")
    end
  end
end

--- Folds the lines from [first] to the last one drawn.
local function fold(document, first, closed)
  document.folds[#document.folds + 1] = { start = first, finish = #document.lines - 1, closed = closed }
end

--- The context: the visible entries, then the hidden ones in a fold.
local function render_context(document, goal, before, show_hidden)
  local visible, hidden = {}, {}
  for _, entry in ipairs(goal.context or {}) do
    local group = entry.hidden and hidden or visible
    group[#group + 1] = entry
  end
  for _, entry in ipairs(visible) do
    render_entry(document, goal, entry, before)
  end
  if #hidden > 0 then
    local first = document.line(string.format("  ⋯ %d hidden", #hidden), "Ag2oHidden")
    for _, entry in ipairs(hidden) do
      render_entry(document, goal, entry, before)
    end
    fold(document, first, not show_hidden)
  end
end

--- The entries of the previous context that [goal] no longer has.
local function render_removed(document, goal, before)
  local present = {}
  for _, entry in ipairs(goal.context or {}) do
    present[entry.name] = true
  end
  local removed = {}
  for name in pairs(before.entries) do
    if not present[name] then
      removed[#removed + 1] = name
    end
  end
  table.sort(removed)
  for _, name in ipairs(removed) do
    local type_ = vim.split(before.entries[name], "\0", { plain = true })[1]
    local row = document.line("  " .. name .. " : " .. type_)
    mark_diff(document, row, row, "removed")
  end
end

local function render_type(document, goal, before, diff)
  local first, last = document.display(goal.type, "  ⊢ ", "    ")
  document.marks[#document.marks + 1] = { row = first, start = 2, finish = 2 + #"⊢", group = "Ag2oTurnstile" }
  if before and before.type ~= Display.text(goal.type) then
    mark_diff(document, first, last, "changed")
  elseif diff and goal.previous and Display.text(goal.previous) ~= Display.text(goal.type) then
    -- The server's `goalDiffs`: the type this goal had in the previous version.
    mark_diff(document, first, last, "changed")
    local old_first, old_last = document.display(goal.previous, "  ⊢ ", "    ")
    mark_diff(document, old_first, old_last, "removed")
  end
end

--- A titled, foldable list of displays, unless it is empty.
local function render_displays(document, title, displays)
  if not displays or #displays == 0 then
    return
  end
  local header = document.header(title)
  for _, display in ipairs(displays) do
    document.display(display, "  ", "    ")
  end
  fold(document, header, #displays > 8)
end

local function render_goal(document, goal, options)
  local diff = options.diff ~= false
  local before = options.previous
  if not (diff and before and before.id == goal.id) then
    before = nil
  end
  document.line(string.format("Goal ?%s · %s", tostring(goal.id), position_label(goal.range)), "Ag2oHeader")
  render_context(document, goal, before, options.show_hidden)
  if before then
    render_removed(document, goal, before)
  end
  document.line("  " .. string.rep("─", 24), "Ag2oSeparator")
  render_type(document, goal, before, diff)
  render_displays(document, "Constraints", goal.constraints)
  render_displays(document, "Boundary", goal.boundary)
end

--- Agda's all-goals list: each goal links to its hole.
local function render_all_goals(document, goals, uri)
  for _, listed in ipairs(goals or {}) do
    local label = string.format("?%s", tostring(listed.id))
    local row = document.display(listed.type, "  " .. label .. " : ", string.rep(" ", #label + 5))
    local mark = {
      row = row,
      start = 2,
      finish = 2 + #label,
      group = "Ag2oGoal",
      definition = uri and { uri = uri, range = listed.range } or nil,
    }
    document.marks[#document.marks + 1] = mark
    if mark.definition then
      document.links[#document.links + 1] = mark
    end
  end
end

local function render_diagnostics(document, diagnostics)
  if not diagnostics or #diagnostics == 0 then
    return
  end
  local header = document.header("Diagnostics")
  for _, diagnostic in ipairs(diagnostics) do
    local severity = severities[diagnostic.severity or 1] or severities[1]
    local lead = string.format("  %s %s ", severity[1], position_label(diagnostic.range))
    local first = document.display({ text = diagnostic.message or "" }, lead, "    ")
    document.marks[#document.marks + 1] = { row = first, start = 2, finish = #lead, group = severity[2] }
  end
  fold(document, header, false)
end

--- Renders [state] into `{ lines, marks, folds, links, entries, diffs,
--- snapshot }`. [state] holds the protocol's infoview reply fields (`goal`,
--- `term`, `diagnostics`, `messages`) and the client's `result`, `hover`,
--- `previous` snapshot, `goal_count`, `all_goals`, `uri`, `supported` and
--- option flags.
function M.render(state, options)
  options = options or {}
  local document = new_document()
  local goal = state.goal
  if goal then
    render_goal(document, goal, { previous = state.previous, diff = options.diff, show_hidden = options.show_hidden })
  elseif state.supported == false then
    document.line("ag2o: the server offers no infoview; showing hover", "Ag2oHidden")
  elseif state.goal_count == 0 then
    document.line("No goals ✓", "Ag2oHeader")
  elseif state.goal_count then
    local plural = state.goal_count == 1 and "" or "s"
    document.line(string.format("No goal at cursor · %d goal%s", state.goal_count, plural), "Ag2oHidden")
    render_all_goals(document, state.all_goals, state.uri)
  else
    document.line("No goal at cursor", "Ag2oHidden")
  end
  if state.term and state.term.type then
    document.header("Term · " .. position_label(state.term.range))
    document.display(state.term.type, "  : ", "    ")
  end
  if state.hover and state.hover ~= "" then
    document.header("Hover")
    document.display({ text = state.hover }, "  ", "  ")
  end
  if state.result then
    document.header(state.result.title or "Result")
    document.display(state.result.display, "  ", "  ")
  end
  render_diagnostics(document, state.diagnostics)
  if state.messages and #state.messages > 0 then
    document.header("Messages")
    for _, message in ipairs(state.messages) do
      local severity = severities[message.severity or 3] or severities[3]
      local first = document.display({ text = message.text or "" }, "  " .. severity[1] .. " ", "    ")
      document.marks[#document.marks + 1] = { row = first, start = 2, finish = 2 + #severity[1], group = severity[2] }
    end
  end
  document.snapshot = goal and snapshot(goal) or state.previous
  return document
end

return M
