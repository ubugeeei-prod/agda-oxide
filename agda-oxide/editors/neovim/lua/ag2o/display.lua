-- Lays out a protocol `Display` value, a text with UTF-16 spans naming the
-- kind and definition of its parts, as buffer lines with byte-ranged marks.

local Utf16 = require("ag2o.utf16")

local M = {}

-- The highlight group for each span kind; `setup_highlights` links them.
M.groups = {
  name = "Ag2oName",
  constructor = "Ag2oConstructor",
  ["function"] = "Ag2oFunction",
  postulate = "Ag2oPostulate",
  datatype = "Ag2oDatatype",
  record = "Ag2oRecord",
  field = "Ag2oField",
  bound = "Ag2oBound",
  meta = "Ag2oMeta",
  keyword = "Ag2oKeyword",
  literal = "Ag2oLiteral",
}

local links = {
  Ag2oName = "Identifier",
  Ag2oConstructor = "@constructor",
  Ag2oFunction = "@function",
  Ag2oPostulate = "@function.builtin",
  Ag2oDatatype = "@type",
  Ag2oRecord = "@type",
  Ag2oField = "@property",
  Ag2oBound = "@variable",
  Ag2oMeta = "DiagnosticWarn",
  Ag2oKeyword = "@keyword",
  Ag2oLiteral = "@number",
  Ag2oHeader = "Title",
  Ag2oSeparator = "NonText",
  Ag2oTurnstile = "Special",
  Ag2oHidden = "Comment",
  Ag2oDiffAdded = "DiffAdd",
  Ag2oDiffChanged = "DiffChange",
  Ag2oDiffRemoved = "DiffDelete",
  Ag2oGoal = "DiagnosticVirtualTextWarn",
  Ag2oGoalText = "DiagnosticUnderlineWarn",
  Ag2oGoalType = "Comment",
  Ag2oAbbreviation = "Underlined",
  Ag2oError = "DiagnosticError",
  Ag2oWarning = "DiagnosticWarn",
  Ag2oInfo = "DiagnosticInfo",
  Ag2oHint = "DiagnosticHint",
}

--- Links every Ag2o highlight group to a standard group unless the user or
--- colour scheme already defined it.
function M.setup_highlights()
  for group, target in pairs(links) do
    vim.api.nvim_set_hl(0, group, { link = target, default = true })
  end
end

--- The text of [display], or the empty string.
function M.text(display)
  if type(display) == "table" and type(display.text) == "string" then
    return display.text
  elseif type(display) == "string" then
    return display
  end
  return ""
end

--- Lays out [display] after [prefix] on its first line and [indent] on the
--- others. Returns `{ lines, marks }` where each mark is
--- `{ row, start, finish, group, definition }` with a 0-based row relative to
--- the first line and byte columns.
function M.lay_out(display, prefix, indent)
  prefix, indent = prefix or "", indent or ""
  local text = M.text(display)
  local raw = vim.split(text, "\n", { plain = true })
  local lines, starts = {}, {}
  -- The UTF-16 offset of each raw line in the whole text, and its lead.
  local unit = 0
  for index, line in ipairs(raw) do
    local lead = index == 1 and prefix or indent
    lines[index] = lead .. line
    starts[index] = { unit = unit, lead = #lead, text = line }
    unit = unit + Utf16.length(line) + 1
  end
  local marks = {}
  local spans = type(display) == "table" and display.spans or nil
  for _, span in ipairs(spans or {}) do
    local group = M.groups[span.kind]
    if group and type(span.start) == "number" and type(span["end"]) == "number" then
      for row, start in ipairs(starts) do
        local line_end = start.unit + Utf16.length(start.text)
        local from = math.max(span.start, start.unit)
        local to = math.min(span["end"], line_end)
        if from < to then
          marks[#marks + 1] = {
            row = row - 1,
            start = start.lead + Utf16.to_byte(start.text, from - start.unit),
            finish = start.lead + Utf16.to_byte(start.text, to - start.unit),
            group = group,
            definition = span.definition,
            kind = span.kind,
          }
        end
      end
    end
  end
  return { lines = lines, marks = marks }
end

--- One line of [display] with newlines folded to spaces, for virtual text
--- and pickers, cut to [limit] characters with an ellipsis.
function M.one_line(display, limit)
  local text = M.text(display):gsub("%s*\n%s*", " ")
  if limit and vim.fn.strchars(text) > limit then
    text = vim.fn.strcharpart(text, 0, math.max(1, limit - 1)) .. "…"
  end
  return text
end

return M
