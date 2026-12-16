-- UTF-16 code-unit offsets, as the protocol sends them, converted to and from
-- the UTF-8 byte offsets Neovim uses. The functions never fail: an offset past
-- the end clamps to the end, and an offset inside a code point rounds down.

local M = {}

-- The UTF-8 length of the code point starting with byte [lead].
local function sequence_length(lead)
  if lead < 0x80 then
    return 1
  elseif lead >= 0xF0 then
    return 4
  elseif lead >= 0xE0 then
    return 3
  elseif lead >= 0xC0 then
    return 2
  end
  return 1
end

-- The number of UTF-16 code units the code point starting with [lead] needs.
local function units(lead)
  return lead >= 0xF0 and 2 or 1
end

--- The 0-based byte offset in [text] of UTF-16 offset [offset].
function M.to_byte(text, offset)
  local byte, unit, length = 0, 0, #text
  while byte < length and unit < offset do
    local lead = text:byte(byte + 1)
    local next_unit = unit + units(lead)
    if next_unit > offset then
      break
    end
    unit = next_unit
    byte = math.min(length, byte + sequence_length(lead))
  end
  return byte
end

--- The UTF-16 offset of 0-based byte offset [byte] in [text].
function M.of_byte(text, byte)
  local position, unit, limit = 0, 0, math.min(byte, #text)
  while position < limit do
    local lead = text:byte(position + 1)
    local next_position = position + sequence_length(lead)
    if next_position > limit then
      break
    end
    unit = unit + units(lead)
    position = next_position
  end
  return unit
end

--- The number of UTF-16 code units in [text].
function M.length(text)
  return M.of_byte(text, #text)
end

--- An LSP position for the 0-based [row] and byte [column] of buffer [buffer].
function M.position(buffer, row, column)
  local line = vim.api.nvim_buf_get_lines(buffer, row, row + 1, false)[1] or ""
  return { line = row, character = M.of_byte(line, column) }
end

--- The 0-based row and byte column of LSP position [position] in [buffer].
function M.cursor(buffer, position)
  local line = vim.api.nvim_buf_get_lines(buffer, position.line, position.line + 1, false)[1] or ""
  return position.line, M.to_byte(line, position.character)
end

return M
