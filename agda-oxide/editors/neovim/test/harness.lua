-- A small describe/it harness for headless Neovim. Cases run in order;
-- `finish()` prints a summary and exits nonzero when a case failed.

local M = { failures = 0, passed = 0 }

local function show(value)
  return vim.inspect(value)
end

--- Fails unless [actual] is structurally equal to [expected].
function M.assert_eq(expected, actual, message)
  if not vim.deep_equal(expected, actual) then
    error(string.format("%sexpected %s\n     got %s", message and (message .. ": ") or "", show(expected), show(actual)), 2)
  end
end

--- Fails unless [condition] holds.
function M.assert_true(condition, message)
  if not condition then
    error(message or "assertion failed", 2)
  end
end

--- Fails unless [text] contains [part].
function M.assert_contains(part, text)
  if type(text) ~= "string" or not text:find(part, 1, true) then
    error(string.format("expected %s in %s", show(part), show(text)), 2)
  end
end

--- Waits up to [timeout] milliseconds for [condition] and fails on timeout.
function M.wait_for(condition, message, timeout)
  if not vim.wait(timeout or 2000, condition, 10) then
    error("timed out waiting for " .. (message or "condition"), 2)
  end
end

--- Runs the cases [body] registers with `it(name, case)` under [suite].
function M.describe(suite, body)
  body(function(name, case)
    local ok, err = xpcall(case, debug.traceback)
    if ok then
      M.passed = M.passed + 1
    else
      M.failures = M.failures + 1
      io.stderr:write(string.format("FAIL %s %s\n%s\n", suite, name, err))
    end
  end)
end

function M.finish()
  io.stdout:write(string.format("%d passed, %d failed\n", M.passed, M.failures))
  os.exit(M.failures == 0 and 0 or 1)
end

return M
