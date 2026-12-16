-- Defines `:Ag2o {action}` and the highlight groups. The server starts from
-- the `agda` ftplugin; `vim.g.ag2o_autostart = false` leaves that to the
-- user's own `require("ag2o").attach()`.
if vim.g.loaded_ag2o then
  return
end
vim.g.loaded_ag2o = true

if vim.fn.has("nvim-0.10") == 0 then
  vim.notify("ag2o needs Neovim 0.10 or later", vim.log.levels.WARN)
  return
end

require("ag2o.display").setup_highlights()
vim.api.nvim_create_autocmd("ColorScheme", {
  group = vim.api.nvim_create_augroup("ag2o_highlights", { clear = true }),
  callback = function()
    require("ag2o.display").setup_highlights()
  end,
})

vim.api.nvim_create_user_command("Ag2o", function(arguments)
  local action = arguments.fargs[1] or "infoview"
  local Ag2o = require("ag2o")
  local run = Ag2o.actions[action]
  if not run then
    return vim.notify("ag2o: unknown action " .. action, vim.log.levels.ERROR)
  end
  local expression = #arguments.fargs > 1 and table.concat(arguments.fargs, " ", 2) or nil
  if expression then
    run({ expression = expression, count = arguments.count > 0 and arguments.count or 0 })
  else
    run()
  end
end, {
  nargs = "*",
  count = 0,
  desc = "ag2o interaction: :Ag2o {action} [expression]",
  complete = function(lead)
    local names = vim.tbl_keys(require("ag2o").actions)
    table.sort(names)
    return vim.tbl_filter(function(name)
      return name:sub(1, #lead) == lead
    end, names)
  end,
})
