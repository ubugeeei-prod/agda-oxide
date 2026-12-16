-- Buffer settings for Agda and the start of ag2o for the buffer.
if vim.b.did_ftplugin_ag2o then
  return
end
vim.b.did_ftplugin_ag2o = true

vim.bo.commentstring = "-- %s"
vim.bo.comments = "s1fl:{-,mb:-,ex:-},:--"
vim.bo.expandtab = true
vim.bo.shiftwidth = 2
vim.bo.softtabstop = 2
vim.opt_local.iskeyword:append({ "'", "-", "_" })

if vim.g.ag2o_autostart ~= false then
  require("ag2o").attach(0)
end
