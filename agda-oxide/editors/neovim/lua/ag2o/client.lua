-- Finds the ag2o client of a buffer, detects the protocol extensions it
-- advertises and sends requests in the calling convention of Neovim 0.10
-- (`client.request`) or 0.11 and later (`client:request`).

local M = {}

M.name = "ag2o"

local method_calls = vim.fn.has("nvim-0.11") == 1

--- The ag2o client attached to [buffer], or nil.
function M.get(buffer)
  buffer = buffer or vim.api.nvim_get_current_buf()
  local clients = vim.lsp.get_clients({ bufnr = buffer, name = M.name })
  return clients[1]
end

-- The protocol versions this client understands.
M.versions = { [1] = true }

--- The `capabilities.experimental.ag2o` table of [client], or nil when the
--- server does not speak a version of the ag2o protocol this client knows.
function M.extension(client)
  local capabilities = client and client.server_capabilities
  local experimental = capabilities and capabilities.experimental
  local extension = type(experimental) == "table" and experimental.ag2o or nil
  if type(extension) == "table" and M.versions[extension.version] then
    return extension
  end
  return nil
end

--- Whether [client] advertises the ag2o protocol feature [feature]: a boolean
--- field such as `infoview`, or an entry of `commands` such as `ag2o.give`.
function M.supports(client, feature)
  local extension = M.extension(client)
  if not extension then
    return false
  end
  if extension[feature] ~= nil then
    return extension[feature] ~= false
  end
  for _, command in ipairs(extension.commands or {}) do
    if command == feature then
      return true
    end
  end
  local provider = client.server_capabilities.executeCommandProvider
  for _, command in ipairs(provider and provider.commands or {}) do
    if command == feature then
      return true
    end
  end
  return false
end

--- Whether [client] advertises the standard capability [name], such as
--- `inlayHintProvider`.
function M.has_capability(client, name)
  local value = client and client.server_capabilities and client.server_capabilities[name]
  return value ~= nil and value ~= false
end

--- Sends [method] with [params] and calls [handler] with `(err, result)`.
function M.request(client, method, params, handler, buffer)
  local callback = function(err, result)
    handler(err, result)
  end
  if method_calls then
    return client:request(method, params, callback, buffer)
  end
  return client.request(method, params, callback, buffer)
end

--- Sends the notification [method] with [params].
function M.notify(client, method, params)
  if method_calls then
    return client:notify(method, params)
  end
  return client.notify(method, params)
end

--- Stops [client].
function M.stop(client)
  if method_calls then
    return client:stop()
  end
  return client.stop()
end

--- The document identifier of [buffer].
function M.document(buffer)
  return { uri = vim.uri_from_bufnr(buffer) }
end

--- The version Neovim last sent for [buffer].
function M.version(buffer)
  local changes = vim.lsp.util.buf_versions
  return changes and changes[buffer] or vim.b[buffer].changedtick
end

return M
