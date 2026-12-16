-- An in-process language server for the client tests. `vim.lsp.start`
-- accepts it as `cmd`. It records every request and notification, answers
-- from a table of handlers, and can send server requests and notifications.

local M = {}

--- A new stub. [handlers] maps a method to `function(params, stub)`
--- returning `result` or `nil, error`. [capabilities] is the initialize
--- result's capabilities.
function M.new(capabilities, handlers)
  local stub = { requests = {}, notifications = {}, handlers = handlers or {}, dispatchers = nil, next_id = 0 }

  function stub.cmd(dispatchers)
    stub.dispatchers = dispatchers
    local closing = false
    return {
      request = function(method, params, callback, notify_reply_callback)
        stub.next_id = stub.next_id + 1
        local id = stub.next_id
        stub.requests[#stub.requests + 1] = { method = method, params = params }
        vim.schedule(function()
          if method == "initialize" then
            callback(nil, { capabilities = capabilities, serverInfo = { name = "stub" } })
          elseif method == "shutdown" then
            callback(nil, vim.NIL)
          elseif stub.handlers[method] then
            local result, err = stub.handlers[method](params, stub)
            callback(err, result)
          else
            callback({ code = -32601, message = "unsupported " .. method }, nil)
          end
          if notify_reply_callback then
            notify_reply_callback(id)
          end
        end)
        return true, id
      end,
      notify = function(method, params)
        stub.notifications[#stub.notifications + 1] = { method = method, params = params }
        if method == "exit" then
          closing = true
        end
        return true
      end,
      is_closing = function()
        return closing
      end,
      terminate = function()
        closing = true
      end,
    }
  end

  --- Sends a server notification to the client.
  function stub.notify(method, params)
    stub.dispatchers.notification(method, params)
  end

  --- Sends a server request to the client and returns `(result, err)`.
  function stub.server_request(method, params)
    return stub.dispatchers.server_request(method, params)
  end

  --- The requests with [method], oldest first.
  function stub.sent(method)
    return vim.tbl_filter(function(request)
      return request.method == method
    end, stub.requests)
  end

  return stub
end

--- Capabilities of a server speaking the ag2o protocol.
function M.ag2o_capabilities(extra)
  return vim.tbl_extend("force", {
    textDocumentSync = { openClose = true, change = 2 },
    hoverProvider = true,
    executeCommandProvider = {
      commands = { "ag2o.give", "ag2o.refine", "ag2o.caseSplit", "ag2o.inferType", "ag2o.normalize", "ag2o.goalTypeAndContext" },
    },
    experimental = {
      ag2o = {
        version = 1,
        infoview = true,
        commands = { "ag2o.give", "ag2o.refine", "ag2o.caseSplit", "ag2o.inferType", "ag2o.normalize", "ag2o.goalTypeAndContext" },
      },
    },
  }, extra or {})
end

return M
