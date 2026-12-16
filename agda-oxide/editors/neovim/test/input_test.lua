local H = require("harness")
local Input = require("ag2o.input")

H.describe("ag2o Unicode input", function(it)
  it("should load the bundled table", function()
    H.assert_true(Input.load_bundled(), "abbreviations.json loads")
    H.assert_eq("→", Input.lookup("to"))
    H.assert_eq("ℕ", Input.lookup("bN"))
    H.assert_eq("𝔹", Input.lookup("bB"))
    H.assert_eq("\\", Input.table().leader)
  end)

  it("should decide between waiting, replacing and aborting", function()
    H.assert_eq({ "wait" }, { Input.decide("") })
    H.assert_eq({ "wait" }, { Input.decide("r") }, "\\r extends to \\rho")
    H.assert_eq({ "replace", "ρ", "" }, { Input.decide("rho") })
    H.assert_eq({ "replace", "→", " " }, { Input.decide("r ") })
    H.assert_eq({ "replace", "ℕ", "" }, { Input.decide("bN") })
    H.assert_eq({ "replace", "∀", "\\" }, { Input.decide("all\\") })
    H.assert_eq({ "abort" }, { Input.decide("qqq") })
  end)

  local function type_keys(keys)
    local buffer = vim.api.nvim_create_buf(true, false)
    vim.api.nvim_set_current_buf(buffer)
    Input.attach(buffer)
    vim.api.nvim_feedkeys(vim.api.nvim_replace_termcodes(keys, true, false, true), "xt", false)
    return vim.api.nvim_buf_get_lines(buffer, 0, -1, false)[1]
  end

  it("should expand abbreviations while typing", function()
    H.assert_eq("f : ℕ → ℕ", type_keys("if : \\bN \\to \\bN<Esc>"))
    H.assert_eq("λ x → x", type_keys("i\\lambda x \\r x<Esc>"))
    H.assert_eq("\\ ∀x", type_keys("i\\\\ \\all\\<BS>x<Esc>"))
    H.assert_eq("α₁", type_keys("i\\Ga\\_1<Esc>"))
  end)

  it("should convert a complete abbreviation when insert mode ends", function()
    H.assert_eq("x ∈", type_keys("ix \\in<Esc>"))
    H.assert_eq("\\zz", type_keys("i\\zz<Esc>"))
  end)

  it("should list symbols with their shortest abbreviation first", function()
    for _, item in ipairs(Input.by_symbol()) do
      if item.symbol == "→" then
        H.assert_eq("r", item.abbreviations[1])
      end
    end
  end)
end)
