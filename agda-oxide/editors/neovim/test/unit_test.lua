local H = require("harness")
local Utf16 = require("ag2o.utf16")
local Display = require("ag2o.display")
local Commands = require("ag2o.commands")
local Completion = require("ag2o.completion")
local Goals = require("ag2o.goals")

H.describe("ag2o pure helpers", function(it)
  it("should convert UTF-16 offsets around astral and BMP symbols", function()
    local text = "a𝔹ℕb"
    H.assert_eq(0, Utf16.to_byte(text, 0))
    H.assert_eq(1, Utf16.to_byte(text, 1))
    H.assert_eq(5, Utf16.to_byte(text, 3))
    H.assert_eq(1, Utf16.to_byte(text, 2), "inside a surrogate pair rounds down")
    H.assert_eq(8, Utf16.to_byte(text, 4))
    H.assert_eq(#text, Utf16.to_byte(text, 99))
    H.assert_eq(3, Utf16.of_byte(text, 5))
    H.assert_eq(5, Utf16.length(text))
  end)

  it("should lay out display spans across lines and multibyte text", function()
    local laid = Display.lay_out({
      text = "ℕ → ℕ\nsuc n",
      spans = {
        { start = 0, ["end"] = 1, kind = "datatype" },
        { start = 6, ["end"] = 9, kind = "constructor", definition = { uri = "file:///N.agda" } },
      },
    }, "⊢ ", "  ")
    H.assert_eq({ "⊢ ℕ → ℕ", "  suc n" }, laid.lines)
    H.assert_eq(0, laid.marks[1].row)
    H.assert_eq(#"⊢ ", laid.marks[1].start)
    H.assert_eq(#"⊢ ℕ", laid.marks[1].finish)
    H.assert_eq({ 1, 2, 5, "Ag2oConstructor" }, { laid.marks[2].row, laid.marks[2].start, laid.marks[2].finish, laid.marks[2].group })
    H.assert_eq("file:///N.agda", laid.marks[2].definition.uri)
  end)

  it("should shorten a display to one line", function()
    H.assert_eq("a b c", Display.one_line({ text = "a\n  b\nc" }))
    H.assert_eq("abc…", Display.one_line({ text = "abcdef" }, 4))
  end)

  it("should build command arguments with goal, expression and mode", function()
    H.assert_eq({
      command = "ag2o.give",
      arguments = { { uri = "file:///A.agda", version = 3, goal = "0", expression = "suc n" } },
    }, Commands.build("give", { uri = "file:///A.agda", version = 3, goal = 0, expression = "suc n" }))
    H.assert_eq({
      command = "ag2o.goalTypeAndContext",
      arguments = { { uri = "u", version = 1, goal = "2", mode = "normalised" } },
    }, Commands.build("goal_type_and_context", { uri = "u", version = 1, goal = "2", expression = "ignored", count = 2 }))
    H.assert_eq("normalised", Commands.build("normalize", { uri = "u", version = 1, expression = "x" }).arguments[1].mode)
    H.assert_eq(nil, Commands.build("infer_type", { uri = "u", version = 1, expression = "" }).arguments[1].expression)
    H.assert_eq("headNormal", Commands.build("infer_type", { uri = "u", version = 1, count = 3 }).arguments[1].mode)
  end)

  it("should rank context entries by how they fit the goal type", function()
    H.assert_eq(0, Completion.fit("ℕ", "ℕ"))
    H.assert_eq(1, Completion.fit("ℕ → (ℕ → ℕ) → ℕ", "ℕ"))
    H.assert_eq(2, Completion.fit("ℕ → Bool", "ℕ"))
    local items = Completion.context_items({
      type = { text = "ℕ" },
      context = {
        { name = "b", type = { text = "Bool" } },
        { name = "f", type = { text = "Bool → ℕ" } },
        { name = "n", type = { text = "ℕ" } },
      },
    })
    H.assert_eq({ "n", "f", "b" }, vim.tbl_map(function(item)
      return item.label
    end, items))
  end)

  it("should scan holes outside comments", function()
    local goals = Goals.scan({
      "f : ℕ → ℕ",
      "f x = ? -- not ? here",
      "g = {! suc {! x !} !}",
      "{- ? -} h = (?)",
      "k = a?b",
    })
    H.assert_eq(3, #goals)
    H.assert_eq({ line = 1, character = 6 }, goals[1].range.start)
    H.assert_eq({ line = 2, character = 4 }, goals[2].range.start)
    H.assert_eq({ line = 2, character = 21 }, goals[2].range["end"])
    H.assert_eq({ line = 3, character = 13 }, goals[3].range.start)
    H.assert_eq({ "0", "1", "2" }, { goals[1].id, goals[2].id, goals[3].id })
  end)
end)
