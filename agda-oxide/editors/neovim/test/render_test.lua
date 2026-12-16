local H = require("harness")
local Render = require("ag2o.render")

local function goal(context, goal_type)
  return {
    id = "0",
    range = { start = { line = 4, character = 6 }, ["end"] = { line = 4, character = 7 } },
    type = { text = goal_type or "ℕ", spans = { { start = 0, ["end"] = 1, kind = "datatype", definition = { uri = "file:///N.agda", range = { start = { line = 0, character = 5 }, ["end"] = { line = 0, character = 6 } } } } } },
    context = context,
  }
end

H.describe("ag2o infoview rendering", function(it)
  it("should render context entries above the turnstile and goal type", function()
    local document = Render.render({
      goal = goal({
        { name = "n", type = { text = "ℕ" }, kind = "local" },
        { name = "m", type = { text = "ℕ" }, value = { text = "suc n" }, kind = "letBound" },
      }),
    })
    H.assert_eq({
      "Goal ?0 · 5:7",
      "  n : ℕ",
      "  m = suc n",
      "    : ℕ",
      "  ────────────────────────",
      "  ⊢ ℕ",
    }, document.lines)
    H.assert_eq({ name = "n", goal = "0", kind = "local" }, document.entries[1])
    H.assert_eq("m", document.entries[3].name)
    H.assert_eq(1, #document.links)
    H.assert_eq(5, document.links[1].row)
  end)

  it("should fold hidden entries closed unless asked", function()
    local hidden = goal({
      { name = "x", type = { text = "A" } },
      { name = "y", type = { text = "B" }, hidden = true },
    })
    local document = Render.render({ goal = hidden })
    H.assert_eq("  ⋯ 1 hidden", document.lines[3])
    H.assert_eq({ { start = 2, finish = 3, closed = true } }, document.folds)
    H.assert_eq(false, Render.render({ goal = hidden }, { show_hidden = true }).folds[1].closed)
  end)

  it("should mark added, changed and removed entries against the previous goal", function()
    local before = Render.render({ goal = goal({ { name = "a", type = { text = "ℕ" } }, { name = "b", type = { text = "ℕ" } } }) }).snapshot
    local document = Render.render({
      goal = goal({ { name = "a", type = { text = "Bool" } }, { name = "c", type = { text = "ℕ" } } }, "Bool"),
      previous = before,
    })
    local kinds = {}
    for _, diff in ipairs(document.diffs) do
      kinds[document.lines[diff.row + 1]] = diff.kind
    end
    H.assert_eq({
      ["  a : Bool"] = "changed",
      ["  c : ℕ"] = "added",
      ["  b : ℕ"] = "removed",
      ["  ⊢ Bool"] = "changed",
    }, kinds)
    H.assert_eq(0, #Render.render({ goal = goal({}), previous = Render.render({ goal = goal({}) }).snapshot }).diffs)
  end)

  it("should show the server's previous goal type as a removed line", function()
    local changed = goal({}, "Bool")
    changed.previous = { text = "ℕ" }
    local document = Render.render({ goal = changed })
    H.assert_eq({ "  ⊢ Bool", "  ⊢ ℕ" }, { document.lines[3], document.lines[4] })
    H.assert_eq({ { row = 2, kind = "changed" }, { row = 3, kind = "removed" } }, document.diffs)
  end)

  it("should list term type, result, diagnostics and messages after the goal", function()
    local document = Render.render({
      goal_count = 2,
      term = { range = { start = { line = 0, character = 0 } }, type = { text = "ℕ → ℕ" } },
      result = { title = "Normal form", display = { text = "3" } },
      diagnostics = { { severity = 1, message = "Unbound x\nmore", range = { start = { line = 2, character = 3 } } } },
      messages = { { severity = 3, text = "checked" } },
    })
    H.assert_eq({
      "No goal at cursor · 2 goals",
      "",
      "Term · 1:1",
      "  : ℕ → ℕ",
      "",
      "Normal form",
      "  3",
      "",
      "Diagnostics",
      "  ✖ 3:4 Unbound x",
      "    more",
      "",
      "Messages",
      "  ● checked",
    }, document.lines)
    H.assert_eq("No goals ✓", Render.render({ goal_count = 0 }).lines[1])
  end)

  it("should list every goal with a link to its hole away from goals", function()
    local listed = goal({}, "ℕ → ℕ")
    local document = Render.render({ goal_count = 1, all_goals = { listed }, uri = "file:///A.agda" })
    H.assert_eq({ "No goal at cursor · 1 goal", "  ?0 : ℕ → ℕ" }, document.lines)
    H.assert_eq({ uri = "file:///A.agda", range = listed.range }, document.links[#document.links].definition)
  end)
end)
