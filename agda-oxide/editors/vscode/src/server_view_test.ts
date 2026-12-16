import { describe, expect, it } from "vite-plus/test";
import { quietCodeLens, quietDiagnostic, startFailure, trustedCommands } from "./server_view";

describe("What the server shows", () => {
  it("should quiet the lenses that repeat a declaration's goals or success", () => {
    expect(quietCodeLens("✓ checks")).toBe(true);
    expect(quietCodeLens("◯ 1 goal")).toBe(true);
    expect(quietCodeLens("◯ 12 goals")).toBe(true);
    expect(quietCodeLens("✗ does not check")).toBe(false);
    expect(quietCodeLens(undefined)).toBe(false);
  });

  it("should quiet only the diagnostics that say a goal is open", () => {
    expect(quietDiagnostic("visible unsolved goal")).toBe(true);
    expect(quietDiagnostic("unsolved goal")).toBe(true);
    expect(quietDiagnostic("unsolved goal in a definition with errors")).toBe(false);
    expect(quietDiagnostic("Nat != Set")).toBe(false);
  });

  it("should trust only ag2o's own commands in hovers", () => {
    for (const command of trustedCommands) expect(command.startsWith("ag2o.")).toBe(true);
  });
});

describe("Start failures", () => {
  it("should offer a path or an installation for a missing executable", () => {
    const failure = startFailure("ag2o", "spawn ag2o ENOENT");
    expect(failure.message).toContain("`ag2o` was not found");
    expect(failure.actions[0]).toBe("Set path…");
  });

  it("should offer a diagnosis when the server starts and fails", () => {
    expect(startFailure("/opt/ag2o", "Connection closed").actions).toEqual([
      "Run doctor",
      "Show output",
      "Retry",
    ]);
  });
});
