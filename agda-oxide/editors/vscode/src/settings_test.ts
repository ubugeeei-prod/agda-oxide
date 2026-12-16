import { describe, expect, it } from "vite-plus/test";
import { inputSettings, serverArguments, type Configuration } from "./settings";
import { statusText } from "./status_text";

function configuration(values: Record<string, unknown>): Configuration {
  return { get: <T>(section: string) => values[section] as T | undefined };
}

describe("server settings", () => {
  it("should default to ag2o lsp", () => {
    expect(serverArguments(configuration({}))).toEqual({ command: "ag2o", args: ["lsp"] });
  });

  it("should pass include directories in order, resolved against the folder", () => {
    const config = configuration({
      "server.path": " /opt/bin/ag2o ",
      "server.includeDirs": ["lib", "/abs/std", "", 3],
      "server.extraArgs": ["--verbose"],
    });
    expect(serverArguments(config, "/work")).toEqual({
      command: "/opt/bin/ag2o",
      args: ["lsp", "--include", "/work/lib", "--include", "/abs/std", "--verbose"],
      cwd: "/work",
    });
  });
});

describe("input settings", () => {
  it("should accept a single-character leader only", () => {
    expect(inputSettings(configuration({ "input.leader": "§" })).leader).toBe("§");
    expect(inputSettings(configuration({ "input.leader": "ab" })).leader).toBe("\\");
  });

  it("should read the enabled languages", () => {
    const settings = inputSettings(
      configuration({ "input.enabled": false, "input.languages": ["agda", "lean4"] }),
    );
    expect(settings.enabled).toBe(false);
    expect([...settings.languages]).toEqual(["agda", "lean4"]);
  });
});

describe("status text", () => {
  const ready = { server: "running", checking: false, errors: 0, warnings: 0, goals: 0 } as const;

  it("should summarise errors and goals", () => {
    expect(statusText(ready).text).toBe("$(check) Agda");
    expect(statusText({ ...ready, goals: 2 })).toMatchObject({
      tooltip: "Checked; 2 goals open",
      severity: "warning",
    });
    expect(statusText({ ...ready, errors: 1, goals: 1 })).toMatchObject({
      tooltip: "1 error, 1 goal",
      severity: "error",
    });
  });

  it("should show checking and server states", () => {
    expect(statusText({ ...ready, checking: true }).tooltip).toBe("Checking…");
    expect(statusText({ ...ready, server: "stopped" }).severity).toBe("warning");
  });
});
