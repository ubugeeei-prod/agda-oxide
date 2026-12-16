import { readFileSync } from "node:fs";
import { describe, expect, it } from "vite-plus/test";
import { bindings, chord, goalCommands, protocolFor } from "./commands";

const manifest = JSON.parse(readFileSync(new URL("../package.json", import.meta.url), "utf8")) as {
  contributes: {
    configurationDefaults: Record<string, Record<string, unknown>>;
    commands: { command: string }[];
    keybindings: { command: string; key: string; when: string }[];
  };
};

describe("Agda editor defaults", () => {
  it("should keep spell checkers off Agda identifiers", () => {
    expect(manifest.contributes.configurationDefaults["cSpell.enabledFileTypes"]).toEqual({
      agda: false,
    });
  });

  it("should not box Agda's Unicode symbols as ambiguous characters", () => {
    expect(manifest.contributes.configurationDefaults["[agda]"]).toEqual({
      "editor.unicodeHighlight.ambiguousCharacters": false,
      "editor.unicodeHighlight.nonBasicASCII": false,
    });
  });
});

describe("Agda-mode commands", () => {
  it("should contribute the table's keybindings", () => {
    const contributed = manifest.contributes.keybindings.filter(
      (binding) => binding.command !== "ag2o.input.commit",
    );
    expect(contributed).toEqual(bindings());
  });

  it("should bind Agda's chords", () => {
    const keys = Object.fromEntries(bindings().map((binding) => [binding.command, binding.key]));
    expect(keys).toMatchObject({
      "ag2o.load": "ctrl+c ctrl+l",
      "ag2o.goal.typeAndContext": "ctrl+c ctrl+,",
      "ag2o.goal.give": "ctrl+c ctrl+space",
      "ag2o.goal.refine": "ctrl+c ctrl+r",
      "ag2o.goal.caseSplit": "ctrl+c ctrl+c",
      "ag2o.goal.inferType": "ctrl+c ctrl+d",
      "ag2o.goal.normalize": "ctrl+c ctrl+n",
      "ag2o.goal.next": "ctrl+c ctrl+f",
      "ag2o.goal.previous": "ctrl+c ctrl+b",
    });
  });

  it("should never bind one chord twice", () => {
    const keys = bindings().map((binding) => binding.key);
    expect(new Set(keys).size).toBe(keys.length);
  });

  it("should keep copying with a selection", () => {
    for (const binding of bindings()) {
      if (binding.key.startsWith("ctrl+c ")) expect(binding.when).toContain("!editorHasSelection");
    }
  });

  it("should not shadow platform editing and navigation keys", () => {
    for (const binding of manifest.contributes.keybindings as {
      key: string;
      when: string;
      mac?: string;
    }[]) {
      expect(binding.mac).toBeUndefined();
      if (binding.key === "tab") {
        // Tab converts a pending abbreviation only, and leaves suggestions and snippets alone.
        expect(binding.when).toContain(
          "ag2o.input.active && !suggestWidgetVisible && !inSnippetMode",
        );
      } else {
        expect(binding.key).toMatch(/^ctrl\+c ctrl\+\S+$/);
        expect(binding.when).toBe(chord);
      }
    }
    expect(chord).toContain("editorLangId == agda");
    expect(chord).toContain("(isMac || config.ag2o.keybindings.agdaMode == always)");
  });

  it("should declare every bound command", () => {
    const declared = new Set(manifest.contributes.commands.map((command) => command.command));
    for (const binding of manifest.contributes.keybindings)
      expect(declared).toContain(binding.command);
    for (const command of goalCommands) expect(declared).toContain(command.id);
  });

  it("should pick the first protocol command the server supports", () => {
    const auto = goalCommands.find((command) => command.id === "ag2o.goal.auto");
    expect(auto && protocolFor(auto, new Set(["ag2o.solveOne"]))).toBe("ag2o.solveOne");
    expect(auto && protocolFor(auto, new Set(["ag2o.auto", "ag2o.solveOne"]))).toBe("ag2o.auto");
    expect(auto && protocolFor(auto, new Set())).toBeUndefined();
  });
});
