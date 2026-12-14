import { describe, expect, it } from "vite-plus/test";
import { code } from "../playground/src/themes";
import {
  copyableShell,
  renderShell,
  shellColors,
  shellStyles,
  tokenizeShell,
  type ShellKind,
} from "./shell_code";

const kinds = (source: string, language: "sh" | "console" = "sh") =>
  tokenizeShell(source, language).map((line) =>
    line.filter(({ kind }) => kind !== "text").map(({ kind, text }) => [kind, text]),
  );

describe("shell code blocks", () => {
  it("should mark the command, its flags and its arguments", () => {
    expect(kinds("ag2o run --nat 0,2,7 cases.agda")).toEqual([
      [
        ["command", "ag2o"],
        ["flag", "--nat"],
      ],
    ]);
    expect(
      tokenizeShell("ag2o run --nat 0,2,7", "sh")[0]
        .map(({ text }) => text)
        .join(""),
    ).toBe("ag2o run --nat 0,2,7");
  });

  it("should start a new command after each operator", () => {
    expect(kinds("cd agda-oxide && nix run .#x -- check | tee log; ls")).toEqual([
      [
        ["command", "cd"],
        ["operator", "&&"],
        ["command", "nix"],
        ["flag", "--"],
        ["operator", "|"],
        ["command", "tee"],
        ["operator", ";"],
        ["command", "ls"],
      ],
    ]);
  });

  it("should keep a hash inside a word and start a comment at a word", () => {
    expect(kinds("nix run .#x # build it")).toEqual([
      [
        ["command", "nix"],
        ["comment", "# build it"],
      ],
    ]);
  });

  it("should mark quoted strings, escapes and unterminated quotes", () => {
    expect(kinds(`echo "say \\"hi\\"" 'it''s' "open`)).toEqual([
      [
        ["command", "echo"],
        ["string", `"say \\"hi\\""`],
        ["string", "'it'"],
        ["string", "'s'"],
        ["string", `"open`],
      ],
    ]);
  });

  it("should mark variables, assignments before a command and redirections", () => {
    expect(kinds("OCAMLLIB=$PWD/lib dune build 2> ${LOG:-err} > $1")).toEqual([
      [
        ["variable", "OCAMLLIB"],
        ["operator", "="],
        ["variable", "$PWD"],
        ["command", "dune"],
        ["operator", "2>"],
        ["variable", "${LOG:-err}"],
        ["operator", ">"],
        ["variable", "$1"],
      ],
    ]);
  });

  it("should continue a command across a trailing backslash", () => {
    expect(kinds("dune build \\\n  --profile wasm")).toEqual([
      [
        ["command", "dune"],
        ["operator", "\\"],
      ],
      [["flag", "--profile"]],
    ]);
  });

  it("should tell prompts from output in a console session", () => {
    const source = "$ ag2o run --nat 0 cases.agda\n7\n$ ./cases \\\n  0,2\n7\n1";
    expect(kinds(source, "console")).toEqual([
      [
        ["prompt", "$ "],
        ["command", "ag2o"],
        ["flag", "--nat"],
      ],
      [["output", "7"]],
      [
        ["prompt", "$ "],
        ["command", "./cases"],
        ["operator", "\\"],
      ],
      [],
      [["output", "7"]],
      [["output", "1"]],
    ]);
  });

  it("should copy commands without prompts or output", () => {
    const session = "$ ag2o run --nat 0,2,7 cases.agda\n7\n1\n36\n$ ./cases \\\n  0,2,7\n7";
    expect(copyableShell(tokenizeShell(session, "console"))).toBe(
      "ag2o run --nat 0,2,7 cases.agda\n./cases \\\n  0,2,7",
    );
    expect(copyableShell(tokenizeShell("$ git status\n# a note", "sh"))).toBe(
      "git status\n# a note",
    );
    const plain = "git clone https://example.org/a.git\ncd a";
    expect(copyableShell(tokenizeShell(plain, "sh"))).toBe(plain);
  });

  it("should render escaped spans and keep plain text bare", () => {
    expect(renderShell(tokenizeShell('$ echo "<a & b>" > out', "console"))).toBe(
      '<span class="sh-prompt">$ </span><span class="sh-command">echo</span> ' +
        '<span class="sh-string">"&lt;a &amp; b&gt;"</span> ' +
        '<span class="sh-operator">&gt;</span> out',
    );
  });

  it("should color every kind from the Agda palette", () => {
    const palette = new Set(Object.values(code));
    const styles = shellStyles();
    for (const [kind, color] of Object.entries(shellColors)) {
      expect(palette.has(color), kind).toBe(true);
      expect(styles).toContain(`.sh-${kind as ShellKind} { color: ${color};`);
    }
    expect(styles).toContain(".sh-prompt { color: #6b5e4e; user-select: none; }");
  });
});
