// The extension's settings, parsed into the values the rest of the code
// uses. Free of the `vscode` module so the tests can run it directly.

import * as path from "node:path";

/** The part of `vscode.WorkspaceConfiguration` the parser reads. */
export type Configuration = { get<T>(section: string): T | undefined };

function strings(value: unknown): string[] {
  return Array.isArray(value)
    ? value.filter((item): item is string => typeof item === "string" && item !== "")
    : [];
}

export type ServerCommand = { command: string; args: string[]; cwd?: string };

/**
 * The command line for `ag2o lsp`. Relative include directories resolve
 * against `folder`, the first workspace folder, which is also the working
 * directory.
 */
export function serverArguments(configuration: Configuration, folder?: string): ServerCommand {
  const configured = configuration.get<string>("server.path");
  const command =
    typeof configured === "string" && configured.trim() !== "" ? configured.trim() : "ag2o";
  const includes = strings(configuration.get("server.includeDirs")).map((directory) =>
    folder !== undefined && !path.isAbsolute(directory)
      ? path.resolve(folder, directory)
      : directory,
  );
  const args = ["lsp", ...includes.flatMap((directory) => ["--include", directory])];
  args.push(...strings(configuration.get("server.extraArgs")));
  return folder === undefined ? { command, args } : { command, args, cwd: folder };
}

/** Whether `text` is exactly one Unicode code point. */
export function oneCodePoint(text: string): boolean {
  const first = text.codePointAt(0);
  return first !== undefined && text.length === (first > 0xffff ? 2 : 1);
}

export type InputSettings = { enabled: boolean; leader: string; languages: ReadonlySet<string> };

export function inputSettings(configuration: Configuration): InputSettings {
  const leader = configuration.get<string>("input.leader");
  return {
    enabled: configuration.get<boolean>("input.enabled") !== false,
    leader: typeof leader === "string" && oneCodePoint(leader) ? leader : "\\",
    languages: new Set(
      configuration.get<unknown>("input.languages") === undefined
        ? ["agda"]
        : strings(configuration.get("input.languages")),
    ),
  };
}

/** Which inlay hints the server sends (initializationOptions.ag2o.inlayHints). */
export type InlayHintOptions = {
  patternVariables: boolean;
  letBindings: boolean;
  implicitArguments: boolean;
  maxLength: number;
};

/** The server's options, read once when it starts. */
export function initializationOptions(configuration: Configuration): {
  ag2o: { inlayHints: InlayHintOptions };
} {
  const flag = (name: string, fallback: boolean) => {
    const value = configuration.get<unknown>(`inlayHints.${name}`);
    return typeof value === "boolean" ? value : fallback;
  };
  const length = configuration.get<unknown>("inlayHints.maxLength");
  return {
    ag2o: {
      inlayHints: {
        patternVariables: flag("patternVariables", true),
        letBindings: flag("letBindings", true),
        implicitArguments: flag("implicitArguments", false),
        maxLength:
          typeof length === "number" && Number.isInteger(length) && length >= 8 && length <= 200
            ? length
            : 30,
      },
    },
  };
}
