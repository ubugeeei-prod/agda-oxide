// What a VS Code webview sees of three built-in themes: the body class and
// the theme's `--vscode-*` variables that the infoview reads, with the
// values of Light Modern, Dark Modern and High Contrast (VS Code 1.91 on
// Linux). The demo page applies one with `?vscode=light|dark|hc`, so the
// browser tests and the screenshot baselines show the view as VS Code
// hosts it.

import type { Theme } from "./protocol";

type Fixture = { kind: Theme; bodyClass: string; variables: Record<string, string> };

const shared = {
  "font-family": 'system-ui, "Ubuntu", "Droid Sans", sans-serif',
  "font-size": "13px",
  "editor-font-family": '"Droid Sans Mono", "monospace", monospace',
  "editor-font-size": "14px",
};

export const vscodeThemes: Record<string, Fixture> = {
  light: {
    kind: "light",
    bodyClass: "vscode-light",
    variables: {
      ...shared,
      "editor-background": "#ffffff",
      "editor-foreground": "#3b3b3b",
      foreground: "#3b3b3b",
      descriptionForeground: "#3b3b3b",
      "widget-border": "#e5e5e5",
      focusBorder: "#005fb8",
      "textLink-foreground": "#005fb8",
      "list-hoverBackground": "#f2f2f2",
      "list-inactiveSelectionBackground": "#e4e6f1",
      "button-background": "#005fb8",
      "button-foreground": "#ffffff",
      "button-hoverBackground": "#0258a8",
      "button-secondaryBackground": "#e5e5e5",
      "button-secondaryForeground": "#3b3b3b",
      "button-secondaryHoverBackground": "#cccccc",
      "toolbar-hoverBackground": "rgba(184, 184, 184, 0.31)",
      "inputOption-activeBackground": "#bed6ed",
      "inputOption-activeForeground": "#000000",
      "inputOption-activeBorder": "#005fb8",
      "input-background": "#ffffff",
      "input-foreground": "#3b3b3b",
      "input-border": "#cecece",
      "input-placeholderForeground": "#767676",
      "menu-background": "#ffffff",
      "menu-foreground": "#3b3b3b",
      "menu-selectionBackground": "#005fb8",
      "menu-selectionForeground": "#ffffff",
      "widget-shadow": "rgba(0, 0, 0, 0.16)",
      "progressBar-background": "#005fb8",
      "diffEditor-insertedTextBackground": "rgba(156, 204, 44, 0.25)",
      "diffEditor-removedTextBackground": "rgba(255, 0, 0, 0.2)",
      "gitDecoration-addedResourceForeground": "#587c0c",
      "gitDecoration-modifiedResourceForeground": "#895503",
      "editorWarning-foreground": "#bf8803",
      errorForeground: "#f85149",
      "editorInfo-foreground": "#1a85ff",
      "editorHoverWidget-background": "#f8f8f8",
      "editorHoverWidget-foreground": "#3b3b3b",
      "editorHoverWidget-border": "#c8c8c8",
    },
  },
  dark: {
    kind: "dark",
    bodyClass: "vscode-dark",
    variables: {
      ...shared,
      "editor-background": "#1f1f1f",
      "editor-foreground": "#cccccc",
      foreground: "#cccccc",
      descriptionForeground: "#9d9d9d",
      "widget-border": "#313131",
      focusBorder: "#0078d4",
      "textLink-foreground": "#4daafc",
      "list-hoverBackground": "#2a2d2e",
      "list-inactiveSelectionBackground": "#37373d",
      "button-background": "#0078d4",
      "button-foreground": "#ffffff",
      "button-hoverBackground": "#026ec1",
      "button-secondaryBackground": "#313131",
      "button-secondaryForeground": "#cccccc",
      "button-secondaryHoverBackground": "#3c3c3c",
      "toolbar-hoverBackground": "rgba(90, 93, 94, 0.31)",
      "inputOption-activeBackground": "rgba(36, 137, 219, 0.51)",
      "inputOption-activeForeground": "#ffffff",
      "inputOption-activeBorder": "#2488db",
      "input-background": "#313131",
      "input-foreground": "#cccccc",
      "input-border": "#3c3c3c",
      "input-placeholderForeground": "#989898",
      "menu-background": "#1f1f1f",
      "menu-foreground": "#cccccc",
      "menu-selectionBackground": "#0078d4",
      "menu-selectionForeground": "#ffffff",
      "widget-shadow": "rgba(0, 0, 0, 0.36)",
      "progressBar-background": "#0078d4",
      "diffEditor-insertedTextBackground": "rgba(156, 204, 44, 0.2)",
      "diffEditor-removedTextBackground": "rgba(255, 0, 0, 0.2)",
      "gitDecoration-addedResourceForeground": "#81b88b",
      "gitDecoration-modifiedResourceForeground": "#e2c08d",
      "editorWarning-foreground": "#cca700",
      errorForeground: "#f85149",
      "editorInfo-foreground": "#3794ff",
      "editorHoverWidget-background": "#202020",
      "editorHoverWidget-foreground": "#cccccc",
      "editorHoverWidget-border": "#454545",
    },
  },
  hc: {
    kind: "highContrast",
    bodyClass: "vscode-high-contrast",
    variables: {
      ...shared,
      "editor-background": "#000000",
      "editor-foreground": "#ffffff",
      foreground: "#ffffff",
      descriptionForeground: "rgba(255, 255, 255, 0.7)",
      contrastBorder: "#6fc3df",
      "widget-border": "#6fc3df",
      focusBorder: "#f38518",
      "textLink-foreground": "#21a6ff",
      "button-background": "#000000",
      "button-foreground": "#ffffff",
      "button-secondaryBackground": "#000000",
      "button-secondaryForeground": "#ffffff",
      "button-border": "#6fc3df",
      "inputOption-activeBorder": "#6fc3df",
      "input-background": "#000000",
      "input-foreground": "#ffffff",
      "input-border": "#6fc3df",
      "input-placeholderForeground": "rgba(255, 255, 255, 0.7)",
      "menu-background": "#000000",
      "menu-foreground": "#ffffff",
      "menu-selectionForeground": "#ffffff",
      "progressBar-background": "#6fc3df",
      "diffEditor-insertedTextBorder": "#33ff2e",
      "gitDecoration-addedResourceForeground": "#a1e3ad",
      "gitDecoration-modifiedResourceForeground": "#e2c08d",
      "editorWarning-foreground": "#ff0000",
      errorForeground: "#f48771",
      "editorInfo-foreground": "#3794ff",
      "editorHoverWidget-background": "#0c141f",
      "editorHoverWidget-foreground": "#ffffff",
      "editorHoverWidget-border": "#6fc3df",
    },
  },
};

/** Dress the page as a VS Code webview with the theme `name`. */
export const applyVscodeTheme = (name: string): Theme | undefined => {
  const fixture = vscodeThemes[name];
  if (!fixture) return undefined;
  document.body.classList.add(fixture.bodyClass, "solo");
  for (const [key, value] of Object.entries(fixture.variables))
    document.body.style.setProperty(`--vscode-${key}`, value);
  return fixture.kind;
};
