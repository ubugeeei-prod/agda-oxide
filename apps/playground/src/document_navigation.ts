import * as monaco from "monaco-editor/editor/editor.api.js";
import type { DocumentSymbol, NavigationReply, NavigationRequest, Position } from "./checker";

type Navigate = (request: NavigationRequest) => Promise<NavigationReply>;

type Location = { uri: monaco.Uri; range: monaco.Range };

/** The token types and modifiers of the language server's semantic tokens,
 * in the order of the legend it advertises. */
export const semanticLegend: monaco.languages.SemanticTokensLegend = {
  tokenTypes: [
    "keyword",
    "operator",
    "comment",
    "pragma",
    "hole",
    "string",
    "number",
    "namespace",
    "type",
    "struct",
    "enumMember",
    "function",
    "property",
    "variable",
    "postulate",
    "primitive",
    "sort",
    "macro",
  ],
  tokenModifiers: ["declaration", "defaultLibrary"],
};

/** The read-only documents of the embedded builtin modules. */
export const builtinScheme = "agx-builtin";

// Hover and Go to Definition ask the checker's navigation index, which knows
// scope, imports, operators, locals, and builtins. Until the checker has
// indexed the current revision, a textual lookup in the parsed outline of the
// same revision answers, and says that it is only a textual match.
export function connectDocumentNavigation(model: monaco.editor.ITextModel, navigate: Navigate) {
  const names = new Map<string, DocumentSymbol | null>();
  const operators = new Map<string, DocumentSymbol | null>();
  let version = -1;

  function update(symbols: readonly DocumentSymbol[]) {
    semanticChanged.fire();
    names.clear();
    operators.clear();
    version = model.getVersionId();
    for (const symbol of symbols) {
      if (symbol.location.uri !== model.uri.toString()) continue;
      const { name } = symbol;
      names.set(name, names.has(name) ? null : symbol);
      // An operator with one fixed part is written without its holes at a
      // use site, for example [_++_] as [++] and [_∎] as [∎].
      const part = name.replace(/^_|_$/g, "");
      if (part !== name && part !== "" && !part.includes("_")) {
        operators.set(part, operators.has(part) ? null : symbol);
      }
    }
  }

  // Textual fallback: the word under the cursor among the outline's names.
  function textualDeclarationAt(position: monaco.Position) {
    if (model.getVersionId() !== version) return;
    const word = model.getWordAtPosition(position);
    if (!word) return;
    const line = model.getLineContent(position.lineNumber);
    if (line[word.startColumn - 2] === "." || line[word.endColumn - 1] === ".") return;
    // A bare name and an operator part can share a spelling in the outline.
    // Leave it unresolved when the outline cannot tell which one was meant.
    if (names.has(word.word) && operators.has(word.word)) return;
    const symbol = names.get(word.word) ?? operators.get(word.word);
    if (symbol) return { symbol, word };
  }

  function request(method: "textDocument/hover" | "textDocument/definition", at: monaco.Position) {
    return navigate({ method, version: model.getVersionId(), position: toServer(at) });
  }

  // Load a builtin module the first time a definition points into it.
  async function builtinModel(uri: string) {
    const resource = monaco.Uri.parse(uri);
    const existing = monaco.editor.getModel(resource);
    if (existing) return existing;
    const reply = await navigate({ method: "agx/virtualDocument", params: { uri } });
    const text = (reply.result as { text?: unknown } | null)?.text;
    if (!reply.available || typeof text !== "string") return;
    return monaco.editor.getModel(resource) ?? monaco.editor.createModel(text, "agda", resource);
  }

  async function definitionAt(position: monaco.Position): Promise<Location | undefined> {
    const reply = await request("textDocument/definition", position);
    if (!reply.available) {
      const declaration = textualDeclarationAt(position);
      if (declaration) return { uri: model.uri, range: rangeOf(declaration.symbol) };
      return;
    }
    const location = reply.result as { uri: string; range: ServerRange } | null;
    if (!location) return;
    if (location.uri === model.uri.toString()) {
      return { uri: model.uri, range: fromServer(location.range) };
    }
    if (location.uri.startsWith(`${builtinScheme}:`)) {
      const target = await builtinModel(location.uri);
      if (target) return { uri: target.uri, range: fromServer(location.range) };
    }
  }

  monaco.languages.registerDefinitionProvider("agda", {
    async provideDefinition(document, position) {
      if (document !== model) return;
      return definitionAt(position);
    },
  });

  // Checked hovers of the current revision by position. The editor can drop
  // a pending hover when the page moves; a known answer is given at once.
  const hovers = new Map<string, monaco.languages.Hover | null>();
  let hoverVersion = -1;

  async function hoverAt(position: monaco.Position) {
    const current = model.getVersionId();
    if (current !== hoverVersion) {
      hovers.clear();
      hoverVersion = current;
    }
    const key = `${position.lineNumber}:${position.column}`;
    const known = hovers.get(key);
    if (known !== undefined) return known ?? undefined;
    const reply = await request("textDocument/hover", position);
    if (reply.available) {
      const hover = reply.result as { contents: { value: string }; range: ServerRange } | null;
      const answer = hover
        ? { range: fromServer(hover.range), contents: [{ value: hover.contents.value }] }
        : null;
      if (model.getVersionId() === current) hovers.set(key, answer);
      return answer ?? undefined;
    }
    const declaration = textualDeclarationAt(position);
    if (!declaration) return;
    const { symbol, word } = declaration;
    const source = model.getLineContent(symbol.location.range.start.line + 1).trim();
    return {
      range: new monaco.Range(
        position.lineNumber,
        word.startColumn,
        position.lineNumber,
        word.endColumn,
      ),
      contents: [
        { value: "Textual match in this document; the checker has not indexed this revision" },
        { value: `\`\`\`agda\n${source.slice(0, 512)}\n\`\`\`` },
      ],
    };
  }

  monaco.languages.registerHoverProvider("agda", {
    provideHover(document, position) {
      if (document !== model) return;
      if (model.getVersionId() === hoverVersion) {
        const known = hovers.get(`${position.lineNumber}:${position.column}`);
        if (known !== undefined) return known ?? undefined;
      }
      return hoverAt(position);
    },
  });

  // Semantic tokens of the revision the checker last indexed. The editor asks
  // again whenever a check of a new revision arrives; until then, or when the
  // checker has no index, the lexical grammar colors the text.
  const semanticChanged = new monaco.Emitter<void>();
  monaco.languages.registerDocumentSemanticTokensProvider("agda", {
    onDidChange: semanticChanged.event,
    getLegend: () => semanticLegend,
    async provideDocumentSemanticTokens(document) {
      if (document !== model) return null;
      const reply = await navigate({
        method: "textDocument/semanticTokens/full",
        version: model.getVersionId(),
      });
      const data = (reply.result as { data?: unknown } | null)?.data;
      if (!reply.available || !Array.isArray(data)) return null;
      return { data: Uint32Array.from(data as number[]) };
    },
    releaseDocumentSemanticTokens() {},
  });

  monaco.languages.registerCompletionItemProvider("agda", {
    provideCompletionItems(document, position) {
      const suggestions: monaco.languages.CompletionItem[] = [];
      if (document !== model) return { suggestions };
      const word = model.getWordUntilPosition(position);
      const line = model.getLineContent(position.lineNumber);
      if (line[word.startColumn - 2] === ".") return { suggestions };
      const range = new monaco.Range(
        position.lineNumber,
        word.startColumn,
        position.lineNumber,
        model.getWordAtPosition(position)?.endColumn ?? word.endColumn,
      );
      for (const [name, symbol] of names) {
        if (!symbol || !name.startsWith(word.word)) continue;
        suggestions.push({
          label: name,
          insertText: name,
          kind: completionKind(symbol.kind),
          detail: "Document declaration",
          range,
        });
        if (suggestions.length === 64) break;
      }
      return { suggestions };
    },
  });

  return { update, definitionAt, prefetchHover: hoverAt };
}

type ServerRange = { start: Position; end: Position };

// Monaco counts lines and columns from one in UTF-16 units, the server from
// zero.
function toServer(position: monaco.Position): Position {
  return { line: position.lineNumber - 1, character: position.column - 1 };
}

function fromServer({ start, end }: ServerRange) {
  return new monaco.Range(start.line + 1, start.character + 1, end.line + 1, end.character + 1);
}

function rangeOf({ location: { range } }: DocumentSymbol) {
  return fromServer(range);
}

function completionKind(kind: number) {
  const kinds = monaco.languages.CompletionItemKind;
  switch (kind) {
    case 2:
      return kinds.Module;
    case 8:
      return kinds.Field;
    case 9:
      return kinds.Constructor;
    case 10:
      return kinds.Class;
    default:
      return kinds.Function;
  }
}
