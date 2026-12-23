import * as monaco from "monaco-editor/editor/editor.api.js";
import "monaco-editor/editor/contrib/gotoSymbol/browser/goToCommands.js";
import "monaco-editor/editor/contrib/gotoSymbol/browser/link/goToDefinitionAtPosition.js";
import "monaco-editor/editor/contrib/hover/browser/hoverContribution.js";
import "monaco-editor/editor/contrib/semanticTokens/browser/documentSemanticTokens.js";
import "monaco-editor/editor/contrib/suggest/browser/suggestController.js";
// Standard editing commands: word and word-part movement and deletion
// (Option+Arrow on macOS, Ctrl+Arrow elsewhere), line moves and copies,
// multiple cursors, comments, selection expansion, bracket matching, caret
// transposition, cursor undo, and find.
import "monaco-editor/editor/contrib/bracketMatching/browser/bracketMatching.js";
import "monaco-editor/editor/contrib/caretOperations/browser/caretOperations.js";
import "monaco-editor/editor/contrib/caretOperations/browser/transpose.js";
import "monaco-editor/editor/contrib/comment/browser/comment.js";
import "monaco-editor/editor/contrib/cursorUndo/browser/cursorUndo.js";
import "monaco-editor/editor/contrib/find/browser/findController.js";
import "monaco-editor/editor/contrib/linesOperations/browser/linesOperations.js";
import "monaco-editor/editor/contrib/multicursor/browser/multicursor.js";
import "monaco-editor/editor/contrib/smartSelect/browser/smartSelect.js";
import "monaco-editor/editor/contrib/wordOperations/browser/wordOperations.js";
import "monaco-editor/editor/contrib/wordPartOperations/browser/wordPartOperations.js";
import EditorWorker from "monaco-editor/editor/editor.worker.js?worker";
import { registerAgda } from "./agda_language";
import type { Diagnostic, NavigationReply, NavigationRequest } from "./checker";
import { builtinScheme, connectDocumentNavigation } from "./document_navigation";
import { translate } from "./input_method";
import { defineTheme, editorTheme } from "./themes";

export type Range = Diagnostic["range"];

const severities = [
  monaco.MarkerSeverity.Error,
  monaco.MarkerSeverity.Warning,
  monaco.MarkerSeverity.Info,
  monaco.MarkerSeverity.Hint,
];

// The design's code face: IBM Plex Mono, with JuliaMono for mathematical
// symbols, at 16/27 without ligatures. The faces load from the design CSS.
const fontFamily = '"IBM Plex Mono", JuliaMono, "DejaVu Sans Mono", monospace';

type Media = {
  /** Whether the reader asked for less motion. */
  reducedMotion: boolean;
  /** Whether the page has the width of a phone. */
  narrow: boolean;
};

/** The options that follow the page's width. */
function widthOptions(narrow: boolean, wrap: boolean) {
  return {
    lineDecorationsWidth: narrow ? 14 : 20,
    lineHeight: narrow ? 24 : 27,
    wordWrap: wrap || narrow ? ("on" as const) : ("off" as const),
  };
}

function editorOptions(
  { reducedMotion, narrow }: Media,
  wrap: boolean,
): monaco.editor.IStandaloneEditorConstructionOptions {
  return {
    automaticLayout: true,
    bracketPairColorization: { enabled: false },
    cursorBlinking: reducedMotion ? "solid" : "blink",
    editContext: !window.matchMedia("(pointer: coarse)").matches,
    folding: false,
    fixedOverflowWidgets: true,
    fontFamily,
    fontLigatures: false,
    fontSize: 16,
    guides: { indentation: false },
    hideCursorInOverviewRuler: true,
    letterSpacing: 0,
    // The numbers take only the digits the line count needs, and a clear gap
    // separates them from the code.
    glyphMargin: false,
    lineNumbersMinChars: 2,
    minimap: { enabled: false },
    overviewRulerBorder: false,
    overviewRulerLanes: 0,
    padding: { top: 14, bottom: 42 },
    quickSuggestions: { other: true, comments: false, strings: false },
    // The checker's semantic tokens color names by what they resolved to.
    "semanticHighlighting.enabled": true,
    wordBasedSuggestions: "off",
    // The current line shows in its number, not as a band over the stone.
    renderLineHighlight: "none",
    scrollBeyondLastLine: false,
    scrollbar: { useShadows: false, verticalScrollbarSize: 6, horizontalScrollbarSize: 6 },
    theme: editorTheme,
    smoothScrolling: !reducedMotion,
    stickyScroll: { enabled: false },
    // Agda source is meant to contain these characters.
    unicodeHighlight: { ambiguousCharacters: false, nonBasicASCII: false },
    ...widthOptions(narrow, wrap),
  };
}

/** Monaco counts lines and columns from one, the checker from zero. */
function rangeOf({ start, end }: Range) {
  return {
    startLineNumber: start.line + 1,
    startColumn: start.character + 1,
    endLineNumber: end.line + 1,
    endColumn: end.character + 1,
  };
}

const markerOf = ({ range, message, severity }: Diagnostic): monaco.editor.IMarkerData => ({
  severity: severities[severity - 1] ?? monaco.MarkerSeverity.Error,
  message,
  ...rangeOf(range),
});

const selectionOf = (range: monaco.IRange) =>
  monaco.Selection.fromRange(monaco.Range.lift(range), monaco.SelectionDirection.LTR);

export function createAgdaEditor(
  container: HTMLElement,
  overlays: HTMLElement,
  source: string,
  onBackStateChange: (canGoBack: boolean) => void,
  navigate: (request: NavigationRequest) => Promise<NavigationReply>,
  { ariaLabel = "Agda source", wrap = false } = {},
) {
  globalThis.MonacoEnvironment = { getWorker: () => new EditorWorker() };
  registerAgda(monaco);
  defineTheme(monaco);

  const reducedMotion = window.matchMedia("(prefers-reduced-motion: reduce)").matches;
  const narrow = window.matchMedia("(max-width: 820px)");
  const model = monaco.editor.createModel(
    source,
    "agda",
    monaco.Uri.parse("inmemory://playground/document.agda"),
  );
  const navigation = connectDocumentNavigation(model, navigate);
  const editor = monaco.editor.create(container, {
    model,
    ariaLabel,
    overflowWidgetsDomNode: overlays,
    ...editorOptions({ reducedMotion, narrow: narrow.matches }, wrap),
  });
  narrow.addEventListener("change", ({ matches }) =>
    editor.updateOptions(widthOptions(matches, wrap)),
  );
  bindInputMethod(editor, model);

  let previous: monaco.Selection | null = null;

  function setPrevious(selection: monaco.Selection | null) {
    previous = selection;
    onBackStateChange(selection !== null);
  }

  function show(selection: monaco.Selection) {
    editor.setSelection(selection);
    editor.revealRangeInCenterIfOutsideViewport(
      selection,
      reducedMotion ? monaco.editor.ScrollType.Immediate : monaco.editor.ScrollType.Smooth,
    );
    editor.focus();
    if (narrow.matches) container.scrollIntoView({ block: "nearest" });
  }

  // Return from a builtin module to the editable source.
  function showSource() {
    if (editor.getModel() === model) return;
    editor.setModel(model);
    editor.updateOptions({ readOnly: false });
    onBackStateChange(previous !== null);
  }

  function jump(selection: monaco.Selection) {
    showSource();
    const from = editor.getSelection();
    if (from && !from.equalsSelection(selection)) setPrevious(from);
    show(selection);
  }

  // Go to Definition into an embedded builtin module shows it read-only in
  // this editor. Back returns to the source.
  function openBuiltin(target: monaco.editor.ITextModel, at?: monaco.IRange | monaco.IPosition) {
    const from = editor.getModel() === model ? editor.getSelection() : null;
    if (from) setPrevious(from);
    editor.setModel(target);
    editor.updateOptions({ readOnly: true });
    onBackStateChange(true);
    const range =
      at && "startLineNumber" in at
        ? at
        : at
          ? monaco.Range.fromPositions(at)
          : new monaco.Range(1, 1, 1, 1);
    show(selectionOf(range));
  }

  monaco.editor.registerEditorOpener({
    openCodeEditor(source, resource, selectionOrPosition) {
      const target = monaco.editor.getModel(resource);
      if (source !== editor || resource.scheme !== builtinScheme || !target) return false;
      openBuiltin(target, selectionOrPosition);
      return true;
    },
  });

  model.onDidChangeContent(() => {
    if (previous) setPrevious(null);
  });

  // Monaco measures glyphs once; measure again after the web font arrives.
  void Promise.all([
    document.fonts.load('16px "IBM Plex Mono"'),
    document.fonts.load("16px JuliaMono", "∀λ≡ℕ"),
  ]).then(() => monaco.editor.remeasureFonts());

  return {
    model,
    updateOutline: navigation.update,
    runAction: async (action: string) => {
      editor.focus();
      // Ask the checker first, so the hover opens with its answer.
      const position = editor.getPosition();
      if (action === "editor.action.showHover" && position && editor.getModel() === model) {
        await navigation.prefetchHover(position);
      }
      editor.trigger("toolbar", action, undefined);
    },
    jumpToDeclaration: async () => {
      const position = editor.getModel() === model ? editor.getPosition() : null;
      const location = position && (await navigation.definitionAt(position));
      if (!location) {
        editor.focus();
        return;
      }
      if (location.uri.toString() === model.uri.toString()) {
        jump(selectionOf(location.range));
        return;
      }
      const target = monaco.editor.getModel(location.uri);
      if (target) openBuiltin(target, location.range);
    },
    goBack: () => {
      const selection = previous;
      const away = editor.getModel() !== model;
      if (!selection && !away) return;
      setPrevious(null);
      showSource();
      if (selection) show(selection);
      else editor.focus();
    },
    onCursor: (report: (line: number, column: number) => void) =>
      editor.onDidChangeCursorPosition(({ position }) =>
        report(position.lineNumber, position.column),
      ),
    replaceSource: (text: string, { resetUndo = false } = {}) => {
      showSource();
      if (resetUndo) {
        model.setValue(text);
        editor.setPosition({ lineNumber: 1, column: 1 });
      } else {
        editor.pushUndoStop();
        editor.executeEdits("example", [{ range: model.getFullModelRange(), text }], () => [
          new monaco.Selection(1, 1, 1, 1),
        ]);
        editor.pushUndoStop();
      }
      editor.setScrollTop(0);
    },
    insertSymbol: (text: string) => {
      showSource();
      const selection = editor.getSelection();
      if (!selection) return;
      const { lineNumber, column } = selection.getStartPosition();
      editor.pushUndoStop();
      editor.executeEdits("symbol-key", [{ range: selection, text }], () => [
        new monaco.Selection(lineNumber, column + text.length, lineNumber, column + text.length),
      ]);
      editor.pushUndoStop();
      editor.focus();
    },
    reveal: (range: Range) => jump(selectionOf(rangeOf(range))),
    showMarkers: (diagnostics: readonly Diagnostic[]) =>
      monaco.editor.setModelMarkers(model, "agx", diagnostics.map(markerOf)),
  };
}

// Space or Tab after `\abbreviation` replaces it with its symbol, as in Agda's
// Emacs mode. Space is kept and Tab is consumed. Undo restores the
// abbreviation. Space is handled after insertion so that virtual keyboards,
// which do not report key codes, also translate.
function bindInputMethod(
  editor: monaco.editor.IStandaloneCodeEditor,
  model: monaco.editor.ITextModel,
) {
  // Replaces the abbreviation ending at `column`, then places the cursor
  // `skip` columns after the symbol.
  function expand(line: number, column: number, skip: number) {
    const translation = translate(model.getLineContent(line).slice(0, column - 1));
    if (!translation) return false;
    const start = column - translation.length;
    const cursor = start + translation.symbol.length + skip;
    editor.pushUndoStop();
    editor.executeEdits(
      "agda-input",
      [{ range: new monaco.Range(line, start, line, column), text: translation.symbol }],
      () => [new monaco.Selection(line, cursor, line, cursor)],
    );
    editor.pushUndoStop();
    return true;
  }

  editor.onKeyDown((event) => {
    const plain = !(event.shiftKey || event.ctrlKey || event.altKey || event.metaKey);
    if (event.keyCode !== monaco.KeyCode.Tab || !plain) return;
    const selections = editor.getSelections();
    if (selections?.length !== 1 || !selections[0].isEmpty()) return;
    const { lineNumber, column } = selections[0].getPosition();
    if (expand(lineNumber, column, 0)) {
      event.preventDefault();
      event.stopPropagation();
    }
  });

  model.onDidChangeContent(({ changes, isUndoing, isRedoing, isFlush }) => {
    if (isUndoing || isRedoing || isFlush || changes.length !== 1) return;
    const [{ text, range, rangeLength }] = changes;
    if (text !== " " || rangeLength !== 0) return;
    const { startLineNumber: line, startColumn: column } = range;
    // The model rejects edits while it reports a change, so translate after.
    queueMicrotask(() => {
      const space = new monaco.Range(line, column, line, column + 1);
      if (model.getValueInRange(space) === " ") expand(line, column, 1);
    });
  });
}
