// The Agda core, compiled by ag2o build --target js, behind plain numbers
// and arrays. The core counts in UTF-16 code units, as the DOM and the
// language server do, so offsets pass through unchanged.
import * as agda from "../generated/editor_core.mjs";
import type { Document, List, Range } from "../generated/editor_core.mjs";

export type Selection = { anchor: number; head: number };

function list<A>(items: readonly A[]): List<A> {
  let result: List<A> = { tag: 0 };
  for (let i = items.length - 1; i >= 0; i--) result = { tag: 1, f0: items[i], f1: result };
  return result;
}

function array<A>(items: List<A>): A[] {
  const out: A[] = [];
  for (let l = items; l.tag === 1; l = l.f1) out.push(l.f0);
  return out;
}

// Offsets, counts and times are naturals below 2⁵³, which the backend holds
// as numbers; the conversions check that they stay so.
const nat = agda.natFromNumber;
const num = agda.natToNumber;

/** Cut text into the chunks the core expects: at most 1024 code units and
 * 64 lines, after a line feed where possible, never inside a surrogate
 * pair. Line endings become "\n". */
export function chunks(raw: string): string[] {
  const text = raw.includes("\r") ? raw.replace(/\r\n?/g, "\n") : raw;
  const out: string[] = [];
  let i = 0;
  while (i < text.length) {
    let j = Math.min(text.length, i + 1024);
    let k = i;
    let lines = 0;
    while (lines < 64) {
      const feed = text.indexOf("\n", k);
      if (feed < 0 || feed >= j) break;
      k = feed + 1;
      lines++;
    }
    if (lines === 64) j = k;
    else if (j < text.length) {
      const feed = text.lastIndexOf("\n", j - 1);
      if (feed >= i) j = feed + 1;
    }
    if (j < text.length && (text.charCodeAt(j - 1) & 0xfc00) === 0xd800) j--;
    out.push(text.slice(i, j));
    i = j;
  }
  return out;
}

/** An immutable document; every command returns a new one. */
export class Doc {
  private constructor(readonly state: Document) {}

  static open(text: string) {
    return new Doc(agda.open_text(list(chunks(text))));
  }

  get version() {
    return num(agda.version(this.state));
  }
  get length() {
    return num(agda.text_size(this.state));
  }
  get lineCount() {
    return num(agda.line_count(this.state));
  }
  lineStart(line: number) {
    return num(agda.line_start(nat(line), this.state));
  }
  lineOf(offset: number) {
    return num(agda.line_of(nat(offset), this.state));
  }
  /** The text from offset `from` to offset `to`. */
  read(from: number, to: number) {
    let out = "";
    for (let l = agda.segments(nat(from), nat(to), this.state); l.tag === 1; l = l.f1) {
      out += l.f0.source.slice(num(l.f0.from), num(l.f0.to));
    }
    return out;
  }
  /** The text of lines `first` to `last`, without their line feeds. */
  lines(first: number, last: number) {
    const end = last + 1 < this.lineCount ? this.lineStart(last + 1) : this.length;
    return this.read(this.lineStart(first), end)
      .split("\n")
      .slice(0, last - first + 1);
  }
  text() {
    return this.read(0, this.length);
  }
  get selections(): Selection[] {
    return array(agda.selections(this.state)).map(({ anchor, head }) => ({
      anchor: num(anchor),
      head: num(head),
    }));
  }

  select(selections: readonly Selection[]) {
    const ranges: Range[] = selections.map(({ anchor, head }) => ({
      anchor: nat(anchor),
      head: nat(head),
    }));
    return new Doc(agda.select(list(ranges), this.state));
  }
  type(text: string, time = performance.now()) {
    const t = nat(Math.floor(time));
    if (text.length <= 1024 && !text.includes("\r")) {
      return new Doc(agda.type_text(t, text, this.state));
    }
    return new Doc(agda.paste(t, list(chunks(text)), this.state));
  }
  /** Type as a history entry of its own, which undo takes back alone. */
  typeApart(text: string, time = performance.now()) {
    return new Doc(agda.type_apart(nat(Math.floor(time)), text, this.state));
  }
  backspace(time = performance.now()) {
    return new Doc(agda.backspace(nat(Math.floor(time)), this.state));
  }
  deleteForward(time = performance.now()) {
    return new Doc(agda.delete_forward(nat(Math.floor(time)), this.state));
  }
  undo() {
    return new Doc(agda.undo(this.state));
  }
  redo() {
    return new Doc(agda.redo(this.state));
  }
  moveHorizontal(back: boolean, extend: boolean) {
    return new Doc(agda.move_horizontal(back, extend, this.state));
  }
  moveVertical(up: boolean, extend: boolean) {
    return new Doc(agda.move_vertical(up, extend, this.state));
  }
}
