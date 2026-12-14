import { reference } from "./input_method";

/** Lists abbreviation and symbol pairs from the input method's reference. */
export function renderInputReference(list: HTMLDListElement) {
  list.replaceChildren(
    ...reference.map(([abbreviation, symbol]) => {
      const pair = document.createElement("div");
      const key = document.createElement("dt");
      key.textContent = `\\${abbreviation}`;
      const glyph = document.createElement("dd");
      glyph.textContent = symbol;
      pair.append(key, glyph);
      return pair;
    }),
  );
}
