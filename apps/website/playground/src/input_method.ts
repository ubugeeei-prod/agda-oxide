// A subset of Agda's Emacs input method. Each abbreviation maps to the first
// candidate that `agda-input.el` offers for it, so `\u` is ↑ and `\GP` is Ψ.

const symbols: Record<string, string> = {
  // Arrows.
  to: "→",
  r: "→",
  "r-": "→",
  "->": "→",
  l: "←",
  "l-": "←",
  "<-": "←",
  "=>": "⇒",
  lr: "↔",
  u: "↑",
  d: "↓",
  "|->": "↦",
  // Binders and logic.
  all: "∀",
  forall: "∀",
  ex: "∃",
  exists: "∃",
  lambda: "λ",
  "Gl-": "ƛ",
  neg: "¬",
  and: "∧",
  or: "∨",
  top: "⊤",
  bot: "⊥",
  "|-": "⊢",
  // Relations.
  "==": "≡",
  "==n": "≢",
  equiv: "≡",
  "=n": "≠",
  ne: "≠",
  "~": "∼",
  "~~": "≈",
  "<=": "≤",
  le: "≤",
  ">=": "≥",
  ge: "≥",
  in: "∈",
  notin: "∉",
  sub: "⊂",
  "sub=": "⊆",
  // Operations and structure.
  o: "∘",
  circ: "∘",
  x: "×",
  times: "×",
  "u+": "⊎",
  un: "∪",
  i: "∩",
  ".": "∙",
  cdot: "·",
  "::": "∷",
  qed: "∎",
  Sigma: "Σ",
  Pi: "Π",
  infty: "∞",
  ell: "ℓ",
  "'": "′",
  // Brackets.
  "<": "⟨",
  ">": "⟩",
  "[[": "⟦",
  "]]": "⟧",
  "{{": "⦃",
  "}}": "⦄",
  // Blackboard bold.
  bN: "ℕ",
  bZ: "ℤ",
  bQ: "ℚ",
  bR: "ℝ",
  bB: "𝔹",
  // Greek letters, by Agda's short names and by TeX names.
  Ga: "α",
  GA: "Α",
  Gb: "β",
  GB: "Β",
  Gg: "γ",
  GG: "Γ",
  Gd: "δ",
  GD: "Δ",
  Ge: "ε",
  GE: "Ε",
  Gz: "ζ",
  GZ: "Ζ",
  Gh: "η",
  GH: "Η",
  Gth: "θ",
  GTH: "Θ",
  Gi: "ι",
  GI: "Ι",
  Gk: "κ",
  GK: "Κ",
  Gl: "λ",
  GL: "Λ",
  Gm: "μ",
  GM: "Μ",
  Gn: "ν",
  GN: "Ν",
  Gx: "ξ",
  GX: "Ξ",
  Gr: "ρ",
  GR: "Ρ",
  Gs: "σ",
  GS: "Σ",
  Gt: "τ",
  GT: "Τ",
  Gu: "υ",
  GU: "Υ",
  Gf: "φ",
  GF: "Φ",
  Gc: "χ",
  GC: "Χ",
  Gp: "ψ",
  GP: "Ψ",
  Go: "ω",
  GO: "Ω",
  alpha: "α",
  beta: "β",
  gamma: "γ",
  Gamma: "Γ",
  delta: "δ",
  Delta: "Δ",
  epsilon: "ϵ",
  theta: "θ",
  kappa: "κ",
  mu: "μ",
  pi: "π",
  rho: "ρ",
  sigma: "σ",
  tau: "τ",
  phi: "ϕ",
  psi: "ψ",
  omega: "ω",
  Omega: "Ω",
};

const subscripts = "₀₁₂₃₄₅₆₇₈₉";
const superscripts = "⁰¹²³⁴⁵⁶⁷⁸⁹";
for (let digit = 0; digit <= 9; digit++) {
  symbols[`_${digit}`] = subscripts.charAt(digit);
  symbols[`^${digit}`] = superscripts.charAt(digit);
}

/** The symbol that `\abbreviation` stands for, if any. */
export function lookup(abbreviation: string): string | undefined {
  return Object.hasOwn(symbols, abbreviation) ? symbols[abbreviation] : undefined;
}

export type Translation = {
  /** Number of UTF-16 code units to replace, ending at the cursor. */
  length: number;
  symbol: string;
};

// An abbreviation runs from the last backslash to the cursor and contains
// neither whitespace nor another backslash.
const pending = /\\([^\s\\]+)$/;

/**
 * Translates the abbreviation that ends at the cursor. `before` is the text of
 * the cursor's line up to the cursor.
 */
export function translate(before: string): Translation | undefined {
  const match = pending.exec(before);
  if (!match) return undefined;
  const symbol = lookup(match[1]);
  return symbol === undefined ? undefined : { length: match[0].length, symbol };
}

/** Abbreviations shown in the reference table, in reading order. */
export const reference: readonly (readonly [string, string])[] = [
  "to",
  "l",
  "=>",
  "all",
  "ex",
  "lambda",
  "==",
  "=n",
  "<=",
  ">=",
  "top",
  "bot",
  "neg",
  "and",
  "or",
  "x",
  "u+",
  "o",
  "::",
  "<",
  ">",
  "[[",
  "]]",
  "bN",
  "Sigma",
  "Pi",
  "Gl",
  "Ga",
  "Gs",
  "GS",
  "_1",
  "^2",
].map((abbreviation) => [abbreviation, symbols[abbreviation]] as const);
