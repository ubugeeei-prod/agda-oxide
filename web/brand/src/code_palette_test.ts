import { describe, expect, it } from "vite-plus/test";
import { backgrounds, code, semanticColors } from "./code_palette.ts";

function luminance(hex: string) {
  const channels = [1, 3, 5].map((index) => parseInt(hex.slice(index, index + 2), 16) / 255);
  const [r, g, b] = channels.map((channel) =>
    channel <= 0.03928 ? channel / 12.92 : ((channel + 0.055) / 1.055) ** 2.4,
  );
  return 0.2126 * r + 0.7152 * g + 0.0722 * b;
}

function contrast(foreground: string, background: string) {
  const [light, dark] = [luminance(foreground), luminance(background)].sort((a, b) => b - a);
  return (light + 0.05) / (dark + 0.05);
}

describe("code palette", () => {
  it("should keep WCAG AA contrast on every stone background", () => {
    for (const background of backgrounds) {
      for (const [name, color] of Object.entries(code)) {
        expect(contrast(color, background), `${name} on ${background}`).toBeGreaterThanOrEqual(4.5);
      }
    }
  });

  it("should give the kinds the checker tells apart their own colors", () => {
    const kinds = [
      "namespace",
      "type",
      "enumMember",
      "function",
      "property",
      "postulate",
      "primitive",
    ];
    const colors = kinds.map((kind) => semanticColors[kind]);
    expect(new Set(colors).size).toBe(kinds.length);
    expect(colors).not.toContain(code.ink);
  });
});
