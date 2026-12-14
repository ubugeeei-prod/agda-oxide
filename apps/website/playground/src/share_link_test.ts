import { describe, expect, it } from "vite-plus/test";
import {
  encodeShareFragment,
  fromBase64Url,
  maxSourceBytes,
  readShareFragment,
  toBase64Url,
} from "./share_link";

const agda = `module Unicode where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- ∀ λ → ≡ ⟨ ⟩ ∎ ℕ 𝟙 ⊤ ⊥ ∷ 「型」 🙂
+-identityʳ : ∀ n → n + zero ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = +-identityʳ n
`;

const codecs = [
  { name: "compressed", codec: { compress: true } },
  { name: "uncompressed", codec: { compress: false } },
];

describe("Share links", () => {
  for (const { name, codec } of codecs) {
    it(`should round-trip ${name} Unicode-heavy Agda source and its example`, async () => {
      const fragment = await encodeShareFragment({ source: agda, example: "vectors" }, codec);
      expect(fragment).toMatch(codec.compress ? /^code=1d\./ : /^code=1u\./);
      expect(await readShareFragment(`#${fragment}`)).toEqual({
        kind: "document",
        document: { source: agda, example: "vectors" },
      });
    });

    it(`should round-trip an empty ${name} source`, async () => {
      const fragment = await encodeShareFragment({ source: "" }, codec);
      expect(await readShareFragment(fragment)).toEqual({
        kind: "document",
        document: { source: "" },
      });
    });

    it(`should accept ${name} sources up to the bound and refuse larger ones`, async () => {
      const largest = "x".repeat(maxSourceBytes);
      const fragment = await encodeShareFragment({ source: largest }, codec);
      expect(await readShareFragment(fragment)).toEqual({
        kind: "document",
        document: { source: largest },
      });
      await expect(encodeShareFragment({ source: `${largest}x` }, codec)).rejects.toThrow(
        RangeError,
      );
    });
  }

  it("should count the bound in UTF-8 bytes", async () => {
    await expect(
      encodeShareFragment({ source: "≡".repeat(maxSourceBytes / 3 + 1) }),
    ).rejects.toThrow(RangeError);
  });

  it("should refuse a compressed link that expands beyond the bound", async () => {
    // A short link whose code inflates to four times the bound.
    const stream = new Blob([new TextEncoder().encode("z".repeat(4 * maxSourceBytes))])
      .stream()
      .pipeThrough(new CompressionStream("deflate-raw"));
    const bomb = toBase64Url(new Uint8Array(await new Response(stream).arrayBuffer()));
    expect(bomb.length).toBeLessThan(2000);
    expect(await readShareFragment(`code=1d.${bomb}`)).toEqual({
      kind: "invalid",
      reason: "The shared code is too large.",
    });
  });

  it("should report corrupted, truncated, or unknown links as invalid", async () => {
    const fragment = await encodeShareFragment({ source: agda });
    const payload = new URLSearchParams(fragment).get("code") ?? "";
    const invalid = [
      `code=${payload.slice(0, payload.length - 7)}`,
      `code=1d.${payload.slice(3).split("").reverse().join("")}`,
      "code=1d.!!!!",
      "code=1u.A",
      `code=1u.${toBase64Url(new Uint8Array([0xff, 0xfe, 0xfd]))}`,
      "code=2d.AAAA",
      "code=",
      `code=1u.${"A".repeat(maxSourceBytes * 2)}`,
      `code=1u.QQ&example=<script>`,
    ];
    for (const link of invalid) {
      expect([link.slice(0, 40), (await readShareFragment(link)).kind]).toEqual([
        link.slice(0, 40),
        "invalid",
      ]);
    }
  });

  it("should ignore fragments that are not share links", async () => {
    expect(await readShareFragment("")).toEqual({ kind: "none" });
    expect(await readShareFragment("#editor")).toEqual({ kind: "none" });
  });

  it("should encode base64url without padding and decode it back", () => {
    for (let length = 0; length < 8; length++) {
      const bytes = Uint8Array.from({ length }, (_, i) => (i * 97 + 251) % 256);
      const text = toBase64Url(bytes);
      expect(text).toMatch(/^[A-Za-z0-9_-]*$/);
      expect(fromBase64Url(text)).toEqual(bytes);
    }
  });
});
