import { describe, expect, it } from "vite-plus/test";
import {
  boundsFor,
  clamp,
  maxInspectorWidth,
  minEditorWidth,
  minInspectorWidth,
  parseStoredWidth,
} from "./inspector_splitter";

describe("Inspector splitter", () => {
  it("should leave the editor its minimum and cap the inspector", () => {
    expect(boundsFor(1000)).toEqual({ min: minInspectorWidth, max: 1000 - minEditorWidth });
    expect(boundsFor(4000)).toEqual({ min: minInspectorWidth, max: maxInspectorWidth });
  });

  it("should keep the minimum inspector when the window is too narrow for both", () => {
    expect(boundsFor(400)).toEqual({ min: minInspectorWidth, max: minInspectorWidth });
  });

  it("should clamp widths into the bounds", () => {
    const bounds = { min: 220, max: 500 };
    expect([clamp(100, bounds), clamp(300.4, bounds), clamp(900, bounds)]).toEqual([220, 300, 500]);
  });

  it("should read only plain stored widths", () => {
    expect(parseStoredWidth("320")).toBe(320);
    for (const value of [null, "", "-4", "3.5", "12345", "wide", "320px"]) {
      expect([value, parseStoredWidth(value)]).toEqual([value, undefined]);
    }
  });
});
