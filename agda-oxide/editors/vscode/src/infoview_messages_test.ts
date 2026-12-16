import { describe, expect, it } from "vite-plus/test";
import { parseRequest } from "./infoview_messages";

describe("webview messages", () => {
  it("should accept the known messages", () => {
    expect(parseRequest({ type: "ready" })).toEqual({ type: "ready" });
    expect(parseRequest({ type: "goto", loc: 2 })).toEqual({ type: "goto", loc: 2 });
    expect(parseRequest({ type: "hover", id: 1, loc: 0 })).toEqual({
      type: "hover",
      id: 1,
      loc: 0,
    });
    expect(
      parseRequest({ type: "action", action: "split-var", goal: "0", name: "n", extra: 1 }),
    ).toEqual({
      type: "action",
      action: "split-var",
      goal: "0",
      name: "n",
    });
  });

  it("should drop unknown or malformed messages", () => {
    expect(parseRequest(null)).toBeUndefined();
    expect(parseRequest("ready")).toBeUndefined();
    expect(parseRequest({ type: "eval", code: "x" })).toBeUndefined();
    expect(parseRequest({ type: "goto", loc: -1 })).toBeUndefined();
    expect(parseRequest({ type: "goto", loc: 1.5 })).toBeUndefined();
    expect(parseRequest({ type: "action", action: "rm" })).toBeUndefined();
  });

  it("should drop malformed fields of an action", () => {
    expect(
      parseRequest({ type: "action", action: "copy", text: "0", goal: 3, name: "x".repeat(5000) }),
    ).toEqual({
      type: "action",
      action: "copy",
    });
  });
});
