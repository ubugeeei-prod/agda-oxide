// Share links carry a playground document in the URL fragment, so the static
// site needs no server and the browser never sends the code anywhere.
//
//   #code=1d.<base64url of the deflate-raw compressed UTF-8 source>
//   #code=1u.<base64url of the UTF-8 source>, when CompressionStream is missing
//   &example=<id>, when the source is that example's, unchanged
//
// The leading "1" versions the format, so a later format can use another
// prefix while old links keep working.

/** The largest source a link may carry, in UTF-8 bytes once decoded. */
export const maxSourceBytes = 64 * 1024;

/** The longest fragment value read: base64url of the largest uncompressed source. */
const maxEncodedLength = Math.ceil((maxSourceBytes * 4) / 3) + 16;

export type SharedDocument = { source: string; example?: string };

export type ShareReading =
  | { kind: "none" }
  | { kind: "document"; document: SharedDocument }
  | { kind: "invalid"; reason: string };

type Codec = { compress: boolean };
const available: Codec = { compress: typeof CompressionStream === "function" };

/** The fragment, without `#`, that carries `document`. */
export async function encodeShareFragment(
  { source, example }: SharedDocument,
  { compress }: Codec = available,
): Promise<string> {
  const bytes = new TextEncoder().encode(source);
  if (bytes.length > maxSourceBytes) {
    throw new RangeError(`The source is larger than ${maxSourceBytes / 1024} KiB`);
  }
  const payload = compress ? `1d.${toBase64Url(await deflate(bytes))}` : `1u.${toBase64Url(bytes)}`;
  const parameters = new URLSearchParams({ code: payload });
  if (example !== undefined) parameters.set("example", example);
  return parameters.toString();
}

/**
 * Reads a document from a URL fragment, with or without its `#`. A fragment
 * without `code` is not a share link. Anything malformed, too large, or not
 * UTF-8 is reported as invalid; nothing in it is interpreted beyond text.
 */
export async function readShareFragment(fragment: string): Promise<ShareReading> {
  const parameters = new URLSearchParams(fragment.startsWith("#") ? fragment.slice(1) : fragment);
  const code = parameters.get("code");
  if (code === null) return { kind: "none" };
  const example = parameters.get("example") ?? undefined;
  if (example !== undefined && !/^[a-z][a-z0-9_]*$/.test(example)) {
    return { kind: "invalid", reason: "The link names an example that cannot exist." };
  }
  if (code.length > maxEncodedLength) {
    return { kind: "invalid", reason: "The shared code is too large." };
  }
  const match = /^1([du])\.([A-Za-z0-9_-]*)$/.exec(code);
  if (!match) return { kind: "invalid", reason: "The link is not in a format this page reads." };
  const [, method, data] = match;
  try {
    const encoded = fromBase64Url(data);
    const bytes = method === "d" ? await inflate(encoded) : encoded;
    if (bytes.length > maxSourceBytes) throw new RangeError("too large");
    const source = new TextDecoder("utf-8", { fatal: true }).decode(bytes);
    return { kind: "document", document: example === undefined ? { source } : { source, example } };
  } catch (error) {
    return {
      kind: "invalid",
      reason:
        error instanceof RangeError
          ? "The shared code is too large."
          : "The shared code could not be decoded.",
    };
  }
}

async function deflate(bytes: Uint8Array<ArrayBuffer>): Promise<Uint8Array> {
  const stream = new Blob([bytes]).stream().pipeThrough(new CompressionStream("deflate-raw"));
  return new Uint8Array(await new Response(stream).arrayBuffer());
}

// Inflates at most maxSourceBytes, so a small link cannot expand without bound.
async function inflate(bytes: Uint8Array<ArrayBuffer>): Promise<Uint8Array> {
  if (typeof DecompressionStream !== "function") {
    throw new Error("This browser cannot read compressed links");
  }
  const reader = new Blob([bytes])
    .stream()
    .pipeThrough(new DecompressionStream("deflate-raw"))
    .getReader();
  const chunks: Uint8Array[] = [];
  let length = 0;
  for (;;) {
    const { done, value } = await reader.read();
    if (done) break;
    length += value.length;
    if (length > maxSourceBytes) {
      await reader.cancel();
      throw new RangeError("too large");
    }
    chunks.push(value);
  }
  const result = new Uint8Array(length);
  let offset = 0;
  for (const chunk of chunks) {
    result.set(chunk, offset);
    offset += chunk.length;
  }
  return result;
}

const alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";

export function toBase64Url(bytes: Uint8Array): string {
  let text = "";
  for (let i = 0; i < bytes.length; i += 3) {
    const n = (bytes[i] << 16) | ((bytes[i + 1] ?? 0) << 8) | (bytes[i + 2] ?? 0);
    const count = Math.min(3, bytes.length - i) + 1;
    for (let k = 0; k < count; k++) text += alphabet[(n >> (18 - 6 * k)) & 63];
  }
  return text;
}

export function fromBase64Url(text: string): Uint8Array<ArrayBuffer> {
  if (text.length % 4 === 1) throw new Error("Truncated base64url");
  const bytes = new Uint8Array(Math.floor((text.length * 3) / 4));
  let offset = 0;
  for (let i = 0; i < text.length; i += 4) {
    const group = text.slice(i, i + 4);
    let n = 0;
    for (let k = 0; k < 4; k++) {
      const value = k < group.length ? alphabet.indexOf(group[k]) : 0;
      if (value < 0) throw new Error("Not base64url");
      n = (n << 6) | value;
    }
    for (let k = 0; k < group.length - 1; k++) bytes[offset++] = (n >> (16 - 8 * k)) & 255;
  }
  return bytes;
}
