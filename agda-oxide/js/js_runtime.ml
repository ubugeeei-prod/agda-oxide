(* {1 The runtime} *)

let runtime =
  {|const $E = function $E() { return $E; };
const $U = Symbol("unset");
function $unreachable() { throw new Error("agda-oxide: reached a clause the checker proved unreachable"); }
function $nat(x) { return x <= 9007199254740991n ? Number(x) : x; }
function $big(x) { return typeof x === "bigint" ? x : BigInt(x); }
function $suc(x) { return typeof x === "number" && x < 9007199254740991 ? x + 1 : $nat($big(x) + 1n); }
function $pred(x) { return typeof x === "number" ? x - 1 : $nat(x - 1n); }
function $natAdd(a, b) { if (typeof a === "number" && typeof b === "number") { const s = a + b; if (s <= 9007199254740991) return s; } return $nat($big(a) + $big(b)); }
function $natSub(a, b) { return a > b ? (typeof a === "number" ? a - b : $nat(a - $big(b))) : 0; }
function $natMul(a, b) { if (typeof a === "number" && typeof b === "number") { const p = a * b; if (p <= 9007199254740991) return p; } return $nat($big(a) * $big(b)); }
function $divHelper(k, m, n, j) {
  if (typeof k === "number" && typeof m === "number" && typeof n === "number" && typeof j === "number") {
    if (n <= j) return k;
    const t = n - j - 1, d = m + 1, q = k + 1 + (t - t % d) / d;
    if (q <= 9007199254740991) return q;
  }
  return $big(n) > $big(j) ? $nat($big(k) + 1n + ($big(n) - $big(j) - 1n) / ($big(m) + 1n)) : k;
}
function $modHelper(k, m, n, j) {
  if (typeof k === "number" && typeof m === "number" && typeof n === "number" && typeof j === "number") {
    if (n > j) return (n - j - 1) % (m + 1);
    const s = k + n;
    if (s <= 9007199254740991) return s;
  }
  return $nat($big(n) > $big(j) ? ($big(n) - $big(j) - 1n) % ($big(m) + 1n) : $big(k) + $big(n));
}
function $natToChar(n) { let c = typeof n === "number" ? n % 1114112 : Number(n % 1114112n); if (c >= 0xd800 && c <= 0xdfff) c = 0xfffd; return String.fromCodePoint(c); }
function $charToNat(c) { return c.codePointAt(0); }
function natToNumber(n) { if (typeof n === "number") return n; throw new RangeError("agda-oxide: " + n + " is beyond Number.MAX_SAFE_INTEGER"); }
function natFromNumber(x) { if (Number.isSafeInteger(x) && x >= 0) return x; throw new RangeError("agda-oxide: " + x + " is not a natural number below 2^53"); }
function natCompare(a, b) { return a < b ? -1 : a > b ? 1 : 0; }
function $toList(s, nil, cons) { const cs = Array.from(s); let r = { tag: nil }; for (let i = cs.length - 1; i >= 0; i--) r = { tag: cons, f0: cs[i], f1: r }; return r; }
function $fromList(l, cons) { let s = ""; while (l.tag === cons) { s += l.f0; l = l.f1; } return s; }
function $uncons(s, nothing, just, pair) { if (s === "") return { tag: nothing }; const c = String.fromCodePoint(s.codePointAt(0)); return { tag: just, f0: pair(c, s.slice(c.length)) }; }
function $word(n) { return n & 0xffffffffffffffffn; }
function $lazyRecord(names, thunks) {
  const r = {};
  names.forEach((name, i) => {
    let v = $U;
    Object.defineProperty(r, name, { enumerable: true, get() { if (v === $U) v = thunks[i](); return v; } });
  });
  return r;
}
|}

(* The character predicates and simple case mappings of the checker's
   Unicode 15.1 tables, as sorted ranges and pairs, so compiled code answers
   exactly as the evaluator does. They are emitted only into a module that
   uses a character property, a case mapping or show. *)
let unicode_tables =
  lazy
    (let buffer = Buffer.create 65536 in
     let ranges name predicate =
       Printf.bprintf buffer "const %s = [" name;
       let first = ref true in
       let emit start stop =
         Printf.bprintf buffer "%s%d,%d" (if !first then "" else ",") start stop;
         first := false
       in
       let start = ref (-1) in
       for n = 0 to 0x10ffff do
         if predicate n then (if !start < 0 then start := n)
         else if !start >= 0 then (
           emit !start (n - 1);
           start := -1)
       done;
       if !start >= 0 then emit !start 0x10ffff;
       Buffer.add_string buffer "];\n"
     in
     let pairs name mapping =
       Printf.bprintf buffer "const %s = [" name;
       let first = ref true in
       for n = 0 to 0x10ffff do
         let m = mapping n in
         if m <> n then (
           Printf.bprintf buffer "%s%d,%d" (if !first then "" else ",") n m;
           first := false)
       done;
       Buffer.add_string buffer "];\n"
     in
     ranges "$ucLower" Unicode.is_lower;
     ranges "$ucAlpha" Unicode.is_alpha;
     ranges "$ucPrint" Unicode.is_print;
     ranges "$ucSpace" Unicode.is_space;
     pairs "$ucUpper" Unicode.to_upper;
     pairs "$ucDown" Unicode.to_lower;
     Buffer.contents buffer)

let text_runtime =
  {|function $inRanges(t, n) {
  let lo = 0, hi = t.length / 2 - 1;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    if (n < t[2 * mid]) hi = mid - 1; else if (n > t[2 * mid + 1]) lo = mid + 1; else return true;
  }
  return false;
}
function $mapped(t, n) {
  let lo = 0, hi = t.length / 2 - 1;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    if (n < t[2 * mid]) hi = mid - 1; else if (n > t[2 * mid]) lo = mid + 1; else return t[2 * mid + 1];
  }
  return n;
}
function $charProperty(name, c) {
  const n = c.codePointAt(0);
  switch (name) {
    case "isDigit": return n >= 48 && n <= 57;
    case "isHexDigit": return (n >= 48 && n <= 57) || ((n | 32) >= 97 && (n | 32) <= 102);
    case "isAscii": return n < 128;
    case "isLatin1": return n < 256;
    case "isSpace": return $inRanges($ucSpace, n);
    case "isLower": return $inRanges($ucLower, n);
    case "isAlpha": return $inRanges($ucAlpha, n);
    default: return $inRanges($ucPrint, n);
  }
}
function $toUpper(c) { return String.fromCodePoint($mapped($ucUpper, c.codePointAt(0))); }
function $toLower(c) { return String.fromCodePoint($mapped($ucDown, c.codePointAt(0))); }
const $controls = ["NUL","SOH","STX","ETX","EOT","ENQ","ACK","a","b","t","n","v","f","r","SO","SI","DLE","DC1","DC2","DC3","DC4","NAK","SYN","ETB","CAN","EM","SUB","ESC","FS","GS","RS","US"];
function $escape(n) {
  if (n === 34) return "\\\"";
  if (n === 92) return "\\\\";
  if (n === 127) return "\\DEL";
  if (n < 32) return "\\" + $controls[n];
  if (n > 127 && !$inRanges($ucPrint, n)) return "\\" + n;
  return null;
}
function $showChar(c) { const e = $escape(c.codePointAt(0)); return "'" + (e === null ? c : e) + "'"; }
function $showString(s) {
  const cs = Array.from(s); let out = "\"";
  for (let i = 0; i < cs.length; i++) {
    const n = cs[i].codePointAt(0); const e = $escape(n);
    if (e === null) { out += cs[i]; continue; }
    out += e;
    const next = i + 1 < cs.length ? cs[i + 1] : "";
    if ((n === 14 && next === "H") || (n > 127 && next >= "0" && next <= "9" && next.length === 1)) out += "\\&";
  }
  return out + "\"";
}
|}

(* A natural up to 2⁵³ − 1 is a number, a larger one a bigint, as [$nat]
   normalises them, so equal naturals are [===]. *)
let natural_literal digits =
  let digits =
    let rec skip i =
      if i < String.length digits - 1 && digits.[i] = '0' then skip (i + 1)
      else i
    in
    let i = skip 0 in
    String.sub digits i (String.length digits - i)
  in
  if
    String.length digits < 16
    || String.length digits = 16
       && String.compare digits "9007199254740991" <= 0
  then digits
  else digits ^ "n"

let literal (value : Erase.literal) =
  let module Names = Js_names in
  match value with
  | Erase.Natural digits -> natural_literal digits
  | Erase.Text text -> Names.string_literal text
  | Erase.Character scalar -> Names.character_literal scalar
  | Erase.Float x -> Names.float_literal x
  | Erase.Word digits -> digits ^ "n"
  | Erase.Boolean b -> if b then "true" else "false"
