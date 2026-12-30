import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { TokenType, tokenize } from "@csstools/css-tokenizer";

const kinds = new Map(Object.entries(TokenType).map(([name, value]) => [value, name]));
const style = readFileSync("crates/seedbed_css/resources/style.css", "utf8");
const normalize = new URL("./node_modules/modern-normalize/modern-normalize.css", import.meta.url);

function* samples() {
  yield ["empty", ""];
  yield ["style", style];
  yield ["animation", "@keyframes élève { from, 20% { opacity: .25 } to { opacity: 1 } }"];
  yield ["font", '@font-face{font-family:"文";src:url(./a.woff2) format("woff2")}'];
  yield ["support", "@supports (display:grid){a:is(b,c){--v:1{a:b}2;display:grid!important}}"];
  yield ["priority", "a{ --a:;b:foo(!important);c:red !/**/IMPORTANT ; d: var(--a, [1]) }"];
  yield ["comments", "/*! é */\r\n.a /* 🌱 */ { color: red /* space */; }\n"];
  yield ["bom", "\ufeff<!--\r\n--> \0é\u00a0\r🌱~ #id #12"];
  yield ["numbers", "-.5e+2px 3% 1e+ .1.2e-2% 5. +7E-2 2\\65 m 4--a 3e3%"];
  yield ["escapes", "\\000061b \\d800 \\0 \\110000 \\32\r\nx 'a\\\r\nb' @\\6D edia \\\n\\"];
  yield ["url", "U\\72 L(a\\)b)url(  'x')url(a b\\)c) url(a\\\n) url(\\"];
  yield ["recovery", "a{bad; x:'a\r\n; y: url(b c); z: f([)] /*"];
  yield ["unfinished", "@x {?; a{p: (x; y: [z; /*"];
  yield ["cdc-vs-ident-tokens", "\n\n-->\n\n--foo { color: blue; }\n\n"];
  for (const value of ['url("foo")', 'url( "foo")', 'url("foo" )']) {
    yield ["url-whitespace-consumption " + value, value];
  }
  for (const value of ["foo", "1foo", "url(foo", '"foo']) {
    yield ["escaped-eof " + value, "foo { --foo:" + value + "\\"];
  }
  yield ["escaped-eof hash", "#foo\\"];
  yield ["escaped-eof numeric hash", "#123"];
  yield ["modern-normalize", readFileSync(normalize, "utf8")];
  let prefix = "";
  for (const scalar of style) {
    yield ["prefix " + prefix.length, prefix];
    prefix += scalar;
  }
  const parts = [..."@#-_1+.%eE()[]{}:,;\\>!\t\r\n\f~é🌱", "/*a*/", "<!--", "-->", "\\20 ", "url(a)", "'x'"];
  for (const a of parts) {
    for (const b of parts) yield ["pair " + JSON.stringify([a, b]), a + b];
  }
}

function reference(css) {
  const offsets = [0];
  let units = 0, bytes = 0;
  for (const scalar of css) {
    units += scalar.length;
    bytes += Buffer.byteLength(scalar);
    offsets[units] = bytes;
  }
  const bom = Number(css.startsWith("\ufeff"));
  const rows = bom ? [["BOM", 0, 3]] : [];
  for (const [type, , start, end, data] of tokenize({ css: css.slice(bom) })) {
    const kind = type === TokenType.Hash && data.type === "id" ? "IdHash" : kinds.get(type);
    assert.ok(kind, type);
    if (type === TokenType.EOF) {
      rows.push([kind, bytes, bytes]);
    } else {
      const lo = offsets[start + bom], hi = offsets[end + bom + 1];
      assert.ok(Number.isInteger(lo) && Number.isInteger(hi));
      rows.push([kind, lo, hi]);
    }
  }
  return rows;
}

function frame(css) {
  const source = Buffer.from(css);
  const size = Buffer.alloc(4);
  size.writeUInt32BE(source.length);
  return [size, source];
}

function rust(cases) {
  const input = Buffer.concat(cases.flatMap(([, css]) => frame(css)));
  const output = execFileSync(process.argv[2], [], { input, encoding: "utf8", maxBuffer: 8 << 20 });
  const streams = [];
  let rows = [];
  for (const line of output.trimEnd().split("\n")) {
    const [kind, start, stop] = line.split(" ");
    rows.push([kind, Number(start), Number(stop)]);
    if (kind === "EOF") {
      streams.push(rows);
      rows = [];
    }
  }
  assert.equal(rows.length, 0);
  assert.equal(streams.length, cases.length);
  return streams;
}

function rebuild(css, rows) {
  const source = Buffer.from(css);
  const chunks = [];
  let offset = 0;
  for (const [kind, start, stop] of rows) {
    assert.equal(start, offset);
    assert.ok(stop <= source.length);
    if (kind === "EOF") assert.equal(stop, start);
    else assert.ok(start < stop);
    chunks.push(source.subarray(start, stop));
    offset = stop;
  }
  assert.deepEqual(Buffer.concat(chunks), source);
}

const cases = [...samples()];
const streams = rust(cases);
const seen = new Set();
let count = 0;
let different = 0;
for (const [i, [name, css]] of cases.entries()) {
  const tokens = streams[i];
  rebuild(css, tokens);
  const expected = reference(css);
  rebuild(css, expected);
  if (name === "url") {
    assert.deepEqual(tokens[0], expected[0]);
    assert.deepEqual(tokens.slice(1, 3), [["Function", 12, 17], ["Whitespace", 17, 18]]);
    assert.deepEqual(expected.slice(1, 3), [["Function", 12, 16], ["Whitespace", 16, 18]]);
    assert.deepEqual(tokens.slice(3), expected.slice(3));
    different += 2;
  } else {
    assert.deepEqual(tokens, expected, name);
  }
  for (const [kind] of tokens) seen.add(kind);
  count += tokens.length;
}
assert.equal(seen.size, 28);
assert.equal(cases.length, 1551);
assert.equal(count, 21638);
assert.equal(different, 2);
console.log("Compared", count, "tokens across", cases.length, "CSS inputs and", seen.size, "kinds");
console.log("Exact matches", count - different, "and pinned quoted URL span differences", different);
