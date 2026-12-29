import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

// Public numeric codes printed by the two Rattle drivers.
const tokenKinds = [
  null, "EOF", "Whitespace", "Comment", "BOM", "Ident", "Function", "AtKeyword",
  "Hash", "IdHash", "String", "BadString", "URL", "BadURL", "Delim", "Number",
  "Percentage", "Dimension", "CDO", "CDC", "Colon", "Semicolon", "Comma", "OpenParen",
  "CloseParen", "OpenSquare", "CloseSquare", "OpenCurly", "CloseCurly",
];
const structure = { StyleSheet: 29, Atrule: 30, Rule: 31, Block: 32, Declaration: 33 };
const IMPORTANT = 35;

function* samples(mode) {
  const style = readFileSync("fixtures/style.css", "utf8");
  if (mode === "corpus") {
    yield ["modern-normalize", readFileSync("node_modules/modern-normalize/modern-normalize.css", "utf8"), true];
    const declarations = [
      "color:#0005", "--data: [a;b] {x:y} z", 'content:"};🍃"', "background:url(img.svg#f)",
      "width:calc(10px + var(--w, 2%))", "grid-template-columns: [x] repeat(2, 1fr)",
    ];
    for (const selector of ["*", ".α > b:hover", "#a, [data-v=';']", "a:is(.x,:not(b))::before"]) {
      for (const decl of declarations) {
        for (const suffix of ["", " !important;"]) {
          const rule = selector + "{" + decl + suffix + "}";
          yield [rule, rule, true];
          for (const outer of ["@layer reset", "@supports (grid-area: auto)", "@media (width > 30em)"]) {
            const css = outer + "{" + rule + "}";
            yield [css, css, true];
          }
        }
      }
    }
    let prefix = "";
    for (const scalar of style) {
      yield ["prefix at " + prefix.length, prefix];
      prefix += scalar;
    }
    const parts = [..."@#-_1+.%eE()[]{}:,;\\>!\t\r\n\f~é🌱", "/*a*/", "<!--", "-->", "\\20 ", "url(a)", "'x'"];
    yield ["adjacent pairs", parts.flatMap(a => parts.map(b => a + b)).join("\n")];
    return;
  }
  assert.equal(mode, "fixtures");
  yield ["empty", "", true];
  yield ["style", style, true];
  yield ["animation", "@keyframes élève { from, 20% { opacity: .25 } to { opacity: 1 } }", true];
  yield ["font", '@font-face{font-family:"文";src:url(./a.woff2) format("woff2")}', true];
  yield ["support", "@supports (display:grid){a:is(b,c){--v:1{a:b}2;display:grid!important}}", true];
  yield ["priority", "a{ --a:;b:foo(!important);c:red !/**/IMPORTANT ; d: var(--a, [1]) }", true];
  yield ["comments", "/*! é */\r\n.a /* 🌱 */ { color: red /* space */; }\n", true];
  yield ["bom", "\ufeff<!--\r\n--> \0é\u00a0\r🌱~ #id #12"];
  yield ["numbers", "-.5e+2px 3% 1e+ .1.2e-2% 5. +7E-2 2\\65 m 4--a 3e3%"];
  yield ["escapes", "\\000061b \\d800 \\0 \\110000 \\32\r\nx 'a\\\r\nb' @\\6D edia \\\n\\"];
  yield ["url", "U\\72 L(a\\)b)url(  'x')url(a b\\)c) url(a\\\n) url(\\"];
  yield ["recovery", "a{bad; x:'a\r\n; y: url(b c); z: f([)] /*"];
  yield ["unfinished", "@x {?; a{p: (x; y: [z; /*"];
}

async function reference(mode) {
  const { tokenize, TokenType } = await import("@csstools/css-tokenizer");
  const { parse } = await import("css-tree");
  const codes = new Map(tokenKinds.map((key, i) => [TokenType[key], i]));
  const cases = [];
  for (const [name, css, compareTree] of samples(mode)) {
    // JavaScript measures offsets in UTF-16. Only scalar boundaries are legal here.
    const bytes = [0];
    let i = 0, size = 0;
    for (const scalar of css) {
      i += scalar.length;
      size += Buffer.byteLength(scalar);
      bytes[i] = size;
    }
    const bom = Number(css.startsWith("\ufeff"));
    const tokens = bom ? [[4, 0, 3]] : [];
    for (const [type, , start, end, data] of tokenize({ css: css.slice(bom) })) {
      assert.ok(type && codes.has(type), type);
      const kind = type === TokenType.Hash && data.type === "id" ? 9 : codes.get(type);
      tokens.push(type === TokenType.EOF ? [1, size, size] : [kind, bytes[start + bom], bytes[end + bom + 1]]);
    }

    // Only accept complete rule and declaration trees. Never treat recovery
    // by the reference parser as agreement on the intended structure.
    const tree = [];
    function visit(node) {
      if (node.type === "Comment") return;
      const kind = structure[node.type];
      assert.ok(kind, node.type);
      const first = tree.length;
      node.children?.forEach(visit);
      if (node.block) visit(node.block);
      tree.push([kind, bytes[node.loc.start.offset], bytes[node.loc.end.offset], first, !!node.important]);
    }
    if (compareTree) visit(parse(css, {
      positions: true, parseRulePrelude: false, parseAtrulePrelude: false, parseValue: false,
      onParseError(error) { throw error; },
    }));
    cases.push({ name, css, tokens, tree });
  }
  return cases;
}

function project(nodes) {
  const positions = [];
  const rows = [];
  for (const [i, [kind, start, end, first]] of nodes.entries()) {
    positions.push(rows.length);
    if (kind >= structure.StyleSheet && kind <= structure.Declaration) {
      const priority = kind === structure.Declaration && nodes[i - 1][0] === IMPORTANT;
      rows.push([kind, start, end, positions[first], priority]);
    }
  }
  return rows;
}

function compare(cases, bin, mode) {
  const dir = mkdtempSync(join(tmpdir(), "seedbed-css-"));
  const file = join(dir, "input.css");
  const kinds = new Set();
  let checked = 0, count = 0;
  function rows(tool) {
    const out = execFileSync(join(bin, tool), [file], { encoding: "utf8" });
    return out.trimEnd().split("\n").map(line => line.split(" ").map(Number));
  }
  try {
    for (const { name, css, tokens, tree } of cases) {
      writeFileSync(file, css);
      const nodes = rows("tree");
      for (const [kind] of nodes) kinds.add(kind);
      assert.deepEqual(rows("tokens"), tokens, name + " tokens");
      const leaves = nodes.filter(([kind]) => kind < structure.StyleSheet);
      assert.deepEqual(leaves.map(row => row.slice(0, 3)), tokens, name + " leaves");
      count += tokens.length;
      if (tree.length) {
        assert.deepEqual(project(nodes), tree, name + " structure");
        checked++;
      }
    }
    assert.ok(checked > 0);
    if (mode === "fixtures") {
      for (let k = 1; k <= 40; k++) assert.ok(kinds.has(k), "missing kind " + k);
    }
    console.log("Matched", count, "tokens and tree leaves across", cases.length, "inputs and", checked, "CSSTree projections");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

const [mode, bin] = process.argv.slice(2);
const dir = process.env.CSS_REFERENCE_DIR;
if (bin === "--reference") {
  console.log(JSON.stringify(await reference(mode)));
} else {
  const cases = dir ? JSON.parse(readFileSync(join(dir, mode + ".json"), "utf8")) : await reference(mode);
  compare(cases, bin, mode);
}
