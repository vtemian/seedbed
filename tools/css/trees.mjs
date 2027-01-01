import assert from "node:assert/strict";
import { parse } from "css-tree";

const structure = new Set(["StyleSheet", "Atrule", "Rule", "Block", "Declaration"]);

function reference(css, offsets, recovery = false) {
  const rows = [];
  const issues = [], raw = [];
  function visit(node) {
    if (node.type === "Comment") return;
    if (recovery && node.type === "Raw") {
      raw.push([offsets[node.loc.start.offset], offsets[node.loc.end.offset]]);
      return;
    }
    assert.ok(structure.has(node.type), node.type);
    const first = rows.length;
    node.children?.forEach(visit);
    if (node.block) visit(node.block);
    const start = offsets[node.loc.start.offset];
    const stop = offsets[node.loc.end.offset];
    assert.ok(Number.isInteger(start) && Number.isInteger(stop));
    rows.push([node.type, start, stop, first, Boolean(node.important)]);
  }
  visit(parse(css, {
    positions: true, parseRulePrelude: false, parseAtrulePrelude: false, parseValue: false,
    onParseError(error) {
      if (!recovery) throw error;
      issues.push([offsets[error.offset], error.message]);
    },
  }));
  if (recovery) {
    assert.deepEqual(issues, [[5, "Colon is expected"]]);
    assert.deepEqual(raw, [[2, 6]]);
  }
  return rows;
}

function project(rows, recovery = false) {
  const positions = [];
  const projected = [];
  for (const [i, [kind, start, stop, first]] of rows.entries()) {
    positions.push(projected.length);
    if (!recovery) assert.notEqual(kind, "+Invalid");
    const name = kind.slice(1);
    if (kind.startsWith("+") && structure.has(name)) {
      const important = name === "Declaration" && rows[i - 1][0] === "+Important";
      projected.push([name, start, stop, positions[first], important]);
    }
  }
  return projected;
}

function compareNesting(rows, expected) {
  const custom = ["Declaration", 2, 10, 0, false];
  const tail = [
    ["Block", 1, 49, 0, false], ["Rule", 0, 49, 0, false], ["StyleSheet", 0, 49, 0, false],
  ];
  assert.deepEqual(expected, [
    custom, ["Declaration", 11, 35, 1, false], ["Declaration", 36, 48, 2, true], ...tail,
  ]);
  assert.deepEqual(project(rows), [
    custom, ["Block", 18, 20, 1, false], ["Rule", 11, 20, 1, false],
    ["Declaration", 20, 35, 3, false], ["Declaration", 36, 48, 4, true], ...tail,
  ]);
}

function verify(name, css, rows, tokens, kinds) {
  const forest = [];
  const leaves = [];
  let cursor = 0;
  for (const [i, [kind, start, stop, first]] of rows.entries()) {
    kinds.add(kind);
    assert.ok(Number.isInteger(first) && first >= 0 && first <= i, name);
    if (kind.startsWith("+")) {
      let next = i;
      while (next > first) {
        assert.ok(forest.length, name);
        next = forest.pop();
      }
      assert.equal(next, first, name);
      if (first === i) assert.equal(kind, "+Value", name);
      assert.equal(start, first === 0 ? 0 : rows[first - 1][2], name);
      assert.equal(stop, cursor, name);
    } else {
      assert.equal(first, i, name);
      assert.equal(start, cursor, name);
      leaves.push([kind, start, stop]);
      cursor = stop;
    }
    forest.push(first);
  }
  assert.deepEqual(forest, [0], name);
  assert.deepEqual(leaves, tokens, name);
  const size = Buffer.byteLength(css);
  assert.deepEqual(rows.at(-2), ["EOF", size, size, rows.length - 2], name);
  assert.deepEqual(rows.at(-1), ["+StyleSheet", 0, size, 0], name);
}

export function compare(cases, streams, trees, byteOffsets) {
  const kinds = new Set();
  let matched = 0, nodes = 0, projected = 0, recovered = 0, nested = 0;
  for (const [i, [name, css, complete]] of cases.entries()) {
    const rows = trees[i];
    verify(name, css, rows, streams[i], kinds);
    nodes += rows.length;
    if (complete) {
      const expected = reference(css, byteOffsets(css));
      assert.deepEqual(project(rows), expected, name);
      projected += expected.length;
      matched++;
    }
    if (name === "recovery") {
      assert.deepEqual(rows.filter(([kind]) => kind === "+Invalid"), [["+Invalid", 2, 5, 2]]);
      assert.deepEqual(project(rows, true), reference(css, byteOffsets(css), true));
      assert.deepEqual(rows.filter(([kind]) => kind.startsWith("+")).map(([k]) => k), [
        "+Invalid", "+Value", "+Declaration", "+Value", "+Declaration", "+Brackets",
        "+FunctionValue", "+Value", "+Declaration", "+Block", "+Rule", "+StyleSheet",
      ]);
      recovered++;
    }
    if (name === "eof-recovery") {
      assert.deepEqual(project(rows), reference(css, byteOffsets(css)));
      recovered++;
    }
    if (name === "pseudo-class") {
      compareNesting(rows, reference(css, byteOffsets(css)));
      nested++;
    }
  }
  assert.equal(cases.length, 1745);
  assert.equal(kinds.size, 40);
  assert.equal(nodes, 36513);
  assert.equal(projected, 1175);
  assert.equal(matched, 200);
  assert.equal(recovered, 2);
  assert.equal(nested, 1);
  console.log("Verified", nodes, "postorder rows across", cases.length, "inputs and", kinds.size, "kinds");
  console.log("Matched", projected, "CSSTree nodes across", matched, "complete stylesheets");
  console.log("Checked two recovery cases and one nested pseudo-class difference separately");
}
