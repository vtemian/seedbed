import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";

const modes = ["tokenize", "csstools", "parse", "csstree", "check", "checked"];
const preflight = process.argv.at(-1) === "--preflight";

async function operation(mode) {
  if (mode === "csstools") {
    const { tokenize } = await import("@csstools/css-tokenizer");
    return css => tokenize({ css }).length;
  }
  assert.equal(mode, "csstree");
  const { parse } = await import("css-tree");
  const options = {
    positions: true, parseRulePrelude: false, parseAtrulePrelude: false, parseValue: false,
    onParseError(error) { throw error; },
  };
  return css => parse(css, options).loc.end.offset;
}

async function worker(mode) {
  const run = await operation(mode);
  const css = readFileSync(0, "utf8");
  const bytes = Buffer.byteLength(css);
  const count = run(css);
  if (mode === "csstree") assert.equal(count, css.length);
  const times = [];
  if (!preflight) {
    assert.equal(run(css), count);
    for (let i = 0; i < 7; i++) {
      const start = process.hrtime.bigint();
      const observed = run(css);
      const ns = process.hrtime.bigint() - start;
      assert.equal(observed, count);
      times.push(Number(ns));
    }
  }
  const peak = readFileSync("/proc/self/status", "utf8").match(/^VmHWM:.*$/m)[0];
  console.log(bytes, count, JSON.stringify(times));
  console.log(peak);
}

function sample(mode, input) {
  const js = mode === "csstools" || mode === "csstree";
  const binary = js ? process.execPath : process.argv[2];
  const args = js ? [process.argv[1], "--worker", mode] : [mode];
  if (preflight) args.push("--preflight");
  const output = execFileSync(binary, args, { input, encoding: "utf8", timeout: 60000 });
  const [, bytes, count, times, peak] = /^(\d+) (\d+) (\[.*\])\nVmHWM:\s+(\d+) kB$/.exec(output.trim());
  const ns = JSON.parse(times);
  assert.equal(Number(bytes), input.length);
  assert.equal(ns.length, preflight ? 0 : 7);
  for (const n of [Number(count), Number(peak), ...ns]) assert.ok(Number.isSafeInteger(n) && n > 0);
  return { count: Number(count), peak: Number(peak), ns };
}

function summary(values) {
  values.sort((a, b) => a - b);
  const median = values[Math.floor(values.length / 2)];
  return [median, values[0], values.at(-1)].map(n => n.toFixed(2)).join(" ");
}

async function benchmark() {
  const { fixtures, generated } = await import("./stylesheets.mjs");
  const sheets = [...fixtures(), ...generated()];
  assert.equal(sheets.length, 200);
  const batch = sheets.map(([, css]) => css + "\n").join("");
  const copies = Math.ceil(524288 / Buffer.byteLength(batch));
  const input = Buffer.from(batch.repeat(copies));
  assert.equal(input.length, 531366);
  console.log(process.version, process.platform, process.arch, copies, "copies", input.length, "bytes");
  const results = new Map(modes.map(mode => [mode, []]));
  for (let round = 0; round < (preflight ? 1 : 3); round++) {
    for (let i = 0; i < modes.length; i++) {
      const mode = modes[(i + 2 * round) % modes.length];
      results.get(mode).push(sample(mode, input));
    }
  }
  const count = mode => results.get(mode)[0].count;
  assert.equal(count("tokenize"), 201005);
  assert.equal(count("parse"), 259119);
  assert.equal(count("tokenize"), count("csstools"));
  assert.equal(count("parse"), count("checked"));
  assert.equal(count("parse"), count("check"));
  console.log("mode count", preflight ? "" : "MB/s (median min max) peak MiB (median min max)");
  for (const [mode, samples] of results) {
    for (const s of samples) assert.equal(s.count, count(mode));
    if (preflight) {
      console.log(mode, count(mode));
    } else {
      const rates = samples.flatMap(s => s.ns.map(ns => input.length * 1000 / ns));
      console.log(mode, count(mode), summary(rates), summary(samples.map(s => s.peak / 1024)));
    }
  }
}

if (process.argv[2] === "--worker") await worker(process.argv[3]);
else await benchmark();
