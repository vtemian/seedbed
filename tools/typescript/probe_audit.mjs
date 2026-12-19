import assert from 'node:assert/strict'
import { audit } from './audit.mjs'

const manifest = 'id\tmodes\towner\nfile.elements\tts,tsx\t18\n'
const header = 'source\tanchor\tmodes\towner\tid\n'
const row = 'ts_file\tparser.ts#parseSourceFileWorker\tts,tsx\t18\tfile.elements\n'
const anchors = new Set(['parser.ts#parseSourceFileWorker'])
const check = (entries, body) => audit(entries, header + body, anchors)

assert.deepEqual(check(manifest, row), { rules: 1, alternatives: 1 })
assert.throws(() => check(manifest, row + row), /Duplicate entry/)
assert.throws(() => check(manifest + manifest.split('\n')[1] + '\n', row), /Duplicate entry/)
assert.throws(() => check(manifest + 'statement.if\tts,tsx\t36\n', row), /Missing source/)
assert.throws(() => check(manifest, row.replace('elements', 'other')), /Unknown Lean/)
assert.throws(() => check(manifest, row.replace('Worker', '')), /Unknown compiler/)
assert.throws(() => check(manifest, row.replace('ts,tsx', 'ts')), /ts_file/)
assert.throws(() => check(manifest, row.replace('18', '34')), /ts_file/)
