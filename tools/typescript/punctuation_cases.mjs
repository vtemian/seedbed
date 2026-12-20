import assert from 'node:assert/strict'
import { parse } from './oracle.mjs'
import { scannerOracle } from './scanner.mjs'
import { sourceView } from './source.mjs'

const prefix = 'x; /*🍐*/\n'
const base = Buffer.byteLength(prefix)
const field = ([kind, , end]) => `${kind}:${end}`
const none = Array(7).fill('none').join('\t')

function expected(scan, bytes, pos, goal) {
  const ordinary = scan(pos, 'normal').split('\t')
  if (bytes[pos] === 47 && (bytes[pos + 1] === 47 || bytes[pos + 1] === 42)) {
    if (bytes[pos + 1] === 47) assert.equal(ordinary[0], 'eof')
    else assert.deepEqual(ordinary, ['error', 'unterminatedComment', String(bytes.length)])
    const slash = `slash:${pos + 1}`
    return [slash, slash, 'none', slash, 'none', 'none', 'none'].join('\t')
  }
  const type = scan(pos, 'typeDelimiter').split('\t')
  const hit = goal === 'typeDelimiter' ? type : scan(pos, goal).split('\t')
  for (const token of [ordinary, type, hit]) {
    assert.equal(Number(token[1]), pos)
    assert.ok(Number(token[2]) > pos)
  }
  return [
    field(ordinary), field(hit),
    ordinary[0] === 'questionDot' ? ordinary[2] : 'none',
    ['slash', 'slashAssign'].includes(ordinary[0]) ? field(ordinary) : 'none',
    type[0] === 'less' ? type[2] : 'none',
    type[0] === 'greater' ? type[2] : 'none',
    ['star', 'question'].includes(type[0]) ? field(type) : 'none',
  ].join('\t')
}

export function punctuationCases(spellings) {
  const rows = []
  let pairs = 0
  for (const mode of ['ts', 'tsx']) {
    function add(raw, goals, follow = false) {
      const file = parse('punctuation.' + mode, prefix + raw)
      const scan = scannerOracle(file, sourceView(file))
      const bytes = Buffer.from(file.text)
      const positions = new Set([base])
      for (const pos of positions) {
        for (const goal of goals) {
          const label = `${mode} ${goal} ${JSON.stringify(raw)} at byte ${pos}`
          const input = [mode, goal, pos, ...bytes].join(' ')
          rows.push({ label, input, expected: expected(scan, bytes, pos, goal) })
        }
        if (!follow) continue
        for (const goal of ['normal', 'typeDelimiter']) {
          const [kind, , end] = scan(pos, goal).split('\t')
          if (kind !== 'error' && Number(end) < bytes.length) positions.add(Number(end))
        }
      }
    }
    const tokens = spellings.filter(p => p.ordinary && (mode === 'tsx' || p.text !== '</'))
    for (const a of tokens) {
      add(a.text, a.text.startsWith('/') ? ['normal', 'jsxTag'] : ['normal', 'regex', 'jsxTag'])
      for (const b of tokens) {
        add(a.text + b.text, ['typeDelimiter'], true)
        pairs++
      }
    }
    for (const raw of ['..x', '....5', '?.٣', '?.\\u0030', '?.\n1', '</*x*/T>',
      ...Array.from('0123456789', digit => '?.' + digit)]) {
      add(raw, ['typeDelimiter'])
    }
    for (const [pos, bytes] of [[0, []], [1, []], [0, [0xff]], [0, [0]], [0, [35]], [0, [96]],
      [0, [32, 63]], [1, [60, 120]]]) {
      const input = [mode, 'typeDelimiter', pos, ...bytes].join(' ')
      rows.push({ label: input, input, expected: none })
    }
  }
  assert.equal(pairs, 58 ** 2 + 59 ** 2)
  return { rows, pairs }
}
