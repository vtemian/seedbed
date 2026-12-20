import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'

export function wordData() {
  const output = execFileSync('env', [
    '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
    'lake', 'env', 'lean', '--run', '../tools/typescript/Words.lean',
  ], { cwd: new URL('../../lean/', import.meta.url), encoding: 'utf8' })
  const words = JSON.parse(output)
  assert.ok(Array.isArray(words) && words.length, 'Missing Lean keywords')
  assert.equal(new Set(words.map(w => w.text)).size, words.length, 'Duplicate Lean keyword')
  for (const { text, category } of words) {
    assert.match(text, /^[a-z]+$/)
    assert.ok(['reserved', 'futureReserved', 'contextual'].includes(category), text)
  }
  return words
}

if (import.meta.main) {
  const { ts, parse } = await import('./oracle.mjs')
  const { kindInfo } = await import('./kinds.mjs')
  const k = ts.SyntaxKind
  const words = wordData()
  const expected = []
  for (const [category, first, last] of [
    ['reserved', k.FirstReservedWord, k.LastReservedWord],
    ['futureReserved', k.FirstFutureReservedWord, k.LastFutureReservedWord],
    ['contextual', k.FirstContextualKeyword, k.LastContextualKeyword],
  ]) {
    for (let id = first; id <= last; id++) {
      assert.equal(id, k.FirstKeyword + expected.length)
      assert.equal(kindInfo(id).role, 'keyword')
      const text = ts.tokenToString(id)
      assert.equal(ts.stringToToken(text), id)
      expected.push({ text, category })
    }
  }
  assert.equal(expected.length, k.LastKeyword - k.FirstKeyword + 1)
  assert.deepEqual(words, expected)

  let count = 0
  for (const name of ['words.ts', 'words.tsx']) {
    for (const [index, { text, category }] of words.entries()) {
      const hex = text.charCodeAt(0).toString(16)
      for (const [raw, flags] of [
        [text, 0],
        ['\\u00' + hex + text.slice(1), ts.TokenFlags.UnicodeEscape],
        ['\\u{' + hex + '}' + text.slice(1), ts.TokenFlags.ExtendedUnicodeEscape],
      ]) {
        const label = `${name} ${raw}`
        const property = parse(name, 'obj.' + raw + ';')
        const scanner = ts.createScanner(ts.ScriptTarget.ESNext, false, property.languageVariant, raw)
        scanner.setScriptKind(property.scriptKind)
        assert.equal(scanner.scan(), k.FirstKeyword + index, label)
        assert.equal(scanner.getTokenText(), raw, label)
        assert.equal(scanner.getTokenValue(), text, label)
        assert.equal(scanner.getTokenFlags(), flags, label)
        assert.deepEqual(property.parseDiagnostics, [], label)
        assert.equal(property.statements[0].expression.name.text, text, label)
        const binding = parse(name, 'const ' + raw + ' = 0;')
        assert.equal(binding.parseDiagnostics.length === 0, category !== 'reserved', label)
        if (category !== 'reserved') {
          assert.equal(binding.statements[0].declarationList.declarations[0].name.text, text, label)
        }
        count++
      }
    }
    for (const [source, start, length] of [
      ['const x: \\u006eumber = 1;', 9, 11], ['x \\u0061s T;', 2, 7], ['x \\u{73}atisfies T;', 2, 14],
    ]) {
      const errors = parse(name, source).parseDiagnostics
      assert.deepEqual(errors.map(d => [d.code, d.start, d.length]), [[1260, start, length]], source)
    }
  }
  console.log(`Lean and TypeScript agree on ${words.length} keywords across ${count} spelling and dialect cases`)
}
