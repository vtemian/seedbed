import assert from 'node:assert/strict'
import { parse, ts } from './oracle.mjs'
import { scannerOracle } from './scanner.mjs'
import { sourceView } from './source.mjs'

const k = ts.SyntaxKind
const prefix = '/*🍐*/\n'
const base = Buffer.byteLength(prefix)
const leading = '1\tblockComment@0:8:0,lineTerminator@8:9'

for (const name of ['regex.ts', 'regex.tsx']) {
  function boundary(raw, tail = ';', unterminated = false) {
    const file = parse(name, prefix + raw + tail)
    const view = sourceView(file)
    const s = ts.createScanner(ts.ScriptTarget.ESNext, true, file.languageVariant, file.text)
    s.setScriptKind(file.scriptKind)
    const errors = []
    s.setOnError(({ code }, length) => {
      const start = s.getTextPos()
      errors.push([code, view.offset(start), view.offset(start + length)])
    })
    const assign = raw.startsWith('/=')
    assert.equal(s.scan(), assign ? k.SlashEqualsToken : k.SlashToken, raw)
    assert.equal(s.reScanSlashToken(), k.RegularExpressionLiteral, raw)
    const stop = base + Buffer.byteLength(raw)
    assert.deepEqual([s.getTokenText(), s.getTokenValue(), view.offset(s.getTokenStart()),
      view.offset(s.getTokenEnd()), s.isUnterminated()], [raw, raw, base, stop, unterminated], raw)
    assert.deepEqual(errors, unterminated ? [[1161, base, stop]] : [], raw)
    const scan = scannerOracle(file, view)
    const ordinary = assign ? ['slashAssign', base, base + 2] : ['slash', base, base + 1]
    for (const goal of ['normal', 'typeDelimiter', 'jsxTag']) {
      assert.equal(scan(0, goal), [...ordinary, leading].join('\t'), raw)
    }
    const token = unterminated ? ['error', 'unterminatedRegex', base] : ['regex', base, stop, leading]
    assert.equal(scan(0, 'regex'), token.join('\t'), raw)
    if (unterminated) {
      const first = file.parseDiagnostics[0]
      assert.deepEqual([first.code, ...view.diagnostic(first)], errors[0], raw)
    }
    return file
  }

  for (const raw of ['/x/', '/=/', '/=x/g', '/a\\/b/', '/\\\\/', '/\\[/', '/\\]/', '/[]/',
    '/[/]/', '/[\\]/]/', '/[\\/]/', '/[\\\\]/', '/a\\🍐b/', '/\0\u0085🍐/g',
    '/[[a]\\/b]/v', '/[[a]--[b]]/v', '/x/ig_', '/x/0$', '/x/𐐀π9', '/x/\u0301\u200c\u200d']) {
    const file = boundary(raw)
    assert.deepEqual(file.parseDiagnostics, [], raw)
    const expr = file.statements[0].expression
    assert.deepEqual([expr.kind, expr.text], [k.RegularExpressionLiteral, raw])
    assert.deepEqual(sourceView(file).span(expr), [base, base + Buffer.byteLength(raw)])
  }

  for (const [raw, tail, codes] of [
    ['/[[a]/b', ']/v', [1005, 1161]],
    ['/x/', '\\u0067', [1005]], ['/x/', '\\u{67}', [1005]],
    ['/x/', '\\uD800', [1127]], ['/x/', '🍐', [1127]], ['/x/', '\0', [1127]],
  ]) {
    const file = boundary(raw, tail)
    assert.deepEqual(file.parseDiagnostics.map(d => d.code), codes, tail)
    assert.equal(sourceView(file).diagnostic(file.parseDiagnostics[0])[0], base + Buffer.byteLength(raw))
  }

  for (const raw of ['/', '/=', '/[', '/=[', '/[/', '/[x\\]', '/\\', '/x\\/', '/[🍐']) {
    boundary(raw, '', true)
  }
  for (const line of ['\n', '\r', '\r\n', '\u2028', '\u2029']) {
    for (const raw of ['/x', '/x\\', '/[', '/[\\']) boundary(raw, line + ']/', true)
  }
  boundary('/abc', '  ;\r\n', true)
  boundary('/foo', ')zzz', true)

  for (const trivia of ['//[/\n', '/*[/ */', '/**/ //x\u2029']) {
    const file = parse(name, trivia + '/[/]/g;')
    assert.deepEqual(file.parseDiagnostics, [])
    const start = Buffer.byteLength(trivia)
    const row = scannerOracle(file, sourceView(file))(0, 'regex').split('\t')
    assert.deepEqual(row.slice(0, 3), ['regex', String(start), String(start + 6)])
  }
}

if (import.meta.main) console.log('TypeScript regular expression boundary probes passed')
