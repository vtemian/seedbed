import assert from 'node:assert/strict'
import { ts } from './oracle.mjs'
import { sourceView } from './source.mjs'

const k = ts.SyntaxKind
const f = ts.TokenFlags

export function scanTemplate(file, byte, tagged) {
  const view = sourceView(file)
  const s = ts.createScanner(ts.ScriptTarget.ESNext, true, file.languageVariant, file.text)
  s.setScriptKind(file.scriptKind)
  s.setTextPos(view.utf16(byte))
  const errors = []
  s.setOnError(({ code }, length) => {
    const at = s.getTextPos()
    errors.push([code, view.offset(at), view.offset(at + length)])
  })
  let kind = s.scan()
  const full = view.offset(s.getTokenFullStart())
  const start = view.offset(s.getTokenStart())
  assert.equal(full, byte, file.text)
  if (kind === k.CloseBraceToken) {
    kind = s.reScanTemplateToken(tagged)
    assert.ok(kind === k.TemplateMiddle || kind === k.TemplateTail, file.text)
  } else {
    assert.ok(kind === k.TemplateHead || kind === k.NoSubstitutionTemplateLiteral, file.text)
    if (!tagged && (s.getTokenFlags() & f.ContainsInvalidEscape)) {
      const end = s.getTokenEnd()
      assert.equal(s.reScanTemplateToken(false), kind, file.text)
      assert.equal(s.getTokenEnd(), end, file.text)
    }
  }
  assert.equal(view.offset(s.getTokenStart()), start)
  assert.equal(view.offset(s.getTokenFullStart()), full)
  const stop = view.offset(s.getTokenEnd())
  const raw = s.getTokenText()
  assert.equal(Buffer.from(file.text).toString('utf8', start, stop), raw)
  return { kind, full, start, stop, raw, value: s.getTokenValue(), flags: s.getTokenFlags(), errors }
}
