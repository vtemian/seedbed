import assert from 'node:assert/strict'
import { parse, ts } from './oracle.mjs'
import { scannerGoals, scannerOracle } from './scanner.mjs'
import { sourceView } from './source.mjs'
import { scanTemplate } from './template.mjs'

const k = ts.SyntaxKind
const f = ts.TokenFlags
const prefix = '/*🍐*/ '
const delimiters = new Map([
  [k.NoSubstitutionTemplateLiteral, ['`', '`']],
  [k.TemplateHead, ['`', '${']],
  [k.TemplateMiddle, ['}', '${']],
  [k.TemplateTail, ['}', '`']],
])

function isTagged(node) {
  let template = node
  if (node.kind === k.TemplateHead) template = node.parent
  if (node.kind === k.TemplateMiddle || node.kind === k.TemplateTail) template = node.parent.parent
  return ts.isTaggedTemplateExpression(template.parent) && template.parent.template === template
}

for (const name of ['template.ts', 'template.tsx']) {
  function goals(raw, ordinary, overrides = {}) {
    const file = parse(name, 'x;/*🍐*/\n' + raw)
    const scan = scannerOracle(file, sourceView(file))
    const child = raw.startsWith('}') ? 'error\tunexpectedJsxRightBrace\t11' :
      raw.startsWith('>') ? 'error\tunexpectedJsxGreater\t11' :
        ['jsxText', 2, 11 + Buffer.byteLength(raw.split('{', 1)[0]), 0, ''].join('\t')
    for (const goal of scannerGoals) {
      const expected = goal === 'jsxChild' ? child : overrides[goal] ?? ordinary
      assert.equal(scan(2, goal), expected, `${name} ${goal} ${raw}`)
    }
  }
  function token(kind, stop, ...flags) {
    return [kind, 11, stop, 1, 'blockComment@2:10:0,lineTerminator@10:11', ...flags].join('\t')
  }
  function continuation(raw, strict, tagged = strict) {
    goals(raw, token('rightBrace', 12), {
      templateContinuation: strict, taggedTemplateContinuation: tagged,
    })
  }

  const invalid = 'error\tnonOctalDecimalEscape\t12'
  goals('`\\u0041${x}', token('templateHead', 20, 1, 0))
  goals('`\\x41\\u0041\\u{42}`', token('noSubstitutionTemplateLiteral', 29, 1, 1))
  goals('`\\8`', token('noSubstitutionTemplateLiteral', 15), { templateStart: invalid })
  goals('`\\8${', token('templateHead', 16), { templateStart: invalid })
  goals('`\\x', 'error\tunterminatedTemplate\t14')
  continuation('}\\u{42}${', token('templateMiddle', 20, 0, 1))
  continuation('}\\u0041\\u{42}`', token('templateTail', 25, 1, 1))
  continuation('}/*b*/🍐`', token('templateTail', 22))
  continuation('}\\8`', invalid, token('templateTail', 15))
  continuation('}\\8${', invalid, token('templateMiddle', 16))
  continuation('}\\8', invalid, 'error\tunterminatedTemplate\t14')
  continuation('}\\u{12', 'error\tunexpectedEndOfText\t17', 'error\tunterminatedTemplate\t17')
  goals('>>', token('greater', 12), { normal: token('rightShift', 13), jsdocNamepath: token('rightShift', 13) })

  function check(text, ...expected) {
    const file = parse(name, prefix + text)
    const view = sourceView(file)
    assert.deepEqual(file.parseDiagnostics.map(d => d.code), [], text)
    let cursor = 0

    function visit(node) {
      if (!ts.isToken(node)) {
        for (const child of node.getChildren(file)) visit(child)
        return
      }
      assert.equal(view.offset(node.getFullStart()), cursor, text)
      cursor = view.offset(node.end)
      if (!ts.isTemplateLiteralKind(node.kind)) return
      assert.ok(expected.length, text)
      const [kind, full, start, body, value = body, flags = 0] = expected.shift()
      const [open, close] = delimiters.get(kind)
      const raw = open + body + close
      const stop = start + Buffer.byteLength(raw)
      assert.equal(node.kind, kind, text)
      assert.equal(view.offset(node.getFullStart()), full, text)
      assert.deepEqual(view.span(node), [start, stop], text)
      assert.equal(view.raw(node), raw, text)
      assert.equal(node.rawText, body, text)
      assert.equal(node.text, value, text)
      assert.equal(node.templateFlags, flags & f.TemplateLiteralLikeFlags, text)
      const extended = flags & f.ExtendedUnicodeEscape ? true : undefined
      assert.equal(node.hasExtendedUnicodeEscape, extended, text)
      assert.deepEqual(scanTemplate(file, full, isTagged(node)),
        { kind, full, start, stop, raw, value, flags, errors: [] }, text)
    }
    visit(file)
    assert.equal(cursor, Buffer.byteLength(file.text), text)
    assert.deepEqual(expected, [], text)
    return file.statements[0]
  }

  check('``;', [k.NoSubstitutionTemplateLiteral, 0, 9, ''])
  check('`🍐\0\\uD800`;',
    [k.NoSubstitutionTemplateLiteral, 0, 9, '🍐\0\\uD800', '🍐\0\ud800', f.UnicodeEscape])
  check('`a${x /*🍐*/ }/*x*/b${y //ok\n } c`;',
    [k.TemplateHead, 0, 9, 'a'], [k.TemplateMiddle, 14, 24, '/*x*/b'],
    [k.TemplateTail, 34, 41, ' c', ' c', f.PrecedingLineBreak])
  check('`${`${x}`}${{z:1}.z}`;',
    [k.TemplateHead, 0, 9, ''], [k.TemplateHead, 12, 12, ''], [k.TemplateTail, 16, 16, ''],
    [k.TemplateMiddle, 18, 18, ''], [k.TemplateTail, 28, 28, ''])
  const { type } = check('type T = `p${string}-${number}`;',
    [k.TemplateHead, 17, 18, 'p'], [k.TemplateMiddle, 28, 28, '-'], [k.TemplateTail, 38, 38, ''])
  assert.equal(type.kind, k.TemplateLiteralType)
  assert.deepEqual(type.templateSpans.map(span => span.type.kind), [k.StringKeyword, k.NumberKeyword])
  check('`\\${x}\\`${a}\\${b}`;',
    [k.TemplateHead, 0, 9, '\\${x}\\`', '${x}`'], [k.TemplateTail, 20, 20, '\\${b}', '${b}'])
  check('tag`\\u{1F350}${x}\\x41`;',
    [k.TemplateHead, 12, 12, '\\u{1F350}', '🍐', f.ExtendedUnicodeEscape],
    [k.TemplateTail, 25, 25, '\\x41', 'A', f.HexEscape])
  check('`${tag`\\8`}`;', [k.TemplateHead, 0, 9, ''],
    [k.NoSubstitutionTemplateLiteral, 15, 15, '\\8', '\\8', f.ContainsInvalidEscape],
    [k.TemplateTail, 19, 19, ''])
  for (const line of ['\n', '\r', '\r\n', '\u2028', '\u2029']) {
    const cooked = line.startsWith('\r') ? '\n' : line
    const width = Buffer.byteLength(line)
    const middle = 14 + width
    const tail = middle + 6 + width
    check('`h' + line + '${x}m\\' + line + '${y}t' + line + '`;',
      [k.TemplateHead, 0, 9, 'h' + line, 'h' + cooked],
      [k.TemplateMiddle, middle, middle, 'm\\' + line, 'm'],
      [k.TemplateTail, tail, tail, 't' + line, 't' + cooked])
  }

  for (const [text, end] of [['`a${x', 14], ['type T = `${number', 27]]) {
    const file = parse(name, prefix + text)
    const view = sourceView(file)
    assert.deepEqual(file.parseDiagnostics.map(d => [d.code, ...view.diagnostic(d)]), [[1005, end, end]])
    const statement = file.statements[0]
    const tail = (statement.expression ?? statement.type).templateSpans[0].literal
    assert.equal(tail.kind, k.TemplateTail)
    assert.deepEqual(view.span(tail), [end, end])
  }
}

if (import.meta.main) console.log('TypeScript template spans passed')
