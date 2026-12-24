import assert from 'node:assert/strict'
import { diagnostics, parse, ts } from './oracle.mjs'
import { compareTrace, scannerOracle } from './scanner.mjs'
import { sourceView } from './source.mjs'

const k = ts.SyntaxKind

function scanTypePrefix(name, text, first, rest) {
  const file = parse(name, '/*🍐*/' + text)
  const view = sourceView(file)
  const s = ts.createScanner(ts.ScriptTarget.ESNext, true, file.languageVariant, file.text)
  s.setScriptKind(file.scriptKind)
  const kind = s.scan()
  const initial = rest ? { '<': '<<', '*': '*=', '?': '??', '>': '>' }[first] : first
  assert.equal(ts.tokenToString(kind), initial, text)
  if (text.startsWith('<')) s.reScanLessThanToken()
  if (kind === k.AsteriskEqualsToken) assert.equal(s.reScanAsteriskEqualsToken(), k.EqualsToken)
  if (kind === k.QuestionQuestionToken) assert.equal(s.reScanQuestionToken(), k.QuestionToken)
  let pos = 8
  function token(raw, label = raw) {
    const stop = pos + raw.length
    assert.deepEqual([ts.tokenToString(s.getToken()), s.getTokenText(),
      view.offset(s.getTokenStart()), view.offset(s.getTokenEnd())], [label, raw, pos, stop], text)
    pos = stop
  }
  token(first, kind === k.AsteriskEqualsToken ? '=' : first)
  if (rest) {
    s.scan()
    s.reScanGreaterToken()
    token(rest)
  }
  assert.equal(s.scan(), k.EndOfFileToken, text)
}

function leafGaps(file) {
  const { offset } = sourceView(file)
  const gaps = []
  let end = 0
  function visit(node) {
    if (!ts.isToken(node)) return node.getChildren(file).forEach(visit)
    const start = node.getFullStart()
    if (start !== end) gaps.push([offset(end), offset(start)])
    end = node.end
  }
  visit(file)
  return gaps
}

function typeTrace(file, offsets) {
  const scan = scannerOracle(file, sourceView(file))
  const pending = new Set(offsets)
  const trace = []
  const splits = []
  let pos = 0
  for (;;) {
    const goal = pending.delete(pos) ? 'typeDelimiter' : 'normal'
    const row = scan(pos, goal)
    if (goal === 'typeDelimiter' && row !== scan(pos, 'normal')) splits.push(trace.length)
    trace.push([goal, row])
    const [kind, , end] = row.split('\t')
    if (kind === 'eof') break
    assert.ok(Number(end) > pos, file.text)
    pos = Number(end)
  }
  assert.equal(pending.size, 0, file.text)
  compareTrace(file, trace)
  for (const i of splits) {
    const [goal, row] = trace[i]
    const fields = row.split('\t')
    const reject = changed => assert.throws(() => compareTrace(file, changed), assert.AssertionError)
    reject(trace.toSpliced(i, 1))
    reject(trace.with(i, ['normal', row]))
    for (const [field, value] of [[0, 'equal'], [2, Number(fields[2]) + 1],
      [4, fields[4] ? '' : 'space@0:1']]) {
      reject(trace.with(i, [goal, fields.with(field, value).join('\t')]))
    }
  }
  return trace
}

for (const name of ['splits.ts', 'splits.tsx']) {
  for (const [first, rest] of [
    ['<', '<'], ['<', '<<'], ['*', '='], ['*', '=>'], ['?', '?'], ['?', '??='],
    ['>', '='], ['>', '>'], ['>', '>='], ['>', '>>'], ['>', '>>='],
    ['<=', ''], ['<<=', ''], ['??=', ''], ['**=', ''],
  ]) scanTypePrefix(name, first + rest, first, rest)

  function accept(text, gaps = []) {
    const file = parse(name, text)
    assert.deepEqual(file.parseDiagnostics, [], text)
    assert.deepEqual(leafGaps(file), gaps, text)
    return file
  }
  const all = accept('let x:*=1;', [[6, 7]])
  typeTrace(all, [6])
  const declaration = all.statements[0].declarationList.declarations[0]
  assert.equal(declaration.type.kind, k.JSDocAllType)
  assert.deepEqual(sourceView(all).span(declaration.type), [6, 7])
  assert.deepEqual(sourceView(all).span(declaration.initializer), [8, 9])
  assert.deepEqual(diagnostics(all).later.map(d => d.code), [8020])

  const nullable = accept('type X=??T;', [[7, 8]])
  typeTrace(nullable, [7])
  const outer = nullable.statements[0].type
  assert.deepEqual([outer.kind, outer.type.kind], [k.JSDocNullableType, k.JSDocNullableType])
  assert.deepEqual([outer, outer.type, outer.type.type].map(sourceView(nullable).span),
    [[7, 10], [8, 10], [9, 10]])
  assert.deepEqual(diagnostics(nullable).later.map(d => d.code), [17020, 17020, 2304])
  typeTrace(accept('let x:?? =v;', [[6, 7]]), [6])
  typeTrace(accept('type X=??|U;', [[7, 8]]), [7])

  const alias = accept('type X=Box<<T>(x:T)=>T>;', [[10, 11]])
  const ref = alias.statements[0].type
  assert.equal(ref.typeArguments[0].kind, k.FunctionType)
  assert.deepEqual([ref, ref.typeArguments[0]].map(sourceView(alias).span), [[7, 23], [11, 22]])
  const nested = accept('let x:A<B<C<T>>>=v;')
  typeTrace(nested, [13, 14, 15])
  const variable = nested.statements[0].declarationList.declarations[0]
  const a = variable.type
  const b = a.typeArguments[0]
  assert.deepEqual([a, b, b.typeArguments[0], variable.initializer].map(sourceView(nested).span),
    [[6, 16], [8, 15], [10, 14], [17, 18]])
  const call = accept('f<<T>(x:T)=>T>(g);', [[1, 2]]).statements[0].expression
  assert.ok(ts.isCallExpression(call))
  assert.equal(call.typeArguments[0].kind, k.FunctionType)
  assert.equal(accept('f<T>=x;').statements[0].expression.operatorToken.kind, k.GreaterThanEqualsToken)
  assert.equal(accept('f<T>>x;').statements[0].expression.right.operatorToken.kind,
    k.GreaterThanGreaterThanToken)

  typeTrace(accept('type X=Box/*🍐*/<<T>(x:T)=>T>;', [[10, 19]]), [10])
  typeTrace(accept('const f=(): /*🍐*/ ?? /*🍐*/ *=>x;', [[11, 22], [23, 34]]), [11, 22, 23])
  typeTrace(accept('f\n<<T>(x:T)=>T>(g);', [[1, 3]]), [1])
  typeTrace(accept('let x:????*=v;', [[6, 9], [10, 11]]), [6, 7, 8, 9, 10])

  const hidden = accept('let x:* =1;')
  const trace = typeTrace(hidden, [6])
  hidden.statements[0].declarationList.declarations[0].type.getChildren = () => []
  assert.deepEqual(leafGaps(hidden), [[6, 7]])
  assert.throws(() => compareTrace(hidden, trace), /Expected a split starAssign at byte 6/)

  for (const [text, code, start, stop] of [
    ['let x:??=v;', 1110, 6, 9], ['let x:**=v;', 1110, 6, 9],
    ['type X=Box<=T>;', 1005, 10, 12], ['type X=Box<<=T>;', 1005, 10, 13],
    ['type X=Box\n<<T>(x:T)=>T>;', 1109, 11, 13],
  ]) {
    const file = parse(name, text)
    const [error] = file.parseDiagnostics
    assert.equal(error.code, code, text)
    assert.deepEqual(sourceView(file).diagnostic(error), [start, stop], text)
  }
}
