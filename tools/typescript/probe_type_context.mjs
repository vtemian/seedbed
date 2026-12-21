import assert from 'node:assert/strict'
import { parse, ts } from './oracle.mjs'
import { sourceView } from './source.mjs'

const k = ts.SyntaxKind
const { AwaitContext, YieldContext } = ts.NodeFlags
const mask = AwaitContext | YieldContext

function probe(name, text, first) {
  const file = parse(name, text)
  const view = sourceView(file)
  const errors = file.parseDiagnostics.slice(0, 1).map(d => [d.code, ...view.diagnostic(d)])
  assert.deepEqual(errors, first ? [first] : [], text)
  return file
}

function typeArguments(node, expected) {
  assert.deepEqual(node.typeArguments.map(arg => arg.getText()), expected)
  for (const arg of node.typeArguments) {
    assert.equal(arg.kind, k.TypeReference)
    assert.equal(arg.flags & mask, 0)
  }
}

for (const name of ['context.ts', 'context.tsx']) {
  const tsx = name.endsWith('.tsx')
  for (const [prefix, flags] of [
    ['function g(){', 0], ['function* g(){', YieldContext],
    ['async function g(){', AwaitContext], ['async function* g(){', mask],
  ]) {
    function body(text, first) {
      const expected = first && [first[0], prefix.length + first[1], prefix.length + first[2]]
      const file = probe(name, prefix + text + '}', expected)
      if (!expected) return file.statements[0].body.statements
    }

    for (const [word, flag] of [['await', AwaitContext], ['yield', YieldContext]]) {
      for (const lead of ['', 'T,']) {
        const args = lead + word
        const call = 'f<' + args + '>(x);'
        const tag = '<A<' + args + '>/>;'
        if (flags & flag) {
          const end = 2 + args.length
          body(call, !lead && word === 'yield' ? [1109, 2, 7] : [1109, end, end + 1])
          if (tsx) body(tag, [1005, 3 + lead.length, 3 + args.length])
        } else {
          const expr = body(call)[0].expression
          assert.equal(expr.kind, k.CallExpression)
          assert.equal(expr.flags & mask, flags)
          typeArguments(expr, args.split(','))
          if (tsx) {
            const element = body(tag)[0].expression
            assert.equal(element.kind, k.JsxSelfClosingElement)
            typeArguments(element, args.split(','))
          }
        }
      }
    }

    const box = 'Box<await,yield>'
    const [decl, call] = body('const x: ' + box + ' = y; f\n<' + box + '>(x);')
    typeArguments(decl.declarationList.declarations[0].type, ['await', 'yield'])
    assert.equal(call.expression.kind, k.CallExpression)
    typeArguments(call.expression, [box])
    typeArguments(call.expression.typeArguments[0], ['await', 'yield'])
    if (tsx) {
      const element = body('<A\n<' + box + '>/>;')[0].expression
      assert.equal(element.kind, k.JsxSelfClosingElement)
      typeArguments(element, [box])
      typeArguments(element.typeArguments[0], ['await', 'yield'])
    }
    const arrow = body('const x=<T,>(x:Box<await,yield>)=>await(x);')[0]
      .declarationList.declarations[0].initializer
    assert.equal(arrow.kind, k.ArrowFunction)
    typeArguments(arrow.parameters[0].type, ['await', 'yield'])
    assert.equal(arrow.body.kind, k.CallExpression)
    assert.equal(arrow.body.flags & mask, 0)
    const reserved = body('const x: if<T> = y;')[0].declarationList.declarations[0].type
    assert.equal(reserved.typeName.text, 'if')
    body('const x: Box<if> = y;', [1005, 13, 15])
  }

  const script = probe(name, 'f<await>(await(x));')
  assert.equal(ts.isExternalModule(script), false)
  assert.equal(script.statements[0].expression.arguments[0].kind, k.CallExpression)
  for (const start of ['', 'await(x); ']) {
    const file = probe(name, start + 'f<await>(x); export {};')
    assert.equal(ts.isExternalModule(file), true)
    if (start) assert.equal(file.statements[0].expression.kind, k.AwaitExpression)
    const call = file.statements.at(-2).expression
    assert.equal(call.kind, k.CallExpression)
    assert.equal(call.flags & AwaitContext, 0)
    typeArguments(call, ['await'])
  }
  probe(name, 'f<await>(await(x)); export {};', [1109, 7, 8])
}

if (import.meta.main) console.log('TypeScript type context probes passed')
