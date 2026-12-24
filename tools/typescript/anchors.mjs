import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { ts } from './oracle.mjs'

function section(bundle, name, next) {
  const marker = `\n// src/compiler/${name}\n`
  const start = bundle.indexOf(marker)
  assert.ok(start >= 0, `Missing compiler section ${name}`)
  assert.equal(bundle.lastIndexOf(marker), start, `Duplicate compiler section ${name}`)
  const end = bundle.indexOf('\n// src/compiler/', start + marker.length)
  assert.ok(end >= 0, `Missing end of compiler section ${name}`)
  assert.ok(bundle.startsWith(`\n// src/compiler/${next}\n`, end), `Unexpected end of ${name}`)
  return bundle.slice(start + marker.length, end)
}

function collect(anchors, name, text, inspect) {
  const file = ts.createSourceFile(name, text, ts.ScriptTarget.ESNext, false, ts.ScriptKind.JS)
  assert.equal(file.parseDiagnostics.length, 0, `Invalid compiler section ${name}`)
  inspect?.(file)
  const before = anchors.size
  function visit(node) {
    if (ts.isFunctionDeclaration(node) && node.name) {
      anchors.add(`${name}#${node.name.text}`)
    }
    ts.forEachChild(node, visit)
  }
  visit(file)
  assert.ok(anchors.size > before, `No named functions in ${name}`)
}

export function compilerAnchors(inspectParser) {
  const bundle = readFileSync(new URL(import.meta.resolve('typescript')), 'utf8')
  const version = bundle.match(/^var version = "([^"]+)";$/m)
  assert.equal(version?.[1], ts.version, 'Unexpected TypeScript bundle version')
  const anchors = new Set()
  collect(anchors, 'sys.ts', section(bundle, 'sys.ts', 'path.ts'))
  collect(anchors, 'parser.ts', section(bundle, 'parser.ts', 'commandLineParser.ts'), inspectParser)
  collect(anchors, 'scanner.ts', section(bundle, 'scanner.ts', 'utilitiesPublic.ts'))
  collect(anchors, 'binder.ts', section(bundle, 'binder.ts', 'symbolWalker.ts'))
  collect(anchors, 'checker.ts', section(bundle, 'checker.ts', 'visitorPublic.ts'))
  return anchors
}
