import assert from 'node:assert/strict'
import { ts } from './oracle.mjs'

const k = ts.SyntaxKind
const { Namespace, NestedNamespace, GlobalAugmentation } = ts.NodeFlags
const moduleFlags = Namespace | NestedNamespace | GlobalAugmentation

export function namespaceMarks(file, n, keyword, range, terminator, block) {
  const { text } = file
  const global = keyword === n.name
  const quoted = ts.isStringLiteral(n.name)
  const namespace = keyword.kind === k.NamespaceKeyword
  assert.ok(ts.isModuleDeclaration(n), text)
  assert.equal(keyword.pos, n.modifiers?.end ?? n.pos, text)
  if (!global) assert.equal(keyword.end, n.name.pos, text)
  assert.equal(n.flags & moduleFlags, global ? GlobalAugmentation : namespace ? Namespace : 0, text)
  if (global) {
    assert.ok(ts.isIdentifier(n.name) && n.name.text === 'global', text)
    range('module_declaration.global', keyword.pos, n.end)
    range('global_augmentation.global', keyword.pos, n.end)
  } else if (quoted) {
    assert.equal(keyword.kind, k.ModuleKeyword, text)
    range('module_declaration.ambient', keyword.pos, n.end)
    range('ambient_module.quoted', keyword.pos, n.end)
  } else {
    assert.ok(namespace || keyword.kind === k.ModuleKeyword, text)
    assert.ok(ts.isIdentifier(n.name), text)
    range('module_declaration.named', keyword.pos, n.end)
    range(namespace ? 'namespace_body.namespace' : 'namespace_body.module', keyword.pos, n.end)
  }
  if (!quoted) range('identifier_reference.name', n.name.pos, n.name.end)
  if (!n.body) {
    assert.ok(global || quoted, text)
    return terminator(n.getChildren(file).at(-1), n.name.end, n.end)
  }
  let part = n
  while (ts.isModuleDeclaration(part.body)) {
    const next = part.body
    const dot = part.getChildren(file).at(-2)
    assert.ok(!global && !quoted && !next.modifiers && next.body && ts.isIdentifier(next.name), text)
    assert.equal(next.flags & moduleFlags, NestedNamespace | (n.flags & Namespace), text)
    assert.deepEqual([dot.kind, dot.pos, dot.end], [k.DotToken, part.name.end, next.pos], text)
    assert.deepEqual([next.name.pos, next.end], [next.pos, n.end], text)
    range('namespace_segment.dot', dot.pos, next.name.end)
    range('property_identifier.name', next.name.pos, next.name.end)
    part = next
  }
  assert.ok(ts.isModuleBlock(part.body), text)
  assert.deepEqual([part.body.pos, part.body.end], [part.name.end, n.end], text)
  return block(part.body)
}
