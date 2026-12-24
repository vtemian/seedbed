import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { diagnostics, parse, ts } from './oracle.mjs'
import { compareRows } from './rules.mjs'
import { scannerOracle } from './scanner.mjs'
import { sourceView } from './source.mjs'

const cases = []
const k = ts.SyntaxKind
const rules = {
  statement: 'terminator', automatic: 'automatic_semicolon', forHeader: 'for_separator',
  doWhile: 'do_while_terminator', typeMember: 'type_member_terminator',
}

for (const mode of ['ts', 'tsx']) {
  function probe(head, tail = '', site = 'statement', missing = false) {
    const text = head + tail
    const file = parse('terminator.' + mode, text)
    const view = sourceView(file)
    const pos = view.offset(head.length)
    const errors = file.parseDiagnostics.map(d => [d.code, d.start, d.messageText])
    assert.deepEqual(errors, missing ? [[1005, ts.skipTrivia(text, head.length), "';' expected."]] : [], text)
    const first = file.statements[0]
    const block = ts.isFunctionDeclaration(first) ? first.body : first
    const members = site === 'typeMember' ? (first.type ?? first).members : undefined
    const node = members ? members[0] : ts.isBlock(block) ? block.statements[0] : block
    assert.equal(ts.isDoStatement(node), site === 'doWhile', text)
    assert.equal(ts.isForStatement(node), site === 'forHeader', text)
    const children = node.getChildren(file)
    const token = children.find(t => t.pos === head.length &&
      (t.kind === k.SemicolonToken || (members && t.kind === k.CommaToken)))
    if (members) {
      const start = ts.skipTrivia(text, head.length)
      const written = text[start] === ',' || text[start] === ';'
      const end = written ? start + 1 : head.length
      assert.deepEqual([node.pos, node.end], [members.pos, end], text)
      assert.equal((node.type ?? children.find(t => t.kind === k.CloseParenToken)).end, head.length, text)
      assert.equal(Boolean(token), written, text)
      if (token) assert.deepEqual([token.kind, token.getStart(file), token.end],
        [text[start] === ',' ? k.CommaToken : k.SemicolonToken, start, end], text)
      if (members.length > 1) assert.equal(members[1].pos, end, text)
    } else if (site === 'forHeader') {
      assert.ok(node.initializer.end === head.length || node.condition.end === head.length, text)
      assert.equal(Boolean(token), !missing, text)
    } else {
      assert.equal(node.end, token?.end ?? head.length, text)
      if (ts.isExpressionStatement(node)) assert.equal(node.expression.end, head.length, text)
    }
    if (missing) assert.ok(!token, text)
    const row = scannerOracle(file, view)(pos, 'normal')
    const [kind, , , line] = row.split('\t')
    assert.notEqual(kind, 'error', text)
    const reason = kind === 'eof' ? 'eof' : kind === 'rightBrace' ? 'closeBrace' :
      line === '1' ? 'lineBreak' : 'doWhile'
    if (!token && !missing && reason === 'doWhile') assert.equal(site, 'doWhile', text)
    const result = token ? ['written', ...view.span(token)] : missing ? null : ['inserted', pos, reason]
    function add(location, tree) {
      const label = [mode, location, pos, text].join('|')
      const input = [mode, `full/${rules[location]}/ordinary`, pos, ...Buffer.from(text)].join(' ')
      const trace = tree?.[0] === 'written' ? [['normal', row]] : []
      cases.push({ label, input, tree, trace })
    }
    add(site, result)
    if (site === 'statement') add('automatic', token ? null : result)
    return file
  }

  for (const gap of ['', ' ', ' /*🍐*/ ', ' // trailing', '\n']) probe('π()', gap)
  probe('{π()', ' /*🍐*/ }')
  probe('{π()', ' /*🍐\n*/ }')
  probe('π()', ';')
  probe('π()', ' /*🍐*/ ; y()')
  for (const gap of [' ', ' /*🍐*/ ', '\u0085']) probe('π()', gap + 'y()', 'statement', true)
  for (const line of ['\n', '\r', '\r\n', '\u2028', '\u2029']) {
    for (const gap of [line, '/*🍐' + line + '*/', '//🍐' + line]) {
      probe('π()', gap + 'y()')
      probe('π()', gap + '; y()')
      const file = probe('function f(){ return', gap + '1; }')
      assert.equal(file.statements[0].body.statements[0].expression, undefined)
    }
  }

  for (const tail of ['', ' x;', ' /*🍐*/ x;', '\n++x;', ' /*🍐*/ ; x;']) {
    probe('do {} while (0)', tail, 'doWhile')
  }
  for (const gap of [' ', '\n', ' /*🍐\u2029*/ ']) {
    probe('for (π', gap + '; y; z) {}', 'forHeader')
    probe('for (π; y', gap + '; z) {}', 'forHeader')
    probe('for (π', gap + 'y; z) {}', 'forHeader', true)
    probe('for (π; y', gap + 'z) {}', 'forHeader', true)
  }
  for (const head of ['for (π', 'for (π; y']) probe(head, '', 'forHeader', true)

  for (const head of ['type A = { /*🍐*/ (): T', 'interface A { new(x: π)']) {
    for (const tail of ['}', ' /*🍐*/ }', ',}', ' /*π*/ ;}']) probe(head, tail, 'typeMember')
    probe(head, ' /*🍐*/ new() }', 'typeMember', true)
    for (const gap of ['\n', ' /*🍐\n*/ ', ' //π\r\n']) {
      probe(head, gap + 'm(): U }', 'typeMember')
      for (const token of [',', ';']) probe(head, gap + token + ' new() }', 'typeMember')
    }
  }

  for (const [head, kind] of [
    ['a\n(b)', k.CallExpression], ['a\n[b]', k.ElementAccessExpression], ['a\n/hi/g', k.BinaryExpression],
  ]) {
    const file = probe(head, ';')
    assert.equal(file.statements.length, 1)
    assert.equal(file.statements[0].expression.kind, kind)
  }
  for (const tail of ['\n++b;', '/*\r*/!b;']) {
    assert.equal(probe('a', tail).statements[1].expression.kind, k.PrefixUnaryExpression)
  }
  const thrown = probe('throw', '/*🍐\n*/1;')
  assert.deepEqual(sourceView(thrown).span(thrown.statements[0].expression), [5, 5])
  const arrow = probe('(x)/*🍐\r*/=>x', ';')
  assert.equal(arrow.statements[0].expression.kind, k.ArrowFunction)
  for (const [file, issue] of [[thrown, [1142, 5, 5]], [arrow, [1200, 12, 14]]]) {
    const { syntactic, later } = diagnostics(file)
    assert.deepEqual(syntactic, [])
    const view = sourceView(file)
    assert.deepEqual(later.map(d => [d.code, ...view.diagnostic(d)]), [issue])
  }
}

const output = execFileSync('env', [
  '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
  'lake', 'env', 'lean', '--run', '../tools/typescript/Terminators.lean', ...cases.map(c => c.label),
], { cwd: new URL('../../lean/', import.meta.url), encoding: 'utf8' })
const lines = output.split(/\r?\n/)
assert.equal(lines.pop(), '', 'Missing final newline')
assert.equal(lines.length, cases.length, 'Terminator decision count')
for (const [i, { label, tree, trace }] of cases.entries()) {
  assert.deepEqual(JSON.parse(lines[i]), [tree, trace], label)
}
compareRows(cases)
console.log('Rust, Lean and TypeScript agree on ' + cases.length + ' terminator decisions')
