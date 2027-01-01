import { spawnSync } from 'node:child_process'
import { mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { dirname, join } from 'node:path'
import { pathToFileURL } from 'node:url'
import ts from 'typescript'

if (ts.version !== '5.9.3') throw Error('Run npm ci in rattle/typescript')

export function files(dir) {
  return readdirSync(dir, { withFileTypes: true }).sort((a, b) => a.name.localeCompare(b.name))
    .flatMap(entry => {
      const path = join(dir, entry.name)
      if (entry.isDirectory()) return files(path)
      return /\.(?:[mc]?ts|tsx)$/i.test(path) ? [path] : []
    })
}

export function corpus() {
  return [...files('node_modules/typescript/lib'), ...files('node_modules/rxjs/src')]
}

function offsets(source) {
  const byte = new Uint32Array(source.length + 1)
  let pos = 0
  for (const char of source) {
    byte[pos + char.length] = byte[pos] + Buffer.byteLength(char)
    pos += char.length
  }
  return byte
}

function scan(source, byte) {
  const scanner = ts.createScanner(ts.ScriptTarget.Latest, false, ts.LanguageVariant.Standard, source)
  const rows = []
  do {
    const from = scanner.getTextPos()
    const kind = scanner.scan()
    for (let i = from; i < scanner.getTokenPos(); i++) {
      const c = source.charCodeAt(i)
      if (c !== 133 && c !== 8232 && c !== 8233) throw Error(`Unexpected scanner gap at ${i}`)
      const trivia = c === 133 ? ts.SyntaxKind.WhitespaceTrivia : ts.SyntaxKind.NewLineTrivia
      rows.push([trivia, byte[i], byte[i + 1]].join(' '))
    }
    rows.push([kind, byte[scanner.getTokenPos()], byte[scanner.getTextPos()]].join(' '))
  } while (scanner.getToken() !== ts.SyntaxKind.EndOfFileToken)
  return rows
}

export function parse(path, source) {
  return ts.createSourceFile(path, source, ts.ScriptTarget.Latest, false)
}

function syntacticDiagnostics(root) {
  const options = { noLib: true, noResolve: true, target: ts.ScriptTarget.Latest, jsx: ts.JsxEmit.Preserve }
  const host = ts.createCompilerHost(options)
  host.getSourceFile = name => name === root.fileName ? root : undefined
  const program = ts.createProgram([root.fileName], options, host)
  return program.getSyntacticDiagnostics(root)
}

const seen = new Set()

function coverage() {
  const absent = new Set([ts.SyntaxKind.SyntheticExpression, ts.SyntaxKind.MissingDeclaration,
    ts.SyntaxKind.ImportTypeAssertionContainer])
  const missing = []
  for (let k = ts.SyntaxKind.FirstNode; k <= ts.SyntaxKind.SourceFile; k++) {
    if (!seen.has(k) && !absent.has(k)) missing.push(ts.SyntaxKind[k])
  }
  if (missing.length) throw Error('Untested syntax kinds ' + missing.join(', '))
  const regular = [...seen].filter(k => ts.SyntaxKind.FirstNode <= k && k <= ts.SyntaxKind.SourceFile)
  console.log(regular.length, 'node kinds in FirstNode..SourceFile')
}

function tree(root, byte) {
  const rows = []
  function visit(node) {
    seen.add(node.kind)
    const first = rows.length
    ts.forEachChild(node, visit)
    rows.push([node.kind, byte[node.getStart(root)], byte[node.end], first].join(' '))
  }
  visit(root)
  return rows
}

export function reference(path, mode, source = readFileSync(path, 'utf8')) {
  const byte = offsets(source)
  if (mode === 'tokens') return { status: 0, rows: scan(source, byte) }
  const root = parse(path, source)
  // A JavaScript check can report a missing body on a recovery node before
  // the parser error that created it. The raw grammar stops at that error.
  const [error] = (root.flags & ts.NodeFlags.JavaScriptFile) && root.parseDiagnostics.length
    ? root.parseDiagnostics : syntacticDiagnostics(root)
  if (error) return { status: 1, rows: [`error ${error.code} ${byte[error.start]}`] }
  return { status: 0, rows: tree(root, byte) }
}

export function compare(path, mode, binary, status, expected) {
  if (mode === 'tree' && status !== undefined && expected.status !== status) {
    throw Error(`${path} unexpected oracle result ${expected.rows[0]}`)
  }
  if (!binary) return true
  const run = spawnSync(binary, [path], { encoding: 'utf8', maxBuffer: 128 << 20, timeout: 30000 })
  if (run.error) throw run.error
  const rows = run.stdout.trimEnd().split('\n')
  const mismatch = expected.rows.findIndex((line, i) => line !== rows[i])
  if (mismatch < 0 && rows.length === expected.rows.length && run.status === expected.status) return true
  const index = mismatch < 0 ? expected.rows.length : mismatch
  console.error(path, index, 'expected', expected.status, expected.rows[index],
    'got', run.status, rows[index], run.stderr.slice(0, 120))
  return false
}

function generatedFixtures(test, recovery = false) {
  const ops = '|| ?? && | ^ & == != === !== < > <= >= in instanceof << >> >>> + - * / % **'.split(' ')
  const rows = ops.flatMap(a => ops.map(b => `v ${a} w ${b} x;`))
  const dir = mkdtempSync(join(tmpdir(), 'seedbed-ts-'))
  try {
    function example(name, source, status, extension = '.ts') {
      const path = join(dir, name + extension)
      if (extension.includes('/')) mkdirSync(dirname(path), { recursive: true })
      writeFileSync(path, source)
      test(path, status)
    }
    if (!recovery || recovery === 'arrow-angle') {
      const rejected = ['', 'in', 'in T', 'in out T', 'in const T', 'in /*c*/ T', 'this', '"a"', '{a:T}', '123']
      const accepted = ['T', 'T,', 'const T', 'out T', 'async', 'await', 'yield', 'number', 'const T = U', 'const T extends U']
      for (const [status, names] of [accepted, rejected].entries()) {
        for (const [i, name] of names.entries()) {
          for (const [j, prefix] of ['', 'async '].entries()) {
            example(`arrow-angle-${status}-${i}-${j}`, `let f = ${prefix}<${name}>(x) => x;`, status)
          }
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'arrow-module') {
      const heads = ['x => ', 'async x => ', '(x: T) => ', '<T,>(x: T) =>\n']
      const declarations = [
        "import 'm'", "import * as ns from 'm'", "import { x } from 'm'", 'import id',
        'import #x', 'import type', 'import from', 'import this', 'export {}', 'export = x',
        'export default 0', "export * from 'm'", 'export const x=0', 'export type T=0',
        'export as namespace X', 'export type {}', 'export declare function f(): void'
      ]
      const invalid = ['import', 'import + x', 'import =', 'import 1', 'export', 'export +', 'export /']
      const expressions = ["import('m')", 'import.meta', "import<T>('m')", "import /*c*/ ('m')"]
      for (const ext of ['.ts', '.tsx']) {
        heads.forEach((head, i) => {
          declarations.forEach((body, j) => example(`arrow-module-${i}-${j}`, head + body, 1, ext))
          invalid.forEach((body, j) => example(`arrow-invalid-${i}-${j}`, head + body, 1, ext))
          expressions.forEach((body, j) => example(`arrow-import-${i}-${j}`, head + body, 0, ext))
        })
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'arrow-colon') {
      const heads = ['c ? async(x): y => ', 'p ? c ? async(x): y => ']
      const bodies = [
        'await()', 'await.foo', 'await?.x', 'await.x()', '{return await}', 'await /*gap*/ ( )',
        'await /*gap*/ .return', 'await?.f /*gap*/ ()', '{ return /*gap*/ await /*end*/ }'
      ]
      const controls = [
        'p ? (c ? async(x): y => await) : z;', 'p ? { a:c ? async(x): y => await } : z;',
        'p ? c ? async(x): y => await = n : z;', 'c ? async(x): y => await(p) : z;',
        'p ? c ? async(x): y => await(p) : z : q;', 'c ? async(x): y => await;',
        'c ? async(x): y => await[p];', 'c ? async(x): y => await + 1 : z;'
      ]
      for (const ext of ['.ts', '.tsx']) {
        controls.forEach((s, i) => example(`colon-control-${i}`, s, 0, ext))
        bodies.forEach((s, i) => example(`colon-rollback-${i}`, heads[0] + s + ';', 0, ext))
        heads.forEach((head, i) => {
          for (const [j, s] of [...bodies, 'await', 'await++.x', 'await--.x'].entries()) {
            example(`colon-commit-${i}-${j}`, head + s + ' : z;', 1, ext)
          }
        })
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'arrow-statement') {
      const heads = ['x => ', 'async x =>\n', '(x) => ', '(x: T): T => ', '<T,>(x: T) => /*c*/ ']
      const statements = [
        'const k=1', 'var k', 'return k', 'if (a) ;', 'while (a) {}', 'do {} while (a)',
        'for (;;) {}', 'with (obj) {}', 'switch (k) {}', 'try {} finally {}', 'debugger',
        'break', 'continue', 'throw k', 'catch {}', 'finally {}', '@d class {}', 'enum E {}'
      ]
      const expressions = [
        '{}', '{ return x }', '{ while (a) {} }', 'function f() {}', 'class C {}',
        '(@d class {})', 'async function f() {}', '({ if: 1 })', 'obj.throw', 'x ? y : z'
      ]
      for (const ext of ['.ts', '.tsx']) {
        heads.forEach((head, i) => {
          statements.forEach((body, j) => example(`arrow-statement-${i}-${j}`, head + body, 1, ext))
          expressions.forEach((body, j) => example(`arrow-expression-${i}-${j}`, head + body, 0, ext))
        })
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'object-property') {
      const objectMethodsInFor = [
        ['f(a = (b in c)) {}', 'set f(a = (b in c)) {}', 'f() { function nested(a = (b in c)) {} }',
          'f: b in c', 'f = b in c', '[b in c](){}', '...(b in c)', 'get f(){return b in c;}',
          'x: b in c, f(a = (b in c)) {}',
          'get, set, async, get: 1, set = 2', 'π?! = b in c', 'x?!: b in c', 'async *f<T>(x:T){ yield await x }',
          'get [b in c](){return 1}, set [b in c](x){}', 'get(){}, set<T>(x:T){}', '...{x: b in c}', 'get [π]()'],
        ['f(a = b in c) {}', 'set f(a = b in c) {}', 'f() { function nested(a = b in c) {} }',
          '...b in c', 'async f(a = b in c) {}', '*f(a = b in c) {}', 'f<T>(a = b in c) {}',
          '[b in c](a = b in c) {}', 'f(a = b in c) {}, g: b in c', 'x: b in c, f(a = b in c) {}',
          'π = b in c, ...u in v', 'π: b in c, ...u in v', 'π =', 'x:', '...', '"π"', '[π]', 'get [π]', 'get [π](', '*f']
      ]
      for (const [status, members] of objectMethodsInFor.entries()) {
        for (const ext of ['.ts', '.tsx']) {
          members.forEach((value, i) => example('loop-object-' + status + '-' + i,
            'for (const x = { ' + value + ' };;) {}', status, ext))
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'member-marker') {
      const heads = [
        'type', 'interface', 'module', 'namespace', 'readonly', 'abstract', 'async', 'declare',
        'public', 'private', 'protected', 'override', 'accessor', 'static', 'get', 'set', 'const',
        'var', 'is', 'let', 'export', 'default', 'await', 'constructor', 'yield'
      ]
      const tails = [' \ufffd', ' /*c*/ \ufffd', '\n\ufffd', ' \ufffda', ' \ufffd b', ' \ufffc']
      for (const ext of ['.ts', '.tsx']) {
        heads.forEach((head, i) => {
          tails.forEach((tail, j) => example(`member-marker-${i}-${j}`, `class C{${head}${tail}}`, 1, ext))
          const status = head === 'constructor' ? 1 : 0
          example(`marker-block-${i}`, `class C{${head} /*\ufffd*/;}`, status, ext)
          example(`marker-line-${i}`, `class C{${head} //\ufffd\n;}`, status, ext)
        })
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'member-error') {
      const heads = ['', 'x;', 'declare! ', 'x\n', 'a(){} ', 'static{} ', 'get m(){} ', ';']
      const tails = ['`', '`a', '`x${', '`\\x', "'", '"', '0x', '1e', '/*', '#', '\\', '@', '/', '??', '...', '<', '\\u', '\ufffd']
      for (const ext of ['.ts', '.tsx']) {
        heads.forEach((head, i) => {
          tails.forEach((tail, j) => example(`member-error-${i}-${j}`, `class C{${head}${tail}}`, 1, ext))
          example(`member-private-${i}`, `class C{${head}#x}`, 0, ext)
        })
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'declare-field') {
      const heads = ['declare!', 'declare?', 'static declare !', 'static declare?', 'decl\\u0061re!']
      const accepted = ['T', '/*c*/ T: U', "'k'", '#x', '1', '[key]', 'y(){}', 'y=0', ';T', '\nT', ':U', '=0']
      const rejected = ['/*c*/ 1e', '0x', '`', '{', '#', '...', '/', '?', '!', '/*', '@d y', '(', '\\']
      for (const ext of ['.ts', '.tsx']) {
        for (const [status, rows] of [accepted, rejected].entries()) {
          heads.forEach((head, i) => {
            rows.forEach((tail, j) => example(`declare-field-${status}-${i}-${j}`,
              `class C{${head} ${tail}}`, status, ext))
          })
        }
        for (const [i, head] of ['declare!:T', 'declare?:T', 'declare! = 0', 'declare?=0'].entries()) {
          example(`declare-invalid-${i}`, `class C{${head} other}`, 1, ext)
          example(`declare-valid-${i}`, `class C{${head};other}`, 0, ext)
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'member-comment') {
      const heads = [
        'type', 'interface', 'module', 'namespace', 'readonly', 'abstract', 'async', 'declare',
        'public', 'private', 'protected', 'override', 'accessor', 'static', 'get', 'set', 'const',
        'var', 'is', 'let', 'export', 'default', 'await', 'constructor', 'yield', 'static type',
        'async type', 'readonly type', 'export default', 'declare readonly', 'const async'
      ]
      const broken = ['/*', '/*c*/ /*', '/*\n', '\n/*', '/*c*/ (']
      for (const ext of ['.ts', '.tsx']) {
        heads.forEach((head, i) => {
          broken.forEach((tail, j) => example(`member-comment-${i}-${j}`, `class C{${head} ${tail}}`, 1, ext))
          const status = head === 'constructor' || head === 'export default' ? 1 : 0
          example(`member-semi-${i}`, `class C{${head} /*c*/ ;}`, status, ext)
          example(`member-colon-${i}`, `class C{${head} /*c*/ : X}`, status, ext)
        })
      }
      if (recovery) return
    }
    if (recovery === 'field-recovery') {
      const accepted = ['declare! T', 'declare? T', 'static declare ! T', 'static declare? T', 'declare! x:T']
      const rejected = [
        'publik x', 'publicFoo x', 'privateVar x', 'publicVariable x', 'type /*', 'interface /*',
        'x:T 1e', 'static type T', 'static module {', 'x: T _', 'static declare 1e', 'declare! 1e'
      ]
      for (const ext of ['.ts', '.tsx']) {
        for (const [status, rows] of [accepted, rejected].entries()) {
          rows.forEach((text, i) => example(`field-recovery-${status}-${i}`, `class C{${text}}`, status, ext))
        }
      }
      return
    }
    if (!recovery || recovery === 'field-terminator') {
      const heads = ['x:T', 'x!:T', 'x?:T', 'x=0', 'x:T=0', '#x', '[k]', "'key'", '1', 'x']
      const tails = ["'", '`', '/*c*/ "', '1e', '0x', '0b2', '#', '\\', '/*', '\n/*',
        "\n'", '\n1e', '@d y', '/*c*/ (', 'T']
      for (const ext of ['.ts', '.tsx']) {
        heads.forEach((head, i) => {
          tails.forEach((tail, j) => example(`field-term-${i}-${j}`, `class C{${head} ${tail}}`, 1, ext))
          example(`field-explicit-${i}`, `class C{${head};other}`, 0, ext)
          example(`field-implicit-${i}`, `class C{${head}\nother}`, 0, ext)
        })
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'field-names') {
      const heads = ['x', 'x?', 'x!', 'readonly x', 'static var', 'static let', 'static const',
        'static is', 'static type', 'static interface', 'static module', 'static namespace']
      const tails = ['\\', '\0', '/*', '\n/*', '#', 'T', '1e', '{', '@d y']
      for (const ext of ['.ts', '.tsx']) {
        heads.forEach((head, i) => {
          tails.forEach((tail, j) => example(`field-name-${i}-${j}`, `class C{${head} ${tail}}`,
            head === 'static const' && tail === 'T' ? 0 : 1, ext))
          example(`field-name-asi-${i}`, `class C{${head} /*\n*/ other}`, 0, ext)
        })
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'heritage-start') {
      const names = [
        ['class implements {}', 'class implements<T> {}', 'class implements A {}',
          'class implements implements {}', 'const C = class implements<T> extends Base<T> {}',
          'class implements /*c*/ extends T {}'],
        ['class implements #private {}', 'class implements "x" {}']
      ]
      const tails = [
        ['{}', '{} implements A', '{}, B', '{} extends A', 'implements', 'implements foo',
          "implements import('y')", 'implements import.meta', "implements import<T>('y')",
          'implements await(p)', 'implements yield', 'implements `text`', 'import.meta.T', "import('y').A<T>"],
        ['implements()/x/', 'implements import x', 'implements ...', 'implements @d', 'implements in t',
          'implements||x', 'implements ? t : x', 'implements as T', '{} + f', '{}.m']
      ]
      for (const ext of ['.ts', '.tsx']) {
        for (const status of [0, 1]) {
          names[status].forEach((source, i) => example(`class-name-${status}-${i}`, source, status, ext))
          for (const [j, head] of ['class C', 'interface I'].entries()) {
            tails[status].forEach((tail, i) => example(`heritage-start-${j}-${status}-${i}`,
              `${head} extends ${tail} {}`, status, ext))
          }
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'method-context') {
      const accepted = [
        'const o={async *[await(k)](a=await(x),b=yield(y)){yield await(z)}}',
        'async function f(){class C{m(a=await(x)){await(x)} } await(x)}',
        'class C{async m(@await() x){}}',
        'class C{*m(a=yield(x)){ yield(z) }}',
        'class C{async m(@await(p) x){}}',
        'class C{async *m<T>(@d a=await(x),b=yield(y)):this is U {yield await(z)}}',
        'export async function* f(a=await(x),b=yield(y)){yield await(z)}',
        'async function f(){function g(a=await(x)){return await(x)}; return await(x)}',
        'class C{m()\n{await(x)}}'
      ]
      const rejected = [
        'export class C{async m(@await() x){}}',
        'async function f(){class C{async m(@await() x){}}}',
        'export class C{m(@await(p) x){}}',
        'const x=function()\n;',
        'class C{get p() /*',
        'class C{m()/*'
      ]
      for (const [status, rows] of [accepted, rejected].entries()) {
        for (const [i, source] of rows.entries()) {
          for (const ext of ['.ts', '.tsx']) example(`method-context-${status}-${i}`, source, status, ext)
        }
      }
      // The scanner encounters the bad quote before the parser reports the earlier missing body.
      for (const [source, code, start] of [["class C{get p() '", 1005, 16], ["class C{m() '", 1144, 12]]) {
        for (const ext of ['.ts', '.tsx']) {
          const name = 'method-diagnostic-' + code
          const root = parse(name + ext, source)
          const [raw] = root.parseDiagnostics
          const [first] = syntacticDiagnostics(root)
          if (raw?.code !== 1002 || raw.start !== source.length || first?.code !== code || first.start !== start) {
            throw Error(`Unexpected diagnostic order for ${name + ext}`)
          }
          example(name, source, 1, ext)
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'condition-sequences') {
      const accepted = [
        'if (a, b, c) f();', 'if (a in b, c) ;', 'if (a) b(); else if (c, d) c();',
        'while (a,b in c) break;', 'while (a, b, c) {}', 'do {} while (a, b) f();', 'do {} while (a, b);',
        'for (; (a in b, c);) {}', 'switch (a,b,c) {case x, y: break;}', 'with (a, b) x();',
        'if (/*前*/π, b, (()=>c)()) ;', 'if (a,b ? c : d, e = f) {}', 'while (a = b, c) ;'
      ]
      const rejected = [
        'if(a,b,c,){}', 'switch (a, b) {case x, : break;}', 'if a,b);', 'if (){}',
        'if (a, ){}', 'if (,a) {}', 'if (a,,b) {}', 'if (a,b] {}', 'switch (a,) {default:}',
        'do ; while (a,,b);', 'with (a,,b) {}', "if (a, 'unterminated) {}"
      ]
      for (const [status, rows] of [accepted, rejected].entries()) {
        for (const [i, source] of rows.entries()) {
          for (const ext of ['.ts', '.tsx']) example(`condition-sequence-${status}-${i}`, source, status, ext)
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'required-eof') {
      const heads = [
        'if (a)', 'while(a)', 'for(;;)', 'for(x in y)', 'for(x of y)', 'do', 'label:',
        'if(a) x(); else', 'with(a)', 'if(x) if(y)', 'if(a)/*π*/x();else', 'if(a) ; else if(b)'
      ]
      const tails = ['', ' ', ' /*π*/', '\n', ' /*open', ' //a\n', ';', ' }', ' )', ' else', ' catch', ' =>']
      for (const [i, head] of heads.entries()) {
        for (const [j, tail] of tails.entries()) {
          const status = tail === ';' && head !== 'do' ? 0 : 1
          for (const ext of ['.ts', '.tsx']) example('required-eof-' + i + '-' + j, head + tail, status, ext)
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'primary-eof' || recovery === 'condition-recovery') {
      const endings = ['', ' ', '\n', ' /*good*/', ' /*bad']
      const incomplete = [
        ' (', ' (a', ' (a,', ' (a +', ' (a.', ' (a;', ' (a ?', ' (a ? b :', ' ([', ' (a[',
        ' (a &&', ' (a ||', ' (a ? b', ' (a ? b : c', ' (a,b,', ' ((a,', ' (f(', ' (x =>',
        ' (x => y', ' (++', ' (x as A,'
      ]
      const cases = []
      const heads = ['do {} while', 'switch']
      if (recovery === 'condition-recovery') {
        heads.push('if', 'while', 'with')
        incomplete.push('', ' (a as')
      }
      for (const head of heads) {
        for (const part of incomplete) {
          for (const end of endings) cases.push([head + part + end, 1])
        }
      }
      if (recovery !== 'condition-recovery') {
        for (const head of ['const π =', 'x +=', 'new', 'π &&', 'x =>', 'a ? b :', 'x = /z/ +', 'x,']) {
          for (const end of [...endings, ' //eof', ' /*π*/ ;', ' #']) cases.push([head + end, 1])
          cases.push([head + ' Ω;', 0])
        }
      }
      for (const [i, [source, status]] of cases.entries()) {
        for (const ext of ['.ts', '.tsx']) example('primary-eof-' + i, source, status, ext)
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'statement-comment') {
      const heads = [
        '', ';', 'x();', 'let π = 1;', 'if(a) ;', 'if(a){}', '{', '{;', '{{', '{ const x=1;',
        'function f(){', 'type X = {', 'interface X {', 'namespace Foo {', 'switch (x) {',
        'switch(x){case 0:', 'switch(x){case 0:x();', 'x\n', '{ return;', '{ throw x;',
        'x +', 'if(a)', 'if(a);else', 'label:', 'while (a)', 'do', 'for(;;)', 'throw', 'x &&',
        'const z =', 'const f = () =>', 'if(a) if (b)', 'try {', 'try {} catch {', 'try {} finally {',
        'static {}', '(function(){', 'class X{static {', 'function f(){return\n', '//π\n', 'const g = `a${',
        'x /*closed*/ \n', '(π);', '(() => {', 'for (const a of b) {',
        'π', 'let', 'is', 'type', 'interface', 'module', 'namespace', 'declare', 'if(a) x', 'throw x',
        'throw let', 'if(a) declare', 'let x = π', 'const f = () => x', 'x + y', 'a: x', 'function f(){π',
        'if(a) x + y'
      ]
      const tails = ['/*', ' /*bad', '\n/*π', ' /*ok*/ /*bad']
      for (const [i, head] of heads.entries()) {
        for (const [j, tail] of tails.entries()) {
          for (const ext of ['.ts', '.tsx']) example('statement-comment-' + i + '-' + j, head + tail, 1, ext)
        }
      }
      const closed = ['/*π*/', 'π /*ok*/', 'if(a) /*ok*/ ;', 'label: /*ok*/ {}', 'x + /*ok*/ y', '{/*ok*/}']
      for (const [i, source] of closed.entries()) {
        for (const ext of ['.ts', '.tsx']) example('statement-comment-closed-' + i, source, 0, ext)
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'trailing-comment') {
      const heads = [
        'return', 'function f(){ return', 'function f(){return π +', 'return x', 'return (', 'return *',
        'throw', 'throw x', 'throw(', 'break', 'continue', 'break name', 'continue label', 'debugger',
        'while(a) break', 'for(;;) continue', '{ debugger', 'label: return', 'if(x) return', 'if(x) throw',
        'function f(){throw π', 'while(x) {break;', 'return /*good*/', 'return\n', 'throw\n', 'return x +',
        'return π &&', 'function f()', 'function f<T>(x:T):T', 'async function f()', 'function* f()',
        'declare function f()', 'export default function f()', 'export function f()', 'let f = function()',
        'const f = function π<T>(x:T):void', 'class C { f()', 'class C { constructor()', 'class C { get x()',
        'class C { set x(a)', 'class C { static f()', 'class C { async *f()', 'const x = { f()',
        'const x = { get π()', 'const x = { set x(a)', 'const x = { async f<T>(x:T)', 'const x = { *f()',
        'namespace A { function f()', 'function F(){function f()', 'class C { f():void', 'class C { get a():A',
        'let f = function f():any', 'interface X { f()'
      ]
      const tails = ['/*', ' /*bad', '\n/*π', ' /*ok*/ /*bad', ' /*\n', ' /** ']
      for (const [i, head] of heads.entries()) {
        for (const [j, tail] of tails.entries()) {
          for (const ext of ['.ts', '.tsx']) example('trailing-comment-' + i + '-' + j, head + tail, 1, ext)
        }
      }
      const controls = [
        ['function f(){ return /*π*/ }', 0], ['function f(){ throw /*π*/ x }', 0],
        ['function f() /*π*/ {}', 0], ['function f() /*π*/ ;', 0], ['class C { f() /*π*/ {} }', 0],
        ['while(x) break /*π*/ ;', 0], ['function f() "bad', 1], ['let f = function() "bad', 1],
        ['class C { get x() "bad', 1], ['function f(){ return + /*π*/ }', 1]
      ]
      for (const [i, [source, status]] of controls.entries()) {
        for (const ext of ['.ts', '.tsx']) example('trailing-comment-control-' + i, source, status, ext)
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'comment-line') {
      const endings = ['\n', '\r', '\r\n', '\u2028', '\u2029', '', '\u0085', '\v', '\f']
      for (const [i, sep] of endings.entries()) {
        const comment = '/*π' + sep + 'Ω'
        const scanner = ts.createScanner(ts.ScriptTarget.Latest, true, ts.LanguageVariant.Standard, comment)
        if (scanner.scan() !== ts.SyntaxKind.EndOfFileToken || scanner.hasPrecedingLineBreak() !== (i < 5)) {
          throw Error('unexpected compiler line flag for ' + JSON.stringify(sep))
        }
        const heads = ['throw', 'if(x) throw', 'function f(){throw', 'throw\n', 'return', 'x +', 'x;', 'if(a)']
        for (const [j, head] of heads.entries()) {
          for (const ext of ['.ts', '.tsx']) example('comment-line-' + i + '-' + j, head + ' ' + comment, 1, ext)
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'do-recovery') {
      const complete = [
        'do{}', 'do ;', 'do x;', 'do if(a) {}', 'do while(a);', 'do { f(π) }', 'do { /*π*/ }',
        'do label:;', 'do return;', 'do const a = 2;', 'do for(;;){}'
      ]
      const automatic = [
        'do x', 'do x()', 'do return', 'do break', 'do debugger', 'do if(x)y', 'do () => {}',
        'do let a = 1', 'do throw x'
      ]
      const tails = [
        '', ' ', ' /*π*/', '/*', ' /*bad', '\n/*π', ' /*ok*/ /*bad', ' //a\n', ';', ' )', 'x',
        ' while', ' while(x);', ' while (x) /*bad'
      ]
      let i = 0
      function pair(source, status) {
        for (const ext of ['.ts', '.tsx']) example('do-recovery-' + i, source, status, ext)
        i++
      }
      for (const head of [...complete, ...automatic]) {
        for (const tail of tails) pair(head + tail, complete.includes(head) && tail === ' while(x);' ? 0 : 1)
      }
      const incomplete = [
        'do {', 'do {x', 'do {return', 'do {f();', 'do y +', 'do if', 'do if(', 'do if(a)',
        'do function f()', 'do try{}', 'do throw', 'do [', 'do x(', 'do x[',
        'do x.y', 'do x.', 'do /x/', 'do let a =', 'do let a = π', 'do for(;;)', 'do class A',
        'do class X {}', 'do try {', 'do (() => {}', 'do (() => {})', 'do (x', 'do async () =>',
        'do switch(x){', 'do if(a) {', 'do /*ok*/', 'do import', 'do const π: A', 'do }', 'do do {}'
      ]
      for (const head of incomplete) pair(head + ' /*bad', 1)
      const types = [
        'do x as', 'do x satisfies', 'do let a:', 'do function f(x:', 'do type X =', 'do let x: A |',
        'do ({x:', 'do if (x as', 'do throw x as', 'do return x as', 'do let a: T = x as', 'do (x as',
        'do function f<T extends', 'do x! as', 'do ({p: x as'
      ]
      for (const head of types) {
        for (const tail of ['', ' ', ' /*bad', '/*π*/', '/*bad', '\n']) pair(head + tail, 1)
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'switch-boundary') {
      const starts = [
        '', 'case', 'case π', 'case x,', 'case x as', 'case x +', 'case 1:', 'case 1: x()',
        'case 1: throw', 'case 1: break', 'case 1:default', 'default', 'default:', 'default: case',
        'default: let', 'default: case x:', 'case 1: try {}', 'case 1: import', 'case 1: /*α*/case',
        'default: catch', 'default: finally'
      ]
      const tails = ['', ' ', '\n', ' /*good*/ ', '/*π*/', ' /*bad', '/*bad', ' //comment']
      for (const [i, head] of starts.entries()) {
        for (const [j, tail] of tails.entries()) {
          for (const ext of ['.ts', '.tsx']) example('switch-prefix-' + i + '-' + j, 'switch(s) {' + head + tail, 1, ext)
        }
      }
      const complete = [
        '', ';', 'π;', 'break;', '{}', 'if(x);', 'throw\n', 'class C{}', 'let a=1;', 'export {};',
        'case 1:break;', 'default:', '//π\n', 'try{}catch{}'
      ]
      const implicit = ['fallthrough()', 'return']
      const incomplete = ['if(x)', 'throw ', 'const a = ', 'try{}', 'x:', 'a,', 'x?y:', 'else']
      const bodies = [...complete, ...implicit, ...incomplete]
      const ends = [' case x,y: break; }', ' default: }', ' }', '']
      for (const [i, body] of bodies.entries()) {
        for (const [j, tail] of ends.entries()) {
          for (const [k, label] of ['case a,b:', 'default:'].entries()) {
            const source = 'switch(s) {' + label + body + tail
            const name = 'switch-boundary-' + i + '-' + j + '-' + k
            const valid = tail && (complete.includes(body) || (implicit.includes(body) && tail === ' }'))
            for (const ext of ['.ts', '.tsx']) example(name, source, valid ? 0 : 1, ext)
          }
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'for-header') {
      const heads = [
        'for', 'for await', 'for (', 'for (;', 'for (;;', 'for (let x;', 'for (let x;;',
        'for (let x', 'for (let x of', 'for (let x in', 'for await (x of', 'for (using x of',
        'for (x', 'for (x of', 'for (x in', 'for (let', 'for (;x;', 'for (;x', 'for (;;x',
        'for (;x; x++', 'for (const x of y', 'for (let x of y)', 'for (;;)', 'for (x in y)',
        'for await (x', 'for await (let x', 'for await (let', 'for await (using x',
        'for await (x in', 'for await (x;', 'for (x as', 'for (;x as', 'for (x of y as',
        'for (const x:', 'for (const', 'for (;x.', 'for (x of y.', 'for (;;x.', 'for (let x,',
        'for (; x =', 'for (x of y +', 'for (x of y ?', 'for (x of <T>', 'for (using'
      ]
      const tails = ['', ' ', '\n', ' /*good*/ ', '/*π*/', ' /*bad', '/*bad', ' //comment']
      for (const [i, head] of heads.entries()) {
        for (const [j, tail] of tails.entries()) {
          for (const ext of ['.ts', '.tsx']) example('for-header-' + i + '-' + j, head + tail, 1, ext)
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'catch-binding') {
      const heads = [
        'try{}catch(', 'try { π; } catch (', 'if (a) try {} catch (',
        'try { try {} catch(', 'function f(){ try{}catch(', 'try {} catch/*π*/('
      ]
      const tails = ['', ' ', '\n', ' /*good*/ ', '/*π*/', ' /*bad', '/*bad', '//comment',
        '  ){}', ' x', ' x:', ' {}', ' [', ' #name) {}', ' ,){}']
      for (const [i, head] of heads.entries()) {
        for (const [j, tail] of tails.entries()) {
          for (const ext of ['.ts', '.tsx']) example('catch-binding-' + i + '-' + j, head + tail, 1, ext)
        }
      }
      for (const [i, source] of [
        'try {} catch {}', 'try {} finally {}', 'try {} catch (e) {} finally {}',
        'try { π; } catch ( /*π*/ e: unknown ) {}', 'try {} catch ({x: [a, b]}) {}',
        'try {} catch (\n// missing?\n e) {}'
      ].entries()) {
        for (const ext of ['.ts', '.tsx']) example('catch-binding-valid-' + i, source, 0, ext)
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'condition-opener') {
      const heads = ['if', 'while', 'with', 'switch', 'do {} while']
      const tails = ['', ' ', '\n', ' /*good*/', '/*π*/', ' /*bad', '/*bad', '//comment', ' x', ' ;', ' )', ' (a']
      for (const [i, head] of heads.entries()) {
        for (const [j, tail] of tails.entries()) {
          for (const ext of ['.ts', '.tsx']) example('condition-opener-' + i + '-' + j, head + tail, 1, ext)
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'missing-type-eof') {
      const heads = [
        'type X =', 'type X = A |', 'const x:', 'function f(x:', 'const x = a as',
        'const x = a satisfies', 'interface A { x:', 'function f<T extends'
      ]
      for (const kw of ['if', 'while', 'with', 'switch', 'do {} while']) {
        for (const op of ['as', 'satisfies']) heads.push(kw + ' (π ' + op)
      }
      const tails = ['', ' ', ' /*bad', '/*bad', '/*π*/', ' /*π*/ ', '\n', ' //comment', '//comment', '/**']
      for (const [i, head] of heads.entries()) {
        for (const [j, tail] of tails.entries()) {
          for (const ext of ['.ts', '.tsx']) example('missing-type-eof-' + i + '-' + j, head + tail, 1, ext)
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'condition-eof') {
      const endings = ['', ' ', '\n', ' /*π*/', ' /*open']
      const incomplete = [
        '', ' (', ' (a', ' (a,', ' (a, b', ' (a &&', ' (a.', ' (a ? b', ' (a +', ' (a =',
        ' (a as', ' (f(', ' (a[', ' (a + (b', ' (a ?? b', ' (a, /*π*/x'
      ]
      const cases = ['if (   ']
      for (const kw of ['if', 'while', 'with']) {
        for (const body of incomplete) {
          for (const end of endings) cases.push(kw + body + end)
        }
      }
      for (const kw of ['switch', 'do ; while']) {
        for (const end of endings) cases.push(kw + ' (a, b' + end)
      }
      for (const [i, source] of cases.entries()) {
        for (const ext of ['.ts', '.tsx']) example(`condition-eof-${i}`, source, 1, ext)
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'chain-context') {
      const accepted = new Set([
        'f<T>?.();', 'f<T>?.[x];', 'f<T>.0', 'super.#x;', 'new super<T>();', 'new super.x();',
        'new.foo;', 'new (import(\'m\'))();', 'new.target;', 'import.meta;',
        'for (let a = (x in xs);;);', 'for (let a = f(x in xs);;);', 'for (x = (y in z) in w);',
        'for (x = f(y in z) in w);', 'x = [,,a,,...b,];', 'x = {a, ...b, [c]: d,};',
        'a.b?.c!.d?.[i](e);', '(n?.a).#x;', 'f<T>`a${b}`.c;', 'x = new A<B>[i].m();',
        'x = new A<B>(c).d;', 'x = new new A<B>()();', 'x = (x,y).a(b,c);',
        'class A extends B<C> {}', 'class A extends B<C>(x).d {}', '@(a[i]) class A {}',
        'x = import(\'a\')?.then;', 'x = import.meta.env;', 'x = new.target?.name;',
        'x = (async function() {})();'
      ])
      const cases = new Set([...accepted,
        'f<T>?.#x;', 'f<T>.', 'new C<T>.', 'f<T>.\nlet y;', 'f<,>?.#x;', 'new C<,>?.#x;',
        'f<T>?.x;', 'new C<T>?.x;', 'f<T>.#x;', 'f<T>?.;', 'f<,>.', 'new C<T>.#x;', 'f<T>?.#x.y',
        'super<T>.x;', 'super<T>();', 'super?.name;', 'super<,>();', 'new import(\'m\');',
        'import?.meta;', 'new .;', 'for (x = [y in z] in w);', 'x = f(,a);', 'x = f(a,,);',
        'x = {,a};', 'x = [...];', 'a[ ];', 'a?.[ ];', 'n?.a.#x;', 'x = new A?.b();', 'x = (x,);',
        'class A extends B<C>.D {}', '@a[i] class A {}'
      ])
      for (const head of ['f<T>', 'f<,>', 'new F<T>', 'new F<,>']) {
        for (const suffix of ['.x;', '.#x;', '.\nlet x;', '.\nlet;', './* */ let x;', '.;', '?.#x;',
          '?.x;', '?.;', '?.\nlet y;', '.1;', '../']) {
          const s = head + suffix
          cases.add(s)
          if (head.endsWith('<T>') && suffix === '.1;') accepted.add(s)
        }
      }
      for (const args of ['<,>', '<T,>', '<T,,>', '<>', '<,T>', '<T,,U>', '<A<,>>', '<T<,B>,>',
        '<T', '<', '<<T>>', '<@>', '<any>']) {
        for (const suffix of ['();', '.x;', ';', '[k];']) cases.add('super' + args + suffix)
      }
      for (const ext of ['.ts', '.tsx']) {
        Array.from(cases).forEach((s, i) => example(`chain-context-${i}`, s, accepted.has(s) ? 0 : 1, ext))
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'jsx-parent') {
      const accepted = ['<A/>', '<A><B/></A>', '<A><B></B></A>', '<A><A></A></A>']
      const rejected = [
        '<A><B></A>', '<A><B></A></A>', '<A><B></C>', '<A><B></C></A>', '<A><A></A>', '<A><B></A></B>',
        '<A><B></A></C>', '<A><B></A>bad', '<A><B></A></>', '<A><B></A >', '<A><B></ A>', '<A><B></A',
        '<A>< B></A>', '<A><B></A x>', '<A><B></A/>', '<A><B></a>', '<A.B><Z></A>', '<A><Z></A.B>',
        '<A.B><Z></A.B>', '<A:B><Z></A:B>', '<this.A><Z></this.A>', '<A a="s"><C/><B></A>',
        '<A>{foo}<B></A>', '<A<T> x={foo}><B></A>', '<A x=<B/>><C></A>', '<A><B><C></B></A>', '<A>{<B></A>}',
        '<A><B x=<C></A>/>', '<><A><B></A></>', '<><B></>', '<A><B></A.>', '<A><B></A:>', '<A><B></A.></A>',
        '<A><B></A:></A>', '<A>< /*x*/ B></A>', '<A><B></ /*x*/ A>', '<X><A><B></A></X>', '<A><B></A>;',
        '<A><B></A.foo>', '<A><B></A/* */>', '<X><A><B></A></Z>', '<X><A><B></A></X></Z>', '<A><B></A-x>',
        '<A-x><B></A-x>', '<a:b><c></a:b>', '<this><Z></this>', '<A><B></A!.>', '<A.B><Z></A . B>',
        '<A.B><Z></A. B>', '<A><B></A :>', '<A><B></A .>', '<A><B></A::>', '<A><B></A\u0301>',
        '<A.B><Z></A.B.>', '<A:B><Z></A:B:>', '<A><B></B>', '<A><B></A.B></A>', '<A><B></A:B></A>',
        '<A><B></a></A>', '<A><B></A.B/>', '<A><B></A name="s">'
      ]
      for (const [status, rows] of [accepted, rejected].entries()) {
        rows.forEach((s, i) => example(`jsx-parent-${status}-${i}`, s, status, '.tsx'))
      }
      if (recovery) return
    }
    if (recovery === 'jsx-outer-recovery') {
      const cases = [
        '<A><B></A><Z/>', '<A><B><C></A>', '<A><B><C></A></A>', '<A><><B></A></>', '<X><A><B></A>',
        '<><A><B></A>', '<A><B></A> <>', '<A><B></A><B></B></A>'
      ]
      cases.forEach((s, i) => example(`jsx-outer-recovery-${i}`, s, 1, '.tsx'))
      return
    }
    if (!recovery || recovery === 'empty-index') {
      const trivia = ['', ' ', '\n', '/**/', ' /*x*/ ', '\r\n', '//comment\n', '\u2028', '/*', '  /*']
      const heads = ['a[', 'a?.[', 'new C()[', 'new A<T>[']
      for (const ext of ['.ts', '.tsx']) {
        for (const [j, head] of heads.entries()) {
          for (const [i, gap] of trivia.entries()) {
            const status = head === 'new A<T>[' && !gap.endsWith('/*') ? 0 : 1
            example(`empty-index-${j}-${i}`, head + gap + '];', status, ext)
          }
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'assignment-context') {
      const cases = [
        ['function* f(){for (x = c ? yield a in b : yield in z);}', 0],
        ['function* f(){for (x = c ? yield in b : yield in z);}', 1],
        ['function* f(){c ? yield*(a): b => b;}', 1],
        ['function* f(){c ? yield*(a): b => b : z;}', 0],
        ['function* f(){c ? k=(a): b => b;}', 0],
        ['for (x = c ? y : v => v in obj);', 0],
        ['for (x = c ? y : v => { return v in obj; };;);', 0],
        ['function* f(){c ? yield (a): b => b;}', 1],
        ['function* f(){c ? yield (a): b => b : z;}', 0],
        ['function* f(){c ? (yield (a)): b => b;}', 0],
        ['function* f(){c ? k=(a): b => b : z;}', 0],
        ['function* f(){for (x = c ? yield* a in b : yield* z in q);}', 0],
        ['function* f(){for (x = c ? yield : yield in q);}', 0],
        ['function* f(){for (x = c ? yield : yield* in q);}', 1],
        ['function* f(){yield\n(a) => b;}', 0],
        ['function* f(){yield\n* (a) => b;}', 1],
        ['function* f(){yield => b;}', 1],
        ['for (x = c ? y in p : z in q);', 0],
        ['for (x = c ? k = y in p : z in q);', 0],
        ['for (x = c ? k = y in p : z = n in q);', 0],
        ['for (x = c ? y in p : z in q;;);', 1],
        ['for (x = c ? y : (z in q);;);', 0],
        ['for (x = c ? y : v => v in obj;;);', 1],
        ['for (x = c ? y : v => (v in obj);;);', 0],
        ['for (x = c ? in p : z in q);', 1],
        ['for (x = c ? y in p : in q);', 1],
        ['for (x = c ? y in p in q);', 1],
        ['x = a + b = c;', 1],
        ['a + b = c;', 1],
        ['c ? x = (a) : b => b;', 0],
        ['c ? x = (a) : b => b : z;', 0],
        ['c ? x += (a) : b => b;', 0],
        ['c ? x ||= (a) : b => b : z;', 0]
      ]
      for (const ext of ['.ts', '.tsx']) {
        cases.forEach(([s, status], i) => example(`assignment-context-${i}`, s, status, ext))
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'assignment-operators') {
      const operators = '= += -= *= **= /= %= <<= >>= >>>= &= |= ^= &&= ||= ??='.split(' ')
      const near = ['a == b;', 'a === b;', 'a => b;', 'a >= b;', 'a >> b;', 'a >>> b;', 'a >>= b >>>= c;']
      for (const ext of ['.ts', '.tsx']) {
        for (const [i, op] of operators.entries()) {
          example(`assignment-${i}`, `π /*前*/ ${op} b = c;`, 0, ext)
          example(`assignment-missing-${i}`, `a ${op} ;`, 1, ext)
          example(`assignment-target-${i}`, `a+b ${op} c;`, 1, ext)
        }
        for (const [i, source] of near.entries()) example(`assignment-near-${i}`, source, 0, ext)
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'name-diagnostics') {
      const invalid = [
        'type 0x', 'interface "x', 'module 123abc', 'namespace 0b2', 'type "open', 'module 0o8',
        'interface 123abc', 'namespace 1e+', 'type 1e+z', '/*π*/type 0x', 'int\\u0065rface {}',
        'interface {}', 'namespace {}', 'module {}', 'module /*', 'module \\', 'module 012',
        'type 09', 'type \n0x', 'interface 1', 'namespace 0', 'module 3', 'type 1', 'type \ufffd'
      ]
      const valid = ['type = 1', 'interface T {}', 'module M {}', 'namespace N {}', 'type T = 1']
      for (const [status, rows] of [valid, invalid].entries()) {
        for (const [i, source] of rows.entries()) {
          for (const ext of ['.ts', '.tsx']) example(`name-diagnostic-${status}-${i}`, source, status, ext)
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'doc-value') {
      const accepted = [
        'T\n* , U', 'T\n* ', 'T\n* | U', 'A \n* & B', 'T\n* .X', '(A\n* )', 'A<B\n* >',
        '[A\n* , B]', 'A | B\n* , U', 'T is A\n* , U', 'function(A\n* , B): C',
        '...\n* T\n* , B', 'T\n* /*c*/ , U'
      ]
      const rejected = [
        'T\n* []', 'A\n* <X>', 'T\n*\n* =', 'T\n* =\n* , U', 'A |\n*', 'A &\n*', 'A<\n*',
        'T is\n*', 'T\n* : X', 'T\n* * =', 'T\n* ,\n* B', 'T\n* =, \n* U'
      ]
      for (const [status, rows] of [accepted, rejected].entries()) {
        for (const [i, row] of rows.entries()) {
          for (const ext of ['.ts', '.tsx']) {
            example(`doc-value-${status}-${i}`, `type T = function(${row}): void`, status, ext)
          }
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'doc-path') {
      const accepted = [
        'module\n* :pkg, T', 'module\n* , T', 'module\r* "x", T', 'module\r\n * :a.b#c, T',
        'module/*\n*/ * :a, T', 'module// hi\n* :z, T', 'module\u2028* :pkg, T', 'module\u2029* , T',
        'module\n* /*c*/ :a, T', 'module\n* :pkg, module\n* :b, T', 'this: module\n* :pkg, T'
      ]
      const rejected = [
        'module\n* : path, T', 'module\n* :pkg , T', 'module\n*\n* :path, T', 'module\n* }',
        'module\n* ,\n* T', 'module\n* :x, T * =', 'module * :pkg, T', 'module\n*= :pkg, T',
        'module\n** :x, T', 'module\n*', 'module\n* :path'
      ]
      for (const [status, rows] of [accepted, rejected].entries()) {
        for (const [i, row] of rows.entries()) {
          for (const ext of ['.ts', '.tsx']) {
            example(`doc-path-${status}-${i}`, `type T = function(${row}): void`, status, ext)
          }
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'doc-optional') {
      const leading = [
        'T\n* =', '...T\n* =', 'T/*\n*/ * =', 'this: T\n* =', 'new: T\n* =', 'A | B\n* =',
        'T is A\n* =', 'A<X>\r\n * =', '...\n* T\n* =', 'T\n* /*c*/ =', 'A\u2028* =', 'A\u2029* =',
        '*\n* =', 'T\n* \n=, U', 'T\n* =, ...S\r* =', 'U[] //comment\n* =', 'A<T>\n* =',
        '1\n* =', 'null\n* =', 'readonly T[]\n* =', 'T\n* /*\n*/='
      ]
      const invalid = ['T\n*=', 'T * =', 'T =\n* , Y', 'T\n** =', 'T\n**=', 'T\n/*\n*/ *=', 'T /*x*/ * =']
      for (const [status, rows] of [leading, invalid].entries()) {
        for (const [i, row] of rows.entries()) {
          for (const ext of ['.ts', '.tsx']) {
            example(`doc-optional-${status}-${i}`, `type T = function(${row}): void`, status, ext)
          }
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'doc-leading') {
      const leading = [
        '...\n* number', '...\r  *string', '...\r\n* T', '...\u2028* T[]', '...\u2029* T.ext',
        '.../*\n*/ * T | U', '...// gap\n* "hello"', '...\n* (T)', '...\n* ?T',
        '...\n* *', '...\n* /*c*/number', '...\n* number =', '...\n* -1', '...\n* true',
        '...\n* this is T', '...\n* A<B>', '...\n* 𝒜.β[]', '...\n* 1[]', '...\n* (x: T) => U',
        '...\n* [a: A]', '...\n* readonly T[]', '...\n* typeof X', '...\n* {a: T}',
        '...\n* import("m").X', 'this: ...\n* number', 'new: ...\n* T', '...\n* A & B',
        '...*', '...*=', '...\n*=', '...\n* * =', '...\nT', '...\n  number', '...\n*\n U'
      ]
      const invalid = [
        '...\n*', '...\n* )', '...\n** number', '...\n*= number', '...\n* ...string',
        '...\n* module:pkg/path', '... * number', '\n* number', '...\n* ,',
        '...\n* * number', '...\n* X.', '...\n* @', '...\n* =>', '...\n* : T'
      ]
      for (const [status, rows] of [leading, invalid].entries()) {
        for (const [i, row] of rows.entries()) {
          for (const ext of ['.ts', '.tsx']) {
            example(`doc-leading-${status}-${i}`, `type T = function(${row}): void`, status, ext)
          }
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'file-modes') {
      const declarationPaths = ['.d.ts', '.d.mts', '.d.cts', '.d.css.ts', '.d.xhtml.ts']
      const standardPaths = ['.ts', '.mts', '.cts', '.d.css.mts', '.d.css.cts', '.d.tsx', '.D.ts', '.d.TS',
        '-dir.d.ts/ordinary.ts', '-dir.d.ts\\ordinary.ts', '.TsX']
      for (const [status, paths] of [declarationPaths, standardPaths].entries()) {
        for (const ext of paths) {
          example('await-path-call', 'await(); export {};', status, ext)
          example('await-path-lines', 'await\nx; export {};', 0, ext)
        }
      }
      for (const ext of ['.TsX', '.tSx', '.d.tsx']) {
        example('mode-jsx', 'const e = <A/>;', 0, ext)
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'module-await') {
      const scripts = [
        '', 'import a = b.c;', 'export as namespace X;', 'import("x");', 'type T = import("x");',
        'namespace N { export const x = 1; }', 'import.foo;', 'new.meta;', 'const o = {export: 1};',
        '"export {};";', '/* import "x"; */', 'const m = "import.meta";', 'const o = {import: {meta: 0}};'
      ]
      const modules = [
        'export {};', 'export * from "x";', 'export default 0;', 'export = x;', 'export const x = 1;',
        'export type T = number;', 'export interface I {}', 'export namespace N {}',
        'export class C {}', 'export function f() {}', 'export import a = b.c;',
        'import "x";', 'import a from "x";', 'import type {X} from "x";', 'import a = require("x");',
        'import.meta;', 'function f() { return import.meta; }', 'import.m\\u0065ta;'
      ]
      for (const [module, forms] of [scripts, modules].entries()) {
        for (const [i, form] of forms.entries()) {
          for (const ext of ['.ts', '.tsx', '.d.ts']) {
            for (const [side, text] of [form + '\nawait(p);', 'await(p);\n' + form].entries()) {
              const name = `module-await-${module}-${i}-${side}`
              const root = parse(name + ext, text)
              if (ts.isExternalModule(root) !== Boolean(module)) throw Error('Module status ' + name)
              const stmt = side ? root.statements[0] : root.statements.at(-1)
              const expected = module && ext !== '.d.ts' ? ts.SyntaxKind.AwaitExpression : ts.SyntaxKind.CallExpression
              if (stmt.expression?.kind !== expected) throw Error('Await context ' + name + ext)
              example(name, text, 0, ext)
            }
          }
        }
      }
      const accepted = [
        'await\nx;', 'await /x/;', 'await!x;', 'const n = await(p);', 'if (a) await(p);',
        'const await = 1;', 'import await from "a";', 'function f(){await(p);}', '() => await(p);',
        'namespace N {await(p);}', 'enum E {a=await(p)}', 'class C { [await(p)](){} a=await(x); }',
        'a.await(p);', 'const t = {await: 1};', 'async function f(){await(p);}', 'const t = { [await(p)]: 1 };'
      ]
      const rejected = ['await();', 'break await;', 'await;', 'let x = await();', 'await + ;']
      for (const [status, rows] of [accepted, rejected].entries()) {
        for (const [i, row] of rows.entries()) {
          for (const ext of ['.ts', '.tsx']) {
            example(`await-context-${status}-${i}`, `${row}\nexport {};`, status, ext)
          }
        }
      }
      const ambiguous = [
        ['await /=x/; export {};', 0],
        ['await /a/.test(s); export {};', 0],
        ['await ++x; export {};', 0],
        ['await --x; export {};', 0],
        ['await ~x; export {};', 0],
        ['await []; export {};', 0],
        ['const y=await /x/; export {};', 0],
        ['if(p) await!x; export {};', 0],
        ['function f(){await /x/;} export {};', 1],
        ['const await=1; await /x/; export {};', 0],
        ['await /x/; import await from "m";', 0],
        ['await /x/; export {}; await();', 1],
        ['await!x; /* export {}; */', 1],
        ['await /x/; namespace N { export const x = 1; }', 1],
        ['await /=/; export {};', 1],
        ['await /x/; import.meta;', 0],
        ['await /x/;', 1],
        ['await!x;', 1]
      ]
      for (const [i, [source, status]] of ambiguous.entries()) {
        for (const ext of ['.ts', '.tsx']) example('await-operand-' + i, source, status, ext)
      }
      example('await-assertion', 'await <T>x; export {};', 0)
      example('await-jsx', 'await <A/>; export {};', 0, '.tsx')
      if (recovery) return
    }
    if (!recovery || recovery === 'await-boundary') {
      const crossing = [
        'await!x;', 'await !x;', 'await! x;', 'await /*c*/ ! x;', 'await! /*c*/ x;', 'await!x /*c*/;',
        'await!x\n', 'await!\nx;', 'await!0;', 'await!1n;', 'await!"a";', 'await!true;', 'await!false;',
        'await!this;', 'await!null;', 'await++x;', 'await --x;', 'await ~x;', 'x; await!x;',
        'await!x; x;', 'await!x; import other from "m";', 'await!x; await!y;'
      ]
      const aligned = ['await!(x);', 'await![x];', 'await /x/;', 'await(p);', 'await!await(x);',
        'await!x; await(p);', 'await!x; x; await(p);', 'await!x; await(p); x;']
      for (const ext of ['.ts', '.tsx']) {
        for (const [i, head] of crossing.entries()) {
          example('await-split-import-' + i, head + ' import await from "m";', 1, ext)
          example('await-split-export-' + i, head + ' export {};', 0, ext)
        }
        for (const [i, head] of aligned.entries()) {
          example('await-aligned-' + i, head + ' import await from "m";', 0, ext)
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'tuple-trivia') {
      for (const [i, label] of ['', 'x: ', '...x?: '].entries()) {
        example('tuple-comment-' + i, 'type T = [' + label + '/* gap */ ?infer T?];', 0)
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'doc-starts') {
      const types = [
        '/*c*/ *', '(/*c*/ ?)', '/*c*/ T!', '/*c*/ T[]!', '//c\n?T', ' \n /*a*/ /*b*/ !T', '?/*c*/ ??T', '/*c*/ (?T)',
        '(/*c*/ ?T)', 'A</*c*/ *, /*d*/ ?T>', '/*c*/ A | /*d*/ !B', 'keyof /*c*/ ?T', '`a${/*c*/ ?T}b`',
        '{x: /*c*/ *; [k: string]: /*d*/ !T}', '(x: /*c*/ *) => /*d*/ ?T', 'T extends /*c*/ !A ? /*d*/ *: /*e*/ ?B',
        'function(/*c*/ T, /*d*/ ?U): /*e*/ *', 'function(/*c*/ ...T=)', '/*c*/ function(this: /*d*/ *)',
        'function(A |\n* B)', 'function(A |\n* ?B)', 'function(A |/*\n*/ * ?B)', 'function(\n* /*c*/ [T], ?U)',
        'function(...\n* A |\n* number)', 'function((x: T) =>\n* ?)', '/*é🍐*/ ?T', '/*c*/ T', '/*c*/ T[]'
      ]
      types.forEach((type, i) => {
        for (const ext of ['.ts', '.tsx']) example('doc-start-' + i, 'let x: ' + type + ';', 0, ext)
      })
      if (recovery) return
    }
    if (!recovery || recovery === 'angle-recovery') {
      const valid = [
        'type T = C<>;', 'type T = C<T,>;', 'type T = C<<A>() => A>;', 'type T = typeof C<A>;',
        'type T = typeof import("m").C<<A>() => A>;', 'type T = import("m")<A>;',
        'type T = import("m", {with: {type: "json"}}).X<Y>;', 'type T = X.<Y>;',
        'type T = import("m").\nX<A>;', 'x<T> + y;'
      ]
      const invalid = [
        'type T = C<,>;', 'type T = C<T,,>;', 'type T = C<T Y>;', 'type T = typeof C<<A>() => A>;',
        'type T = C\n<T>;', 'type T = C<<;', 'type T = import("m").X\n<A>;', 'type T = import("m".X<A>;',
        'class X extends C<,> {}', 'f++<,>()', 'f<T+1,,>()', 'f<(,>()', 'f<,>>()', 'f<,> + x', 'f<,>!;',
        'f<,>();', 'f<T,,>();', 'new C<,>();', 'new C<T,,>();', 'f?.<,>();', 'f<,,>();', 'f<,T>();',
        'f<T,,U>();', 'f<, /* x */ >(x);', 'f<,> \n (x);', 'f<,>.x;', 'f<,>;',
        'super<,>();', 'super<,>.x;', 'super<T,,>`x`;', 'f<A<,>,,>();', 'f<,>`x`;',
        'new C<,>.x;', 'f<,>?.x;', 'f<,,T>.#x;', 'f<{x:C<,>},>();', 'class X extends C<<T>() => T,,>.Y {}',
        'f<,,,T>();', 'f<T,,U,,V>();', 'f<,T,,U> + x;', 'f<,T,,U> == x;', 'f<,T,,U>==x;',
        'f<,> import("x");', 'f<,> import.meta;', 'f<,> import<T>("x");', 'f<,>\nimport("x");',
        'π< /* 🍐 */ , T, /* π */ , V >();', 'new C<,,,T>();'
      ]
      for (const [status, rows] of [valid, invalid].entries()) {
        for (const [i, source] of rows.entries()) {
          for (const ext of ['.ts', '.tsx']) example(`angle-${status}-${i}`, source, status, ext)
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'angle-nested') {
      const invalid = [
        'f<A<,>>();', 'f<A< , > /*c*/ >();', 'f<A<,>,T>();', 'new C<A<,>>();', 'f<A<,>>.x;', 'f<A<,>>?.x;',
        'super<A<,>>();', 'f<A<,>> + x', 'f<A<,>>x;', 'f<A<,>>=x;', 'f<A<,>>>();', 'f<,>>();',
        'f<keyof ,>>();', 'f<<,>>();', 'f<A<,> B>();', 'f<A<,> /*c*/ >+x;', 'f<A<,>,>();', 'f<T,A<,>>();',
        'f<A<,> /*x*/ , B>();', 'f<   <,>>();', 'f</*x*/<,>>();', 'f<,A<,>>();', 'f<A<,>>`tmpl`;',
        'f<A<,>>;', 'f<A<,>>[x];', 'type T = A<B<,>>;', 'f<A<,> >();', 'f<A<,> >= 1;',
        'f<A<,> /*x*/ >?.();', 'f<A< ,/*a*/ > /*b*/ >();', 'f<A<,>>`a${b}`;', 'f<("a"<,>>();',
        'f<X < , >> ();', 'f<B<C,D>, A<,>>();', 'f<A<, /*x*/> >.x;', 'f<A<,> ?? >();'
      ]
      for (const ext of ['.ts', '.tsx']) {
        example('nested-control', 'f<A<T>>();', 0, ext)
        invalid.forEach((source, i) => example('nested-argument-' + i, source, 1, ext))
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'angle-nested-next') {
      for (const ext of ['.ts', '.tsx']) {
        const earlier = ['', ',', ',T,', 'T,,', 'T,,,']
        const nested = ['A<,>,', 'A<,>,B', 'A<,>,,B', 'A<,>,,', 'A<,>,B,,C',
          'A<,> /*c*/ , B', 'A<T,,X>,B', 'A<B<,>>,Y', 'A<,>,B<,>,C']
        for (const [i, head] of earlier.entries()) {
          for (const [j, value] of nested.entries()) {
            const start = 'f<' + head + value
            for (const [k, suffix] of ['>();', '>.p;', '> + y;', '>==x;', '> ==x;', ';'].entries()) {
              example(`nested-next-${i}-${j}-${k}`, start + suffix, 1, ext)
            }
          }
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'angle-nested-open') {
      const inputs = [
        'f<A<,T>>();', 'f<A<T,,>>();', 'f<A<B<,>>>();', 'f<A< B, ,> >();',
        'f<keyof A<,>>>();', 'f<keyof A<,>>();', 'f<A<B<,>>();', 'f<A<,T,U>>();',
        'f<A<,T>>>();', 'f<A<,T>> + x;', 'f<A<,T>>.x;', 'f<_<,boolean>>();',
        'f< /*λ*/ α < β < X, , T > /*h*/ > >();', 'f<A<B<C<D<,>>>>>();', 'f<A<B<C<D<,T>>>>>();', 'f<A<B<,C>>> + y;',
        'f<A<,> B>();', 'f<A<T,,>> + x;', 'f<keyof ,>>();', 'f<A<,T> >x;',
        'f<T, A<,T>>();', 'new X<A<,T>>();', 'f<A<,T,>>();', 'f<A<,,>>();',
        'f<A<,T.Y>>();', 'f<A<,U<V>>>();', 'f<(A<,>>>();', 'f<A<,T>,B>();',
        'f<A<,\\u0041>>();', 'f<A<, T >>=x;'
      ]
      for (const ext of ['.ts', '.tsx']) {
        inputs.forEach((source, i) => example('nested-open-' + i, source, 1, ext))
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'angle-nested-structured') {
      for (const ext of ['.ts', '.tsx']) {
        const types = [
          '() => T', '[T]', '{p: T}', '(p:T)=>[U]', '[T,U<V>]', '{p:()=>[X]}', '[A,[B,C]]', '({p:T})=>X',
          '{p?:T;q:U}', '[A | B]', '{a: 1}', 'T[]', '[T /*]*/]', '() => () => A', '[Y,[A,B],X<() => Y>]',
          '[...T[]]', '[T,...U[]]', '(...xs:T[])=>T', '(x:T,...xs:U[])=>R', '[...xs:T[]]',
          '{m(...xs:T[]):T}', '[(...xs:T[])=>T]', '[...T}', '(...xs:T[]]=>T',
          '[T}', '{p:T]', '() => T>', 'T=>U', '(T]'
        ]
        for (const [i, type] of types.entries()) {
          example('nested-call-' + i, 'f<A<,' + type + '>>();', 1, ext)
          example('nested-dot-' + i, 'f<A<,' + type + '>>.p;', 1, ext)
          example('nested-roll-' + i, 'f<A<,' + type + '>> + y;', 1, ext)
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'angle-nested-unclosed') {
      for (const ext of ['.ts', '.tsx']) {
        const types = [
          '[T', '{p:T', '(T', '[', '{', '[ /*π*/ T ', '{ /*π*/ p : T /*}*/ ',
          '( /*π*/ T /*)*/ ', '[keyof', '[boolean', '{p:boolean', '{α:β', '[...T', '{p?:T',
          '[T?', '(p:T', '[x?:T', '[10', '["x"', '(`x`', '[...number',
          '{default:T', '(', '{p', 'T{a:T', 'T(U', '[T}', '(T]',
          '{p:T]', '[T>', '[break', '(if', '[class'
        ]
        for (const [i, type] of types.entries()) {
          example('unclosed-call-' + i, 'f<A<,' + type + '>>();', 1, ext)
          example('unclosed-dot-' + i, 'f<A<,' + type + '>>.p;', 1, ext)
          example('unclosed-roll-' + i, 'f<A<,' + type + '>> + y;', 1, ext)
        }
      }
      if (recovery) return
    }
    if (recovery === 'await-recovery') {
      for (const ext of ['.ts', '.tsx']) {
        example('await-duplicate', 'await {}; export {};', 0, ext)
        example('await-crossing', 'await!x; import await from "m";', 1, ext)
      }
      return
    }
    if (recovery === 'contexts') {
      example('doc-variadic', 'type T = function(...\n* number): void', 0)
      example('doc-indented', 'type T = function(...\n  *string): void', 0)
      example('outer-async', 'async function f(@await() x:T) {}', 0)
      example('outer-export', 'export function f(@await() x:T) {}', 1)
      example('module-await', 'await(p); export {};', 0)
      example('nested-await', 'function f(){await(p);} export {};', 0)
      return
    }
    if (!recovery || recovery === 'constructors') {
      const constructorForms = [
        'constructor() {}', 'constructor<T>() {}', 'constructor<T>(v: T);', 'constructor() : T {}',
        '*constructor() {}', 'constructor(public x: T) {}', 'async constructor() {await;}',
        'async constructor(x = await()) {}', 'constructor<T extends X>(x: T) {}',
        'async constructor<T>() {await(x)}', 'constructor\n<T>() {}', 'private constructor<T>() {}',
        'static constructor() {}', 'get constructor() {}', 'set constructor(x) {}', '[constructor]() {}',
        '"constructor"() {}', "'constructor' /* gap */\n() {}", 'static "constructor"() {}',
        '"con\\u0073tructor"() {}', '"con\\u{0073}tructor"() {}', '"c\\x6Fnstructor"() {}',
        '"\\c\\on\\structor"() {}', '"c\\\r\nonstructor"() {}', '"constructor\\\u2029"() {}',
        '"co\\nstructor"() {}', '"constructo\\r"() {}', '"construc\\tor"() {}',
        '"constructor"?() {}', '*"constructor"() {}', '["constructor"]() {}',
        '"constructor"<T>() {}', '"constructor" = 1;', 'get "constructor"() {}'
      ]
      const malformedConstructors = [
        'constructor;', 'constructor', 'constructor: T;', 'constructor = 1;', 'constructor!;',
        'constructor?() {}', 'constructor<T>;', 'constructor?;', 'private constructor: T;',
        'constructor() x;', 'constructor<T>(', '"constructor"() x;', '"c\\x6Fnstructor"('
      ]
      for (const ext of ['.ts', '.tsx']) {
        for (const [i, head] of ['class C { ', 'x = class { ', 'class C { x; '].entries()) {
          constructorForms.forEach((v, j) => example('constructor-ok-' + i + '-' + j, head + v + ' }', 0, ext))
          malformedConstructors.forEach((v, j) => example('constructor-bad-' + i + '-' + j, head + v + ' }', 1, ext))
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'jsx-generic-recovery') {
      const lists = ['', '<>', '<T>', '<T,>', '<T, U>', '<K<X>>', '<{y:T}>', '< (X) => Y >']
      const incomplete = ['<T U>', '<T, U V>', '<T +>', '<,>', '<+>', '<T', '<T,', '<X Y']
      for (const [i, head] of ['<A', '<A.B', '<ns:b', '<x-y'].entries()) {
        const endings = ['/>;', ' x={1}/>;', '></' + head.slice(1) + '>;']
        for (const [j, args] of lists.concat(incomplete).entries()) {
          for (const [k, rest] of endings.concat(['>', '']).entries()) {
            const invalid = k >= endings.length || j >= lists.length
            if (!recovery || invalid) {
              example('jsx-generic-' + i + '-' + j + '-' + k, 'const x = ' + head + args + rest, Number(invalid), '.tsx')
            }
          }
        }
      }
      if (recovery) return
    }
    const attrErrors = ['{}', '{ x }', '{..x}', '{.x}', '{...}', '{...', '{...a', '{...a,b',
      'v={a', 'v={', 'v={b,c', 'v={...x}', 'v={.x}', 'v={a,b,}', 'v={a...b}']
    if (!recovery || recovery === 'jsx-recovery') {
      for (const [i, start] of ['<A>{', '<A>{...'].entries()) {
        for (const [j, tail] of ['', ' ', '  /*', '/*c*/', '//x', ' \n', '   /*c*/\n'].entries()) {
          example('jsx-recovery-empty-' + i + '-' + j, 'const x = ' + start + tail, 1, '.tsx')
        }
      }
      example('adjacent-after-spread', 'const a = <C x={...<C/>}/>;', 1, '.tsx')
      for (const [i, body] of attrErrors.entries()) {
        example('jsx-recovery-' + i, 'const a = <C ' + body + ' >x</C>;', 1, '.tsx')
      }
      const contexts = ['A <B/>', 'A < /A>', 'A>{x}<', 'A><B {...<C x></A>', 'A {...<B/>} <', 'A x={1} <B/>',
        'A x=<B/> <C/>', 'A.b <C/>', 'A <', 'A </A>', 'A x </A>', 'A x= </A>',
        'A>{a b}', 'A>{a b}<B/>', 'A><B></C>', '><A></B>', '>{a b}', 'A><B x={1 2}/>',
        'A x=</A>', 'A.b </A.b>', 'A>{a b}</A>', 'A><B>{a b}</B></A>']
      for (const [i, source] of contexts.entries()) {
        example('jsx-context-' + i, 'const x = <' + source + ';', 1, '.tsx')
      }
      if (recovery) return
    }
    const braceTails = ['`;', ' "unterminated', ' "\\u"', ' 01', ' @', ' /*', ';', '', '  ', ' \n ',
      ' /*ok*/', ' \n"unterminated', ' \\?', ' +', ' ]', ' )', ' ;', ' \u0001']
    if (!recovery || recovery === 'template-types') {
      const valid = [
        'type T = `plain`;',
        'type Q<T> = `${T extends true ? 1 : 0}`;',
        'type Q<T> = T extends `${T extends true ? 1 : 0}` ? 1 : 0;',
        'type Q<T> = T extends `${T extends infer K ? K : 0}` ? 1 : 0;',
        'type Q<T> = `${T}a${T extends 2 ? 1 : 0}`;',
        'type T = `a${X}b${Y}c${Z}`;',
        'type T = `🐦${/*α*/ K}β${`b${V}`}`;',
        'type T = `a${X}b${Y}c${Z}d`;',
        'type T = `${T extends infer K extends string ? K : never}`;'
      ]
      const invalid = [
        'type T = `${}`;',
        'type T = `a${X`;',
        'type T = `a${X}b${}`;',
        'type T = `a${X}b${(Y) Z}`;',
        'type T = `a${X}b${Y}',
        'type T = `\\xZ${X}`;',
        'type T = `a${X}\\xZ`;',
        'type T = `a${X}b${Y}c${Z`;',
        'type T = `a${X}b${Y}c${Z abc`;'
      ]
      for (const [status, sources] of [valid, invalid].entries()) {
        for (const [i, source] of sources.entries()) {
          for (const ext of ['.ts', '.tsx']) example(`template-type-${status}-${i}`, source, status, ext)
        }
      }
      if (recovery) return
    }
    if (!recovery || recovery === 'template-recovery') {
      const escapes = ['`\\8', '`${x}\\8', 'π`\\8', 'π`${x}\\8']
      for (const [i, prefix] of escapes.entries()) {
        for (const ext of ['.ts', '.tsx']) {
          example('template-open-escape-' + i, prefix, 1, ext)
          example('template-closed-escape-' + i, prefix + '`', Number(i < 2), ext)
        }
      }
      for (const [i, ending] of [';', '/*'].entries()) {
        for (const ext of ['.ts', '.tsx']) example('template-brace-priority-' + i, '`${x  ' + ending, 1, ext)
      }
      for (const [i, tail] of braceTails.entries()) {
        example('tag-recovery-' + i, 'tag`${T' + tail, 1)
      }
      const operands = ['tag`a` b;', 'tag`${1}` b;', 'tag`${a b}`;', 'tag`${a, b c}`;', 'tag`${T b', 'tag`${T 1',
        'a.b`${T b', 'f()`${T b', 'new T`${T b', 'tag`${`', 'tag`${}`;', 'x = tag`a` b;', 'f(tag`${a b}`);',
        'x y;', 'type y;', 'interface y;', 'async y;', '(a) b;', 'a.b c;']
      for (const [i, operand] of operands.entries()) {
        for (const [j, prefix] of ['', 'throw ', 'if (1) ', 'function f() { return '].entries()) {
          for (const ext of ['.ts', '.tsx']) example('tag-operand-' + i + '-' + j, prefix + operand, 1, ext)
        }
      }
      for (const [i, source] of ['throw declare y;', 'throw declare\ny;', 'throw declare;', 'throw x', 'throw tag`a`\nb;',
        'tag`a`\nb;'].entries()) {
        for (const ext of ['.ts', '.tsx']) example('tag-accepted-' + i, source, 0, ext)
      }
      if (recovery) return
    }
    const unaryTags = ['<A/>', '<></>', '<A/> < b', '<A/> ** x', '<1/>', '<1', '<+/>', '<;', '<', '</>', '<A/><B/>']
    for (const [i, op] of ['+', '-', '!', '~', 'delete ', 'typeof ', 'void ', 'await '].entries()) {
      const prefix = i === 7 ? 'async function f() { x = ' : 'x = '
      const suffix = i === 7 ? '; }' : ';'
      unaryTags.forEach((v, j) => example('unary-tag-' + i + '-' + j, prefix + op + v + suffix, Number(j >= 3), '.tsx'))
    }
    for (const [i, op] of ['', '++', '--', '(', '++(', '+('].entries()) {
      const end = op.endsWith('(') ? ');' : ';'
      example('unary-tag-control-' + i, 'x = ' + op + '<1/>' + end, 1, '.tsx')
    }
    const attrRoots = ['<B/>', '<F.K/>', '<></>', '<C a="v"></C>', '<Tags<T>/>']
    const attrNeighbors = ['<C/>', ' <C/>', '/*c*/<C/>', '\n<C/>', ' <C></C>', ' <></>', ' < b', ' < 2',
      ' </*c*/ b', '<C></D>', '<Z>']
    for (const [i, v] of attrRoots.entries()) {
      const first = 'const x = <A x=' + v
      attrNeighbors.forEach((next, j) => example('attr-adjacent-' + i + '-' + j, first + next + '/>;', 1, '.tsx'))
      example('attr-single-' + i, first + '/>;', 0, '.tsx')
      example('attr-pair-' + i, first + ' b=<Z/> />;', 0, '.tsx')
      example('attr-kids-' + i, first + '><X/><Y/></A>;', 0, '.tsx')
    }
    const roots = ['<A/>', '<A></A>', '<><C/></>', '<A<T> b="c"/>', '<Ns.F>{x}</Ns.F>']
    const neighbors = ['<B/>', ' <B></B>', '\n<B/>', '/*c*/<><C/></>', '<B></C>', '<B/><C>',
      '<B/>/*', ' < 1', ' < b', ' </*c*/ b', ' <T,>(arg: T) => arg']
    for (const [i, left] of roots.entries()) {
      neighbors.forEach((v, j) => example('adjacent-' + i + '-' + j, 'x = ' + left + v + ';', 1, '.tsx'))
      for (const [j, op] of ['<=', '<<', '>', '>=', '&&', '??'].entries()) {
        example('jsx-infix-' + i + '-' + j, 'x = ' + left + ' ' + op + ' b;', 0, '.tsx')
      }
    }
    const rootContexts = ['x = (<A/>) < b;', 'x = !<A/> < b;', 'void <A/> < b;', 'x = <A><B/><C/></A>;',
      'x = <><A/><B/></>;', 'x = [<A/>, <B/>];', 'x = <A/>; <B/>;', 'x = y ? <A/> : <B/>;']
    const badContexts = ['x = <A/></B>;', 'f(<A/><B/>);', 'x = [<A/><B/>];', 'x = <C>{<A/><B/>}</C>;',
      'x = <C v={<A/><B/>}/>;', 'x = <A/> <//x\n B>;', 'x = y + <A/><B/>;', 'x = <A/> < 2 && b;']
    rootContexts.forEach((v, j) => example('root-context-' + j, v, 0, '.tsx'))
    badContexts.forEach((v, j) => example('bad-root-context-' + j, v, 1, '.tsx'))
    const commaAngles = ['<,>>', '<,> >', '<,> > text', '<,> /*gap*/ >', '<,> >{x}', '<,>>>',
      '<T,,>>', '<,,>>', '<,T>>', '<, string>>', '<, /*c*/ T> >', '<,> //c\n>',
      '<,>/>;', '<,>;', '<,>', '<,>></A>', '<,T>', '<,T>/>', '<,,>/>', '<,T>></A>']
    commaAngles.forEach((v, j) => example('comma-angle-' + j, 'const x = <A' + v, 1, '.tsx'))
    const lessSlash = ['x = a</b/;', 'x = a</b/.source;', 'const a = b</c/g;', 'x = a<// comment\nb;',
      'x = a </b/;', 'x = a</x/.test(b);', 'x = a</[a-z]/;', 'a</b/;', 'f(a</b/);', 'let x = (a</b/);']
    const comparison = ['x = a</*c*/ b;', 'x = a< /b/;', 'x = a<\n/b/.x;', 'x = a < /b/;']
    for (const ext of ['.ts', '.tsx']) {
      lessSlash.forEach((v, j) => example('less-slash-' + j, v, Number(ext === '.tsx'), ext))
      comparison.forEach((v, j) => example('less-than-' + j, v, 0, ext))
    }
    const closeSlash = ['x = a</foo/>;', 'x = a</foo>;', 'x = a</;', 'const x = <C>{a</b/}</C>;',
      'const x = <C v={a</b/}/>;', 'const x = <C>{foo</C>;', 'const x = <C v={foo</C></C>;']
    closeSlash.forEach((v, j) => example('closing-slash-' + j, v, 1, '.tsx'))
    example('less-jsx-space', 'const x = <C>{a< /b/}</C>;', 0, '.tsx')
    example('less-jsx-comment', 'const x = <C>{a</*x*/b}</C>;', 0, '.tsx')
    const privateBase = ['a', '(a?.b)', 'a.b', 'a.#f', 'a!.b', 'a[b?.c]', 'f(a?.b)',
      'f(a?.b, x)', '(a?.b)?.c!`x`', 'a?.b!`x`', 'a?.b!!`x`',
      'new C(a?.b)', 'tag`${a?.b}`', '(a?.b!)()', 'a().b!()', '(a?.b).c',
      'a<B<C>>()', 'a.#p.#q', 'a?.b!<T>`x`', 'a?.b!`x`.c', 'a.#p!']
    const privateChain = ['a?.b', 'a?.[k]', 'a?.()', 'a?.b.c', 'a?.b().c', 'a?.b[k]',
      'a?.b!', 'a?.b!!', 'a?.b!()', 'a?.b![k]', 'a?.b!.c', 'a?.<T>()', 'a?.b<T>()',
      'a?.b!(f(x))', 'a?.b`x`', 'a?.`x`', 'a?.b<T>`x`', 'a?.b`${f()}`',
      'f(x)?.[k].b', 'a?.b![k]`x`', 'a?.b!?.`x`', 'a?.b[a?.c]', 'a.#p?.q',
      'a?.b()!<T>()', 'a?.b!.x.y!.z!', 'a?.b!?.c', '(a?.b)?.c']
    for (const ext of ['.ts', '.tsx']) {
      privateBase.forEach((v, j) => example('base-private-' + j, 'x = ' + v + '.#x;', 0, ext))
      privateChain.forEach((v, j) => example('chain-private-' + j, 'x = ' + v + '.#x;', 1, ext))
      const names = [' /* gap */ #x;', '\n#x;', '#;', '  #;', '\n#x y;', ' #x!', '\n#x as any;']
      names.forEach((v, j) => example('ending-private-' + j, 'x = a?.b.' + v, 1, ext))
    }
    const dotMissing = ['a.\nlet y;', 'a.\nfoo as any;', 'a.\nfoo in obj;', 'a.\nlet /* hi */ y;',
      'a.\nfoo#bar;', 'a?.\n#x y;', 'a?.b.\n#x in obj;', 'a?.\n# y;', 'a?.\n#;', 'a?.#;',
      'a<T>?.\n#x y;', 'new A<T>?.\n#x y;', 'a?.\n#x\ny;', 'a.\rlet y;',
      'a./*\n*/let y;', 'a.\u2028let y;', 'a?.\r\nfoo instanceof C;', 'a.\n#x as any;',
      'a.\nif as any;', 'a?. // c\nfoo as any;', 'a. /*', 'a. \n', 'a?. /*', 'a?. \n']
    const dotPresent = ['a.\nlet /*\n*/ y;', 'a.\nfoo(1);', 'a.\n#x;', 'a?.\n[foo] as any;',
      'a?.\n<T>() as any;', 'a.foo as any;', 'a?. foo as any;', 'new.\ntarget as any;',
      'import.\nmeta as any;', 'a.\nfoo\nbar;', 'a.\nfoo // c\nbar;', 'a.\nfoo + bar;']
    for (const ext of ['.ts', '.tsx']) {
      dotMissing.forEach((v, j) => example('dot-missing-' + j, 'x = ' + v, 1, ext))
      dotPresent.forEach((v, j) => example('dot-present-' + j, 'x = ' + v, 0, ext))
    }
    const privateTrivia = ['', ' ', '\n', '\r\n', '/* gap */', ' // gap\n', '/*\n*/ ', '\u2028', '\u00a0']
    for (const ext of ['.ts', '.tsx']) {
      privateTrivia.forEach((gap, j) => {
        example('optional-private-' + j, 'x = a?.' + gap + '#x;', 1, ext)
        example('optional-hash-' + j, 'x = a?.' + gap + '#;', 1, ext)
        example('optional-normal-' + j, 'x = a?.' + gap + 'name;', 0, ext)
        example('ordinary-private-' + j, 'x = a.' + gap + '#x;', 0, ext)
      })
    }
    const superCalls = ['new super<T>();', 'super[0]<T>();', 'super.x<T>();', 'super();',
      'super.x;', 'super[key];', 'new super();', 'new super<T, U>(a);']
    const badSuper = ['super<T>();', 'super<1;', 'super < T > 1;', 'super<T>+y;',
      'super < 1 > (x);', 'super /*x*/ <T>()', 'super<1>();', 'super << 1;',
      'super<<T>()=>U>();', 'super < T >;', 'super<T>.x;', 'super<T>`x`;',
      'super<T>?.();', 'super<1> x;', 'super < 1 > y;', 'super<T,>();', 'super<T,U>(a);',
      'super?.();', 'super<', 'super <T> @', 'super<{}', 'super <T> /*x*/ @',
      'super < T >> 1;', 'super<T>(x', 'super\n<T>()', 'super /*x*/ <1;']
    for (const ext of ['.ts', '.tsx']) {
      superCalls.forEach((v, j) => example('super-ok-' + j, 'x = ' + v, 0, ext))
      badSuper.forEach((v, j) => example('super-bad-' + j, 'x = ' + v, 1, ext))
    }
    example('operators', rows.join('\n'), 0)
    const kinds = ts.SyntaxKind
    for (let k = kinds.FirstKeyword; k <= kinds.LastKeyword; k++) {
      const literal = [kinds.TrueKeyword, kinds.FalseKeyword, kinds.NullKeyword, kinds.ThisKeyword]
      const rejected = (k <= kinds.LastReservedWord && !literal.includes(k)) ||
        k === kinds.AsKeyword || k === kinds.SatisfiesKeyword
      example('instantiation-keyword-' + k, 'f<T> ' + ts.tokenToString(k) + ';', Number(rejected))
    }
    const accepted = [
      '=x;', ' = x;', ' ==x;', ' ===x;', '/*c*/==x;', '!=x;', '!==x;', '/=x/;', '\n/= x;',
      ' import("x");', ' import.meta;', ' import<B>("x");', ' typeof x;', ' class {};', ' in b;',
      ' as U;', ' ++x;', ' [x];', ' << x;', ' + x;', ' v;', '\n+x;', '();', '`x`;', '`x${v}`;'
    ]
    const rejected = ['==x;', '===x;', '=>x;', '/=x;', ' if(x) y;', ' import x from "x";']
    accepted.forEach((suffix, i) => example('instantiation-pass-' + i, 'f<T>' + suffix, 0))
    rejected.forEach((suffix, i) => example('instantiation-fail-' + i, 'f<T>' + suffix, 1))
    const types = [
      'T', 'T,', 'T, U', 'T, -1', '((1))', '((-3n))', '(const)', '(x:T)=>U',
      '() => string', '<T>(x:T)=>T', 'readonly T[]', 'typeof f', 'T | U', '!!T', 'function'
    ]
    const invalid = ['const', '??', 'T, const', 'T, ??', '((??))', '(-x)', '((,', '-x', 'class']
    for (const [status, cases] of [types, invalid].entries()) {
      cases.forEach((type, i) => {
        example('arguments-type-' + status + '-' + i, 'type A = B<' + type + '>;', status)
        example('arguments-call-' + status + '-' + i, 'const f = b<' + type + '>();', status)
      })
    }
    for (const [mode, base] of ['const o = { ', 'class C { ', 'interface I { ', 'type I = { '].entries()) {
      for (const [word, args] of [['get', '()'], ['set', '(v: T)']]) {
        const key = 'accessor-' + mode + '-' + word + '-'
        const head = word + ' x'
        const variants = [
          [head + ';', 1], [head + ': T;', 1], [head + '?' + args, 1], [head + '!' + args, 1],
          [head + args, 0], [head + '<T>' + args + ': T', 0], [head + args + ' {}', 0],
          [head + args + ' {},', Number(mode !== 0)], [head + args + ',', Number(mode < 2)],
          [word + ' [k]' + args + ': T', 0], [word + ' "x"' + args + ' {}', 0],
          [word + ' 0' + args, 0], [word + '\nx' + args, 0], [word + ' [k]: T', 1],
          [word + '()' + (mode < 2 ? ' {}' : ''), 0]
        ]
        if (mode < 2) {
          variants.push(['*' + head + args + ' {}', 1])
          variants.push(['async ' + head + args + ' { await; }', 0])
        }
        variants.forEach(([member, bad], i) => example(key + i, base + member + ' }', bad))
      }
    }
    const generators = ['*constructor() {}', '*get() {}', '*set() {}', '*x?() {}', '*x;', '*x: T;', '*[k];']
    generators.forEach((head, i) => example('generator-class-' + i, 'class C { ' + head + ' }', Number(i >= 4)))
    const methodPrefixes = [
      '', 'public ', 'static ', 'async ', 'public async ', 'async readonly ', 'static async ',
      'protected async ', 'private static async ', 'override async ', 'async async ', 'abstract async '
    ]
    methodPrefixes.forEach((prefix, i) => {
      const bad = Number(prefix.includes('async '))
      for (const [j, method] of ['m()', '*gen()', '[key]()', 'm<T>()', 'async()', 'get x()', 'set x(v)'].entries()) {
        const head = 'const o = { ' + prefix + method
        example('method-flags-' + i + '-' + j, head + ' { await; } };', j < 5 ? bad : 0)
        example('method-operand-' + i + '-' + j, head + ' { await(x); } };', 0)
      }
    })
    const genericPrefixes = ['type X<', 'type X<T, ']
    genericPrefixes.forEach((head, mode) => {
      for (let k = kinds.FirstKeyword; k <= kinds.LastKeyword; k++) {
        example('type-parameter-word-' + mode + '-' + k, head + ts.tokenToString(k) + '> = T;',
          Number(k <= kinds.LastReservedWord))
      }
      const accepted = [
        '', 'U,', 'U,V', 'const U', 'in out U', 'out in U', 'readonly U', 'private readonly U',
        'async U', 'abstract U', 'override U', 'static\nU', 'const const U', 'declare U', 'accessor U',
        'in /* hi */ U', 'public async U', 'out out U', 'U = A', 'U extends A', 'in U extends A = B'
      ]
      const rejected = [
        '#x', '0', '"x"', '...', '(', '{', 'const\nU', 'in\nU', 'out\nU', 'const class', 'const #x',
        'const 0', 'readonly extends U', 'static static U', 'const enum U', 'export U', 'default U',
        '...U', 'const this', '@d U', 'U in V', 'this U', 'export default class C'
      ]
      for (const [bad, list] of [accepted, rejected].entries()) {
        list.forEach((x, i) => example('type-parameter-start-' + mode + '-' + bad + '-' + i, head + x + '> = T;', bad))
      }
      example('type-parameter-eof-' + mode, head.trimEnd(), 1)
      for (const [prefix, word] of [['async function f()', 'await'], ['function* f()', 'yield']]) {
        for (const [i, mod] of ['', 'const ', 'out ', 'readonly '].entries()) {
          example('type-parameter-active-' + mode + '-' + word + '-' + i,
            prefix + '{ ' + head + mod + word + '> = T; }', 1)
        }
      }
    })
    const typeConstraints = [
      ['+1', '-x', '~v', '++x', '--x', '++x ** 2', '++a ** b ** c', '/r/', '/=/', 'class {}',
        '#x', 'delete x', 'super.x', '(+x)', '+<U>x', '++a[i]', '(class {})', '+f()', '-1', '-1n',
        '!x', '?', '*', '<U>()=>U', '(x: T)=>U', 'keyof U', 'typeof x', 'T[]', 'A & B', 'U extends V ? A : B'],
      ['', '+', '-', '~', '++', 'delete', 'super', '??', '<U>x', '<<', '<= X', '(x+y)', '+x ** 2',
        '++x **', '= U', ', U', '/']
    ]
    for (const [bad, list] of typeConstraints.entries()) {
      for (const [i, bound] of list.entries()) {
        for (const [j, value] of ['', ' = G<U>'].entries()) {
          example('constraint-' + bad + '-' + i + '-' + j, 'type X<T extends ' + bound + value + '> = T;', bad)
        }
      }
    }
    example('constraint-eof', 'type X<T extends', 1)
    example('constraint-no-gap', 'type X<T extends +1>=T;', 0)
    example('constraint-bad-default', 'type X<T extends +1 = +2> = T;', 1)
    example('constraint-default-only', 'type X<T = +1> = T;', 1)
    example('constraint-later', 'function f<T, U extends +1 = A<B>, V extends --x = C>() {}', 0)
    example('constraint-await', 'async function f(){ type X<T extends await> = T; }', 1)
    example('constraint-await-value', 'async function f(){ type X<T extends await x> = T; }', 0)
    example('constraint-yield', 'function* f(){ type X<T extends yield> = T; }', 1)
    example('constraint-yield-value', 'function* f(){ type X<T extends yield x> = T; }', 1)
    const decoratedClasses = [
      ['@d class C {}', '@a @b class {}', '@d(1) class C {}', '@a.b class {}',
        '@1 class {}', '@d abstract class {}', '@d export @b class {}', '@@d class {} class {}',
        '@d() class<T> {}', '@(d[0]) class {}', '@d?.[0] class {}', '@d(x[0]) class {}',
        '@d class C { m(x:T) {} }', '@d class extends A {}',
        '@d class { [await(p)]() {} }', '@d export class { [await(p)]() {} }',
        '@d class extends B(await(p)) {}', '@d export class extends B(await(p)) {}'],
      ['@', '@   ', '@@', '@d', '@d   f', '@d  function f() {}', '@d async function f() {}',
        '@d abstract', '@@d class {}', '@d class C', '@class', '@d(1) x', '@d + 1']
    ]
    for (const [bad, list] of decoratedClasses.entries()) {
      list.forEach((value, i) => {
        example('class-expression-' + bad + '-' + i, 'x = ' + value + ';', bad)
        example('class-constraint-' + bad + '-' + i, 'type X<T extends ' + value + '> = T;', bad)
        example('class-constraint-default-' + bad + '-' + i, 'type X<T extends ' + value + ' = G<U>> = T;', bad)
      })
    }
    const decoratorChains = [
      '@d', '@d()', '@d.x', '@d?.x', '@d?.[0]', '@a @b', '@(d[0])', '@d(a[0])',
      '@d!', '@d<T>()', '@d`a`', '@d?.()'
    ]
    decoratorChains.forEach((decorator, i) => {
      for (const [j, key] of ['[0]', ' [k]', '\n[key()]'].entries()) {
        const name = 'decorator-index-' + i + '-' + j
        example(name + '-method', 'class C { ' + decorator + key + '() {} }', 0)
        example(name + '-field', 'class C { ' + decorator + key + ': T; }', 0)
        example(name + '-class', 'x = ' + decorator + key + ' class {};', 1)
      }
    })
    const decoratorConstructors = [
      'new A', 'new A()', 'new A.B', 'new A.B()', 'new new A', 'new (A[k])', 'new A(v[0])',
      'new A<T>()', 'new (f())', 'new (A?.[0])', 'new new A()'
    ]
    decoratorConstructors.forEach((value, i) => {
      const name = 'decorator-constructor-' + i
      example(name + '-method', 'class C { @' + value + '[k]() {} }', 0)
      example(name + '-field', 'class C { @' + value + ' [k]: T; }', 0)
      example(name + '-class', 'x = @' + value + ' class {};', 0)
      example(name + '-index', 'x = @' + value + '[k] class {};', 1)
      example(name + '-ordinary', 'x = ' + value + '[k];', 0)
    })
    const bases = [
      '', 'A', 'A,', 'A, B', 'A, B,', 'A, extends B', 'implements', 'implements.foo',
      'A, implements.x', 'A implements B', 'A, implements B', 'implements extends A',
      'extends A', '{}', '{x: 1}', 'A, {x: 1}', '{}, {}', '{} implements A',
      'implements {}', 'implements import("a")', 'import("m")', 'import.meta',
      '0', '1n', '"m"', '`t`', '`x${x}`', 'null', 'true', 'false', 'this', 'super.x',
      'new Foo()', 'class {}', 'function() {}', '[]', '(A)', '/re/', '/=x/', 'await', 'yield',
      'implements `x`', 'implements (A)', 'implements /=x/', 'implements /x/'
    ]
    const badBases = [
      ',', ', B', 'A,, B', 'A B', 'A }', '}', 'A, }', '#x', 'A, #x', '@d', '+x', '<T>x',
      'import', 'import X', 'A implements.x', 'implements<T>', 'implements import X',
      'implements #x', 'implements +x', 'implements ()', 'implements ~x', 'implements @d', 'implements in a'
    ]
    for (const [i, head] of ['class C extends ', 'class C implements ', 'interface I extends '].entries()) {
      const prefix = 'heritage-' + i + '-'
      bases.forEach((value, j) => example(prefix + 'base-' + j, head + value + ' {}', 0))
      badBases.forEach((value, j) => example(prefix + 'invalid-' + j, head + value + ' {}', 1))
      for (const [j, end] of ['', 'A', 'A,', 'A, {x() {}}', 'implements', 'extends A'].entries()) {
        example(prefix + 'incomplete-' + j, head + end, 1)
      }
    }
    example('heritage-no-yield', 'function* f(){ class C extends yield {} }', 1)
    example('heritage-no-await', 'async function f(){ class C extends await {} }', 1)
    const genericBases = [
      'A<T>', 'A<T>\n', 'A<T>/*n*/', 'A<T>(x).B<U>', 'A<T>(x).B', 'A<T>\n[x]',
      'A<T>?.[x]', 'A<T>?.(x)', 'A < <T>()=>U>', 'A<<T>()=>U>\n', 'A?.<T>(x)',
      'A<>', 'A<T,>', 'A<B<C>>', '(A<T>).x',
      'new A<T>', 'new A<T>\n', 'new A<T>,', 'A<T>, B<T>', 'A<T> implements B',
      'A<T> extends B', 'A<T>\nimplements B', 'A<T>\n, B<U>', 'A<{}>', 'A<T>`x`'
    ]
    const badGenericBases = [
      'A<T>.B', 'A<T>?.x', 'A<T>[x]', 'A<T>!', 'A<<T>()=>U>', 'A?.<T>', 'A?.<T>\n',
      'A<,>', 'A<+>', 'A<T U>', 'A<T>;', 'A<T>\n!', 'A<T>\n!()', 'A<T> 1', 'A<T> new T', 'A<T>this',
      'A<T> class {}', 'A<T>, B.', 'A<T>?.x()', 'A<T>.<U>', 'A<T>?.', 'A<T>.#x',
      'A<T>\n.B', 'A<T>.B<U>', 'A<T><U>', 'A?.<T>.x', 'new A<T>.x', 'new A<T>?.x'
    ]
    for (const [i, head] of ['class C extends ', 'class C implements ', 'interface I extends '].entries()) {
      const prefix = 'generic-base-' + i + '-'
      genericBases.forEach((value, j) => example(prefix + 'base-' + j, head + value + ' {}', 0))
      badGenericBases.forEach((value, j) => example(prefix + 'invalid-' + j, head + value + ' {}', 1))
      example(prefix + 'no-body', head + 'A<T>', 1)
    }
    const rejectedMembers = [
      '(', '<T>', '...x', '!', '++x', '=', '\u003f', '=>', ',', '.', '...', '{',
      '+x', '-x', '/re/', '/=x/', '&&', '|', 'if x', 'let x', 'class foo', 'in @d x;',
      'export @a x;', 'default @a x;', 'abstract if x', 'async class x;', 'const @d static x;'
    ]
    const acceptedMembers = [
      ';', 'x', '#x', '0', '1n', '"m"', '[x]', 'if() {}', 'var\nx', 'if: T', 'if!', 'if?',
      'if=1', 'if<T>() {}', 'if;', 'if\n[x]() {}', 'get', 'set', 'get x() {}', 'set x(v) {}',
      '*g() {}', 'static {}', 'async *g() {}', '@a m() {}', 'public x;', 'accessor x;', 'readonly x;',
      'protected x;', 'override m() {}', 'private x;', 'static\nm() {}'
    ]
    for (const [i, head] of ['class C { ', 'x = class { ', 'class C { foo; '].entries()) {
      rejectedMembers.forEach((v, j) => example('class-start-invalid-' + i + '-' + j, head + v + ' }', 1))
      acceptedMembers.forEach((v, j) => example('class-start-valid-' + i + '-' + j, head + v + ' }', 0))
    }
    const classPrefixes = [
      '', 'const ', 'static ', 'const static ', 'public const ', 'const readonly ', 'async const ',
      'public static ', '@d const ', '@d public const ', '@a export @b const ', 'declare const ',
      'const const ', '@a @b const ', 'const\n', 'static\n', 'static\nconst ', 'const/**/'
    ]
    classPrefixes.forEach((prefix, i) => {
      for (const [j, value] of ['m() {}', 'x: T;', 'get x() {}', '[k]() {}', 'static {}'].entries()) {
        example('class-prefix-' + i + '-' + j, 'class C { ' + prefix + value + ' }', 0)
      }
    })
    const unusualMembers = [
      'const *gen(){}', 'const\nenum(){}', 'static static\nx;', 'static\n{}', 'static static {}',
      'public\n@a x;', '@a export @b x;', 'const const static {}', 'get const() {}', 'set const(x) {}',
      'const: T;', 'const() {}', 'static() {}'
    ]
    unusualMembers.forEach((v, i) => example('class-modifier-' + i, 'class C { ' + v + ' }', 0))
    const missingMembers = ['@a ;', '@a', 'public ...x', '@a export @b export @c x;', 'public {', '@a  ;']
    missingMembers.forEach((v, i) => example('class-modifier-error-' + i, 'class C { ' + v + ' }', 1))
    const fieldContexts = [
      ['class C { ', ' }'], ['async function f(){ class C { ', ' } }'],
      ['function* f(){ class C { ', ' } }'], ['async function* f(){ class C { ', ' } }'],
      ['for (let C = class { ', ' }; ; ) {}']
    ]
    const fields = [
      'x = await;', 'x = yield(x);', 'x = await(x);', 'x = a in b;', 'x: T = a in b;',
      'x = await(x); [await(x)](){}', 'x = yield(x); [yield(x)](){}', 'x\n?: T;', 'x!: T;',
      'x?: T;', 'x\n@d y;', 'x = 0\ny = 1', 'x!;', 'x: T\nfoo;', 'x\n= 2;', 'x = { y: a in b };'
    ]
    const badFields = [
      'x?!: T;', 'x\n!: T;', 'x!() {}', 'x: T\n()', 'x: T foo;', 'x: T = 1 y;', 'x y',
      'x @a y;', 'x: T @a y;', 'public @a x;', 'x! @a y;', '#x y;', 'x = 1 y;',
      'x: T?!', 'x = ;', 'x: ;', 'x?: T z;', '[x] y;', 'x = 2 @d y;', 'x? @d y;'
    ]
    fieldContexts.forEach(([head, tail], i) => {
      fields.forEach((v, j) => example('field-' + i + '-' + j, head + v + tail, 0))
      badFields.forEach((v, j) => example('field-error-' + i + '-' + j, head + v + tail, 1))
    })
    for (const [i, head] of ['function', 'async function', 'function*', 'async function*'].entries()) {
      const prefix = head + ' f(){ class C { static { '
      const after = ' [await(x)](){} [yield(x)](){} } }'
      for (const [j, body] of ['await(x);', 'yield(x);', 'await x;', 'yield;', ''].entries()) {
        example('static-block-' + i + '-' + j, prefix + body + ' }' + after, 0)
      }
      example('static-block-error-' + i, prefix + 'await; }' + after, 1)
    }
    for (const [i, head] of ['class ', 'const C = class ', 'export default class '].entries()) {
      for (let k = kinds.FirstKeyword; k <= kinds.LastKeyword; k++) {
        const reserved = k <= kinds.LastReservedWord && k !== kinds.ExtendsKeyword
        example('class-name-' + i + '-' + k, head + ts.tokenToString(k) + ' {}', Number(reserved))
      }
      const named = [
        'implements<T>', 'implements A', 'implements extends A', 'implements /*a*/ I<T>',
        'implements\n', 'implements implements I', 'implements<T> extends A<T>', '<T>', 'await<T>'
      ]
      named.forEach((v, j) => example('class-implements-' + i + '-' + j, head + v + ' {}', 0))
      const bad = ['implements [X]', 'implements (X)', 'true<T>', 'return', 'class', 'new<T>']
      bad.forEach((v, j) => example('class-bad-name-' + i + '-' + j, head + v + ' {}', 1))
    }
    for (const [i, head] of ['class ', 'export class ', 'export default class ', 'export abstract class '].entries()) {
      const both = [
        'C { [await(x)](){} }', 'C extends (await(x)) {}', 'C { x = await(); }', 'C { m(){ await(); } }',
        'C { static {} [await(x)](){} }', 'C<T = await> {}', 'C {} function f(){ class D { @await m(){} } }'
      ]
      both.forEach((v, j) => example('class-await-' + i + '-' + j, head + v, 0))
      const plain = ['C { @await f(){} }', 'C { [await](): R; }', 'C { [await()](){} }']
      plain.forEach((v, j) => example('class-export-' + i + '-' + j, head + v, Number(i !== 0)))
    }
    example('class-await-outer', 'async function f(){ class await {} await(x); }', 0)
    example('class-yield-outer', 'function* f(){ class yield {} yield(x); }', 0)
    example('class-export-restore', 'function f(){ export class C {} class D { @await m(){} } }', 0)
    for (const [i, head] of ['enum ', 'const enum ', 'export enum ', 'declare enum '].entries()) {
      for (let k = kinds.FirstKeyword; k <= kinds.LastKeyword; k++) {
        const word = ts.tokenToString(k)
        example('enum-name-' + i + '-' + k, head + word + ' {}', Number(k <= kinds.LastReservedWord))
      }
      const valid = ['', 'X', 'A, B,', '#id, 1, 2n, "name", if', 'X = foo(), Y = a in b',
        '[x, y] = 1, [f(z)] = g(t),', 'await = await, yield = yield', 'true, default, return']
      const bad = [',', 'A,, B', ';', 'A;', 'A B', 'A\nB', 'X = 1 Y', 'X = a;', 'X = ,',
        'A, @d x', '...', 'A, *x', '[]', '[x,]', '[foo', 'A: T', 'A, ?']
      valid.forEach((v, j) => example('enum-members-' + i + '-' + j, head + 'E {' + v + '}', 0))
      bad.forEach((v, j) => example('enum-member-error-' + i + '-' + j, head + 'E {' + v + '}', 1))
      const incomplete = ['#p {}', '1 {}', 'E', 'E {', 'E {A', 'E {A,', 'E {A=1,']
      incomplete.forEach((v, j) => example('enum-end-' + i + '-' + j, head + v, 1))
    }
    for (const [i, fn] of ['function', 'async function', 'function*', 'async function*'].entries()) {
      const prefix = fn + ' f(){ enum '
      for (const [j, word] of ['await', 'yield'].entries()) {
        const active = j === 0 ? fn.startsWith('async') : fn.endsWith('*')
        example('enum-bound-' + i + '-' + j, prefix + word + ' {} }', Number(active))
        const members = 'E { A = ' + word + ', B = ' + word + '(x), [' + word + '] = 2 } '
        example('enum-context-' + i + '-' + j, prefix + members + word + '(y); }', 0)
      }
    }
    for (const [i, head] of ['new.', 'import.', 'x = new.', 'x = import.'].entries()) {
      for (let k = kinds.FirstKeyword; k <= kinds.LastKeyword; k++) {
        example('meta-word-' + i + '-' + k, head + ts.tokenToString(k) + ';', 0)
      }
      const names = ['#p', ' #private', '#x.y', '#f()', ' /*a*/ #y', ' #π', 'target', 'meta', 'defer("a")']
      names.forEach((v, j) => example('meta-name-' + i + '-' + j, head + v + ';', 0))
      const missing = ['', '  ', ' /* name */', '\n', '   // done\n', ';', ' "a"', ' 1', ' [x]', '(']
      missing.forEach((v, j) => example('meta-missing-' + i + '-' + j, head + v, 1))
    }
    example('private-after-meta', 'x = import.meta.#p; y = new.target.#p;', 0)
    for (const [i, head] of [
      'module ', 'namespace ', 'declare module ', 'declare namespace ', 'export module ', 'export namespace '
    ].entries()) {
      const blocks = ['A {}', 'A.B {}', 'A.default {}', 'A.\nC {}', 'A.#private {}', 'A.B.C {}',
        'A { const x = f(); }', 'A { namespace B { { f(); } } }', 'A { class C {} }', 'A { } ;']
      const bad = ['A;', 'A', 'A.B;', 'A.B', 'A.B.C;', 'A."x" {}', 'A.{}', 'A.   ', 'A..Z {}',
        'A. ;', 'A {', 'A { f( }', 'A { { x }', 'A { try {} }', 'A { class if {} }', 'A { default: }']
      blocks.forEach((v, j) => example('module-block-' + i + '-' + j, head + v, 0))
      bad.forEach((v, j) => example('module-error-' + i + '-' + j, head + v, 1))
    }
    for (const [i, head] of ['module ', 'declare module ', 'export module '].entries()) {
      const valid = ['"m";', '"m"', '"m" {}', '"m" { class A {} }', '"m"\nmodule "z";']
      const bad = ['"m".B {}', '"m"."a";', '"m" x', '"m" {', '"m" { const x = ; }']
      valid.forEach((v, j) => example('ambient-' + i + '-' + j, head + v, 0))
      bad.forEach((v, j) => example('ambient-error-' + i + '-' + j, head + v, 1))
    }
    example('global-block', 'global { class C {} }', 0)
    example('global-augmentation', 'declare global { namespace A.B { type T = number; } }', 0)
    example('decorated-module-name', '@d namespace if {}', 1)
    example('decorated-namespace-private', '@d namespace #a {}', 1)
    example('declared-namespace-string', 'declare namespace "m" {}', 1)
    example('exported-namespace-string', 'export namespace "m" {}', 1)
    for (const word of ['module', 'namespace']) {
      const prefixes = ['declare ', 'export ', 'export declare ', '@d ', '@d export ', 'export @d ', '@d declare ']
      prefixes.forEach((head, i) => example('missing-' + word + '-' + i, head + word + ' {}', 1))
    }
    for (const [i, head] of [
      'interface A { ', 'type T = { ', 'type T = { [K in T]: T; ', 'interface A { x: T, '
    ].entries()) {
      const starts = [
        'x: T', 'x?: T', 'x?: T, y', 'x', '#x', '"x"', '42', '1n', 'x? = 1', 'x: T = 1', 'x\n= 1',
        'x\nfoo: T', 'x /*\n*/ foo: T', '[x] = 1', 'get = 1', 'set = 1', 'get x(): T', 'set x(v: T)',
        'get: T', '(): T', '<T>(): T', 'new(x: T): T', 'readonly [x: string]: T', 'readonly: T',
        'readonly\nfoo: T', 'public x: T', 'public static foo(): T', 'x; y', 'x, y', 'x,\n'
      ]
      const errors = [
        ';', '...', '...foo', 'x = 1', 'x!: T', 'x.foo: T', 'public get x(): T', 'x:T,, y:U',
        'x? y: T', '[x] y: T', 'x[T]: Y', 'x () => T', 'x y: T', 'x /*c*/ y', 'x @y', 'x:: T',
        'x * y', 'x / y', 'x + y', 'x && y', 'x | y', 'x ~', 'public readonly x = 1', 'readonly x!',
        '@d x: T', '@d()', 'x<T>:', ': T', '?', 'x?: T; ;', 'x:T, @d y', 'x;;', 'x[T]'
      ]
      starts.forEach((v, j) => example('type-member-ok-' + i + '-' + j, head + v + ' }', 0))
      errors.forEach((v, j) => example('type-member-bad-' + i + '-' + j, head + v + ' }', 1))
    }
    for (const [i, fn] of ['function', 'async function', 'function*', 'async function*'].entries()) {
      const prefix = fn + ' f(){ interface I { '
      const suffix = ' } await(y); yield(y); }'
      for (const [j, head] of ['', 'new', 'm', 'm?', '<T>', 'new<T>', 'm<T>', 'get x', 'set x'].entries()) {
        for (const [k, word] of ['await', 'yield'].entries()) {
          const method = head + '(x = ' + word + '()): T,'
          example('signature-default-' + i + '-' + j + '-' + k, prefix + method + suffix, 0)
          if (j >= 7) {
            const body = head + '(x = ' + word + '()) { ' + word + '(); }'
            example('signature-body-' + i + '-' + j + '-' + k, prefix + body + suffix, 0)
          }
        }
        example('signature-arrow-' + i + '-' + j, prefix + head + '()\n=> T' + suffix, 1)
        example('signature-result-' + i + '-' + j, prefix + head + '(): ' + suffix, 1)
      }
      for (const [j, word] of ['await', 'yield'].entries()) {
        const active = j === 0 ? fn.startsWith('async') : fn.endsWith('*')
        example('signature-index-' + i + '-' + j, prefix + '[k: T = ' + word + '()]: T;' + suffix, Number(active))
        example('signature-after-' + i + '-' + j, prefix + 'm(): T; [' + word + '()](): T;' + suffix, Number(active))
      }
    }
    for (const [i, prefix] of ['interface I { ', 'type I = { ', 'type I = { [K in T]: U; '].entries()) {
      for (const [j, key] of ['p: T;', 'new(): I;', '[k: T]: U;', '[f()]?: T;', 'm?(): T;', 'get k(): T;'].entries()) {
        for (const [k, mod] of [
          'export\n@d ', 'default\n@d ', 'static export/*\n*/@d ', 'export @d ', 'readonly\n@d ',
          'readonly ', 'readonly\n', 'static\n', 'static static\n', 'export\n', 'static readonly ',
        ].entries()) {
          example('type-modifiers-' + i + '-' + j + '-' + k, prefix + mod + key + ' }', Number(k < 5 || j === 5))
        }
      }
    }
    for (const [i, mod] of ['', 'readonly ', '+readonly ', '- /*x*/ readonly ', '+foo ', '-'].entries()) {
      for (const [j, key] of ['K', 'keyof', 'yield', 'await', 'this', 'true', 'false', 'class', 'if', 'default', 'new', '123', '#k'].entries()) {
        const bad = i < 2 ? j >= 7 && j <= 10 : i >= 4 || j === 11
        for (const [k, gap] of [' ', '/*\n*/'].entries()) {
          const field = mod + '[' + key + gap + 'in T]: U;'
          example('mapped-key-' + i + '-' + j + '-' + k, 'type A = { ' + field + ' }', Number(bad))
        }
      }
      for (const [j, body] of ['x: T;', '[k: T]: U;', '[k in T as K]?: U;', '[k in T]-?: U;', '[k in T]+: U;', '[k in T]: U,', '[', '[k in T]; [x: string]: U;'].entries()) {
        const bad = i >= 4 || j >= 4 && j <= 6 || (i >= 2 && j < 2)
        example('mapped-form-' + i + '-' + j, 'type A = { ' + mod + body + ' }', Number(bad))
      }
    }
    for (const [i, mod] of ['', 'export ', 'declare ', 'export declare '].entries()) {
      for (const [j, end] of ['', '.X', ' /*x*/ .X', '[]', ' | T', '<T>', '[K]', ' extends T ? X : Y', ' & T'].entries()) {
        const name = 'intrinsic' + end
        const direct = mod + 'type A<T> = ' + name + ';'
        example('intrinsic-alias-' + i + '-' + j, direct, Number(j >= 3))
        for (const [k, wrapper] of [
          'type A<T> = (§);', 'type A<T> = Readonly<§>;', 'type A<T> = { p: §; f(): § };',
          'interface A<T> { k: §; m(x: §): § }', 'type A<T> = T | §;', 'type A<T = §> = T;',
          'type A<T> = [x: §];',
        ].entries()) {
          example('intrinsic-nested-' + i + '-' + j + '-' + k, mod + wrapper.replaceAll('§', name), 0)
        }
      }
    }
    for (const [i, head] of ['type', 'interface', 'module', 'namespace'].entries()) {
      for (const [j, end] of ['if', 'default', 'class {}', 'this', 'true', '123', '#p', '{}', '@d', 'export {}', '"s"'].entries()) {
        example('bad-declaration-name-' + i + '-' + j, head + ' ' + end + ';', Number(i !== 2 || j !== 10))
      }
      for (const [j, end] of ['in x', 'instanceof x', '= x', '? x : y', '+ x', '=> x', '<T>()', ': x', '\n{}', '/*\n*/x = y'].entries()) {
        example('declaration-expression-' + i + '-' + j, head + ' ' + end + ';', 0)
      }
      for (const [j, name] of ['x', 'await', 'yield', 'as', 'satisfies'].entries()) {
        for (const [k, fn] of ['function', 'async function', 'function*', 'async function*'].entries()) {
          const label = head + ' ' + name + (i === 0 ? ' = X;' : ' {}')
          const bad = name === 'await' && fn.startsWith('async') || name === 'yield' && fn.endsWith('*')
          example('contextual-declaration-' + i + '-' + j + '-' + k, fn + ' f(){ ' + label + ' }', Number(bad))
        }
      }
    }
    for (const [i, gap] of [' ', '\n', '/*\n*/'].entries()) {
      for (const [j, end] of ['{}', 'A;', 'export {};', '= x;', 'as T;', 'class {}'].entries()) {
        const bad = i === 0 && (j === 1 || j === 2 || j === 5) || i > 0 && j === 4
        example('global-follower-' + i + '-' + j, 'global' + gap + end, Number(bad))
      }
    }
    for (const [i, body] of ['1;', '1n;', '"text";', '#x;', '{}', '@d class C {}', '();', '[k];', '!: x;', ': y;', '= 1;', '<T>();', '=> y;', ';'].entries()) {
      for (const [j, gap] of [' ', '/*x*/', '\n', '/*\n*/'].entries()) {
        const bad = i === 8
        example('declare-end-' + i + '-' + j, 'declare' + gap + body, Number(bad))
      }
    }
    for (const [i, mod] of [
      'abstract', 'accessor', 'async', 'declare', 'private', 'protected', 'public', 'readonly', 'static',
      'async abstract', 'public static', 'static public readonly', 'abstract declare', 'declare readonly',
    ].entries()) {
      for (const [j, end] of ['class C {}', 'function f() {}', 'const x = 1;', 'interface T {}', 'type A = T;', 'enum E {}', 'namespace M {}'].entries()) {
        for (const [k, gap] of [' ', '/*body*/ ', '\n', '/*\n*/'].entries()) {
          const bad = k >= 2 && i >= 9 && i !== 10 && i !== 13
          example('declaration-modifiers-' + i + '-' + j + '-' + k, mod + gap + end, Number(bad))
        }
      }
    }
    for (const [i, tail] of ['x;', 'true;', 'if (a) {}', 'return;', 'interface {}', 'namespace {}', 'interface\n{}', 'namespace\n{}', 'module\n"m";', 'x = f();'].entries()) {
      example('declare-fallback-' + i, 'declare ' + tail, Number(i === 4 || i === 5))
    }
    for (const [i, mod] of ['accessor', 'private', 'protected', 'public', 'static', 'readonly', 'export'].entries()) {
      for (const [j, tail] of ['x;', 'true;', 'abstract\nclass C {}', 'declare\nclass C {}', 'interface {}', 'type true = X;'].entries()) {
        for (const [k, wrapper] of ['', 'if (ok) ', 'switch (s) { case 1: '].entries()) {
          const close = k === 2 ? ' }' : ''
          example('restricted-declaration-' + i + '-' + j + '-' + k, wrapper + mod + ' ' + tail + close, 1)
        }
      }
    }
    for (const [i, mod] of ['accessor', 'private', 'protected', 'public', 'static', 'readonly'].entries()) {
      for (const [j, operator] of ['in', 'instanceof', 'as', 'satisfies'].entries()) {
        example('required-modifier-operand-' + i + '-' + j, 'if (ok) ' + mod + ' ' + operator + ' x;', 0)
      }
    }
    for (const [prefix, keyword] of [['declare ', 'type'], ['@d ', 'type'], ['@d ', 'interface'], ['export default ', 'interface']]) {
      const alias = keyword === 'type'
      const head = prefix + keyword
      const suffix = alias ? ' = intrinsic;' : ' extends Parent<T> { get value(): T }'
      for (const [i, name] of ['X', 'type', 'await', 'yield', 'string', 'X<T = U>', 'default', '#x', 'if', 'this', '', '42'].entries()) {
        for (const space of [' ', ' /*\n*/ ']) {
          const expected = i >= 6 || (alias && space.length > 1)
          example(`type-head-${head.trim().replaceAll(' ', '-')}-${i}-${space.length}`,
            head + space + name + suffix, Number(expected))
        }
      }
      for (const [i, tail] of ['', '  ', '\n', ' X<T,', ' X<T>', ' X = ;', ' X extends Y {', ' X = A B'].entries()) {
        example(`type-tail-${head.trim().replaceAll(' ', '-')}-${i}`, head + tail, 1)
      }
    }
    const attrNames = ['type', 'default', 'class', '"scope"', '#private', '0', '[key]', '...', '', '()']
    for (const keyword of ['with', 'assert']) {
      const pairs = [
        ['import "m" ' + keyword + ' {', '};'],
        ['export * from "m" ' + keyword + ' {', '};'],
        ['type T = import("m", {' + keyword + ': {', '},}).X;'],
        ['type T = typeof import("m", {' + keyword + ': {', '}});']
      ]
      for (const [i, [lead, end]] of pairs.entries()) {
        const label = 'attribute-' + keyword + '-' + i + '-'
        for (const [j, key] of attrNames.entries()) {
          for (const prior of ['', 'a: () => (void 0), ']) {
            example(label + j + '-' + prior.length, lead + prior + key + ': "json", ' + end, Number(j >= 5))
          }
        }
        for (const [j, text] of ['', 'x: (a, b)', 'x: y as const, z: true', ',', 'x', 'x:', 'x:1; y:2', 'x:1,,'].entries()) {
          example(label + 'list-' + j, lead + text + end, Number(j >= 3))
        }
      }
    }
    const attrWrappers = [
      '{with: {}}', '{assert: {},}', '{with: {x: f(),},}', '{ /*a*/ assert : {class: y}}',
      '{}', 'with: {}', '{with}', '{assert {}}', '{with: x}', '{type: {}}', '{,}', '{...options}',
      '{with: {x: y}, assert: {}}', '{with: {x: y},,}', '{assert: {x: y}', '{with:', '{assert: {'
    ]
    for (const [i, attrs] of attrWrappers.entries()) {
      for (const op of ['import', 'typeof import']) {
        example('attribute-options-' + op + '-' + i, 'type T = ' + op + '("m", ' + attrs + ').T;', Number(i >= 4))
      }
    }
    const entities = [
      ['type T = ', 'X'], ['type T = typeof ', 'Y'], ['type T = import("m").', 'Z'],
      ['type T = typeof import("m").', 'W'], ['import Alias = ', 'A']
    ]
    for (const [i, [lead, name]] of entities.entries()) {
      const strict = i === 4
      const cases = ['Q', 'Q.X', 'Q.await', 'Q.this', 'Q.default', 'Q.\\u0061', 'Q.\nkey', 'Q.<T>', 'Q.Z.<T>',
        'Q.', 'Q.0', 'Q.  .X', 'Q.#p', 'Q.#p   ', 'Q.#p.X', 'Q.\n#p x', 'Q.\nlet x', 'Q.\nclass C', 'Q.\n#p']
      for (const [j, path] of cases.entries()) {
        const bad = j >= 9 || (strict && [3, 4, 7, 8].includes(j))
        example('qualified-' + i + '-' + j, lead + name + '.' + path + ';', Number(bad))
      }
      if (!i) continue
      for (const [j, first] of ['X', 'X.Y', 'type', '#p', '#p.X', 'default', 'return.x', 'class', '', '0', '<T>', '[x]', '"Q"'].entries()) {
        example('qualified-head-' + i + '-' + j, lead + first + ';', Number(j >= 8 || (strict && j >= 3)))
      }
      for (const [j, tail] of ['', '  ', ' X.  ', 'X.\n'].entries()) {
        example('qualified-eof-' + i + '-' + j, lead + tail, 1)
      }
    }
    const typeRefs = ['T', 'T.U', 'T.U<V>', 'T.<V>', 'T<<X>() => X>', 'T.U<<X>() => X>',
      'T<>', 'T<X,>', 'T<', 'T<A', 'T<A,', 'T<U V>', 'T.#x', 'T.\nlet name', 'T..U', 'T<,>']
    for (const [i, lead] of ['', 'typeof ', 'import("x").', 'typeof import("x").'].entries()) {
      for (const [j, ref] of typeRefs.entries()) {
        const bad = j >= 8 || i === 1 && (j === 4 || j === 5)
        example('type-reference-' + i + '-' + j, 'type T = ' + lead + ref + ';', Number(bad))
      }
    }
    const importTypes = ['("x")', '("x")<T>', '(X)', '(X | Y)', '("x", {with: {a: f()}})',
      '("x", {assert: {}}).Y<A, B>', '("x").Y<<T>() => T>', '("x", {with: {}}).#x',
      '("x", {with: x})', '("x", {assert: {x: 1}}', '("x",)', '(X Y)', '("x").', '("x").2', '("x")<']
    for (const [i, tail] of importTypes.entries()) {
      for (const op of ['import', 'typeof import']) {
        example('import-type-' + op + '-' + i, 'type T = ' + op + tail + ';', Number(i >= 8))
      }
    }
    const typeSlots = ['type X = $;', 'type X = A | $;', 'type X = keyof $;', 'type X = [x: $];',
      'type X<T = $> = T;', 'let x: $;', 'function f(a: $) {}', 'type X = A & $;']
    const words = ['class', 'if', 'switch', 'default', 'return', 'super', 'break', 'as', 'await', 'in',
      'const', 'function', '#x', '#x.Y', 'new', 'object.member', 'function<T>', 'function.x', 'function.<T>']
    for (const [i, slot] of typeSlots.entries()) {
      for (const [j, word] of words.entries()) {
        const bad = j >= 16 || word === 'new' && i !== 2
        example('required-type-' + i + '-' + j, slot.replace('$', word), Number(bad))
      }
    }
    for (const [i, lead] of ['type T =', 'type T = A |', 'type T = readonly', 'type T = !', 'type T = (', 'let x:', 'type T = A &'].entries()) {
      for (const tail of ['', '   ', '\n', ' /* gap */']) {
        example('required-eof-' + i + '-' + tail.length, lead + tail, 1)
      }
    }
    const elementTypes = ['T', 'T?', '?T', '?T?', 'A.B?', 'T! ?', 'T[U]?', '(T | U)?', '[T?]?',
      '...T', '...T?', '...T[]', '...T[U]?', '...?T', '...if', '...#x', '...(T | U)?', '...', '...?', 'T??', 'T? ?']
    for (const [i, label] of ['', 'x: ', 'x?: ', '...x: ', '...x?: '].entries()) {
      for (const [j, value] of elementTypes.entries()) {
        example('tuple-value-' + i + '-' + j, 'type T = [' + label + value + '];', Number(j >= 17))
      }
    }
    const nullableElements = ['?T?', '?infer T?', '?keyof infer T?', '?A | infer T?', '?() => infer T?',
      '?infer T!?', '? /* gap */ infer T?', '...T?', '...?infer T?', 'T /* gap */ ?']
    for (const [i, label] of ['', 'x: ', '...x?: '].entries()) {
      for (const [j, value] of nullableElements.entries()) {
        example('tuple-nullable-' + i + '-' + j, 'type T = [' + label + value + '];', 0)
      }
    }
    const tupleNames = ['a', 'this', 'true', 'false', 'null', 'void', 'public', 'function', 'new', 'typeof', 'import',
      'await', 'yield', 'infer', 'type', 'readonly', 'keyof', 'if', 'in', 'class', 'for', 'return', 'default', 'const', '#x']
    for (const [i, name] of tupleNames.entries()) {
      for (const [j, before] of ['', 'A, ', '...', 'A, ...'].entries()) {
        for (const arrow of [': ', '?: ']) {
          const label = 'tuple-label-' + i + '-' + j + '-' + arrow.length
          example(label, 'type T = [' + before + name + arrow + 'B,];', Number(j < 2 && i >= 17))
        }
      }
    }
    const tupleLists = ['', 'A', 'A,', 'A, b: T?, ...U[]', '...#p: number, x?: ...X?', 'T?, ?A, ?T?',
      'T U', 'T...', 'T if', '1: A', ',', 'T,,', '...', 'if', 'T, if', 'const', 'in', '??T', '#x', '(', 'x:', 'x?:']
    for (const [i, content] of tupleLists.entries()) {
      example('tuple-list-' + i, 'type T = [' + content + '];', Number(i >= 6))
    }
    for (const [i, tail] of ['', ' ', 'T', 'T,', '...T,  ', 'a: T,\n'].entries()) {
      example('tuple-open-' + i, 'type T = [' + tail, 1)
    }
    const indexTypes = ['X', 'A & B', 'typeof foo', 'new () => X', 'function', '1', '-1', '-2n',
      'void', '{x: X}', '[X]', '(X)', '(x: X) => Y', '() => Y', 'infer T', 'this', 'A<B>', 'import("x")',
      'const', 'if', 'in', 'class', 'return', '#x', '??X', '-foo', '+', ',', ';', '(,)', '?', '-']
    for (const [i, inner] of indexTypes.entries()) {
      for (const [j, frame] of ['A[$]', 'K extends A ? $ : T', 'A[X][$]', 'keyof A[$]'].entries()) {
        example('postfix-type-' + i + '-' + j, 'type T = ' + frame.replace('$', inner) + ';', Number(i >= 18))
      }
    }
    for (const [i, inner] of ['X', 'X?', 'X!', 'X[]', 'X[][B]', 'X[]!', 'X[A]?', 'X[A][B]?', 'X?[]', 'X!?'].entries()) {
      example('postfix-chain-' + i, 'type T = ' + inner + ';', Number(i === 8))
    }
    const namesOfInfer = ['X', 'T extends A', 'T extends A ? B : C', 'yield', 'await', 'type', 'extends', 'if',
      'class', 'for', 'in', 'return', 'default', 'const', 'this', 'new', '#x', '1', '[]', '']
    for (const [i, name] of namesOfInfer.entries()) {
      for (const [j, frame] of ['infer $', 'keyof infer $', '[infer $]', 'U extends infer $ ? X : Y'].entries()) {
        example('infer-name-' + i + '-' + j, 'type T = ' + frame.replace('$', name) + ';', Number(i >= 6 || i === 2 && j === 3))
      }
    }
    for (const [i, tail] of ['', '  ', ' /* gap */', '\n'].entries()) {
      example('infer-eof-' + i, 'type T = infer' + tail, 1)
    }
    const typeParameterModes = [
      '(x: $) => T', '(this: $) => T', '(...xs: $) => T', '(a: string, b?: $) => T',
      'new (x: $) => T', 'abstract new (x: $) => T', '(x: ($)) => T',
      '(x: [$]) => T', '(x: A<$>) => T', '(x: { a: $ }) => T', '(x: X[$]) => T',
      '(x: (() => $)) => T', '() => $', 'new () => $', '() => x is $',
    ]
    for (const [i, sig] of typeParameterModes.entries()) {
      for (const [j, frame] of ['$', 'T extends $ ? X : Y', 'T extends ($) ? X : Y',
        'T extends infer U extends $ ? X : Y', 'T extends keyof $ ? X : Y'].entries()) {
        const expression = frame.replace('$', sig.replace('$', 'A extends B ? Y : N'))
        example('parameter-mode-' + i + '-' + j, 'type T = ' + expression + ';', Number(i < 6 && (j === 1 || j === 3) || j === 4))
      }
    }
    const genericModes = [
      '<A extends $>() => A', '<A = $>() => A', '<A extends T = $>() => A', '<A, B = $>() => A',
      'new <A extends $>() => T', 'abstract new <A = $>() => T', '<A extends +2 = $>() => A',
      '<A extends ($)>() => T', '<A = [$]>() => T', '<A = X<$>>() => T',
      '<A = { foo(): $ }>() => T', '<A extends X[$]>() => T', '<A = () => $>() => T',
    ]
    for (const [i, sig] of genericModes.entries()) {
      for (const [j, frame] of ['$', 'T extends $ ? X : Y', 'T extends ($) ? X : Y',
        'T extends infer U extends $ ? X : Y'].entries()) {
        const expression = frame.replace('$', sig.replace('$', 'A extends B ? Y : N'))
        example('generic-mode-' + i + '-' + j, 'type T = ' + expression + ';', Number(i < 7 && (j === 1 || j === 3)))
      }
    }
    const callableTails = ['() => A', '<T>(x: T) => x is T', '(this: T) => asserts this is T',
      '<T = X>(x?: T) => A extends B ? T : U', '<T,>(...xs: T[]) => T', '(x:T)',
      '(', '() =>', '() : T', '<T,', '<,>() => U', '<T>(a: ) => U', '(#x: T) => U']
    for (const [i, lead] of ['', 'new ', 'abstract new ', 'abstract\nnew '].entries()) {
      for (const [j, tail] of callableTails.entries()) {
        example('callable-' + i + '-' + j, 'type T = ' + lead + tail + ';', Number(j >= 5))
      }
    }
    const typeSeparators = ['', '| ', '& ', '| & ', 'U | ', 'U & ', 'U | V & ', 'U & V | ', 'U | & ']
    const constituents = ['X', 'readonly X[]', 'keyof X', 'infer X', '(() => X)', '(new () => X)',
      '() => X', 'new () => X', 'abstract new () => X', '<T>(t: T) => X', '(t: T) => t is U',
      'new (', '(x:', '<,>', '(', 'class', '']
    for (const [i, prefix] of typeSeparators.entries()) {
      for (const [j, value] of constituents.entries()) {
        example('type-constituent-' + i + '-' + j, 'type T = ' + prefix + '/* gap */ ' + value + ';',
          Number(j >= 11 && j !== 15 || (i > 0 && j >= 6 && j < 11)))
      }
    }
    const typeChecks = ['T', 'T | U', 'T & U | X', 'keyof T', '(T extends U ? A : B)', 'T[]', '[T]', 'typeof X', 'infer R']
    const typeBranches = ['extends X ? Y : Z', 'extends X ? A extends B ? C : D : E',
      'extends X ? A : B extends Y ? C : D', 'extends (X extends A ? B : C) ? D : E',
      'extends infer U extends X ? U : T', 'extends X ? () => Y : new () => Z',
      'extends', 'extends X', 'extends X ? ', 'extends X ? Y', 'extends X ? Y :',
      'extends X ? : Z', 'extends X ? Y ; Z', 'extends X extends Y ? A : B ? X : Z']
    for (const [i, check] of typeChecks.entries()) {
      for (const [j, tail] of typeBranches.entries()) {
        example('conditional-' + i + '-' + j, 'type T = ' + check + ' ' + tail + ';',
          Number(j >= 6 && !(i === 8 && (j === 7 || j === 8))))
      }
    }
    for (const [i, gap] of [' ', '\n', '\r', '/*c*/', '/*\n*/', '\u2028', '\u2029'].entries()) {
      example('conditional-gap-' + i, 'type T = X' + gap + 'extends Y ? T : U;', Number(i !== 0 && i !== 3))
    }
    const minusGaps = ['', ' ', '\n', '\r\n', '\t', '/*c*/', '\u00a0', '\u2028', '\ufeff', '  \u3000', '/*π*/']
    for (const [i, gap] of minusGaps.entries()) {
      for (const [j, frame] of ['type T = -$;', 'x = -$;', 'x = a -$;', 'x = +$;', 'x = a +$;', 'x = --$;'].entries()) {
        example('sign-' + i + '-' + j, frame.replace('$', gap + '01'), 1)
      }
    }
    const typeGroups = ['this', 'this is T', 'this is A | B', '(this is T)', 'this is (X extends A ? B : C)',
      '(T)', '(T | U)[]', '(() => T)', '(X & Y)[K]', '(T extends U ? A : B)', '(X)!', '((T))', '(this) is T',
      'this\nis T', 'this is', 'this is (', '(A', '(A]', '((Y)[]', '(A | )', '(U T)', '(|)', '(1,2)']
    for (const [i, body] of typeGroups.entries()) {
      for (const [j, frame] of ['type T = $;', 'let x: $;', 'type T = [$];', 'type T = A<$>;'].entries()) {
        example('grouped-type-' + i + '-' + j, frame.replace('$', body), Number(i >= 12))
      }
    }
    const typeLiterals = ['1', '1n', '1.0', '0xAb', '0o23n', '2e3', '.1', '1_000', '0b10', '0.25', '0',
      '-1', '- 1n', '-.2', '-0b10', '-\n1', '- 1.0', 'true', 'false', 'null', '"abc"', "'fo\\n'", '`raw`',
      '01', '-01', '- 01', '-\n01', '-/* gap */01', '-09', '- 09', '-a', '- true', '-', '- -1', '0o', '1e-', '1__0']
    for (const [i, body] of typeLiterals.entries()) {
      for (const [j, frame] of ['type T = $;', 'let x: $;', 'type T = [$];', 'type T = U | $;'].entries()) {
        example('literal-type-' + i + '-' + j, frame.replace('$', body), Number(i >= 23))
      }
    }
    const annotatedStars = ['let x:$1;', 'const x:$1;', 'class C { x:$1; }', 'function f(x:$1){}',
      'type T = (x:$1) => R;', 'type T = new (x:$1) => R;', 'interface T { x:$1; }',
      'type T = { x:$1; };', 'type T = function(...$);', 'type T = function(this:$);',
      'type T = function(new:$);', 'type T = function(X,...$);']
    for (const [i, frame] of annotatedStars.entries()) {
      for (const [j, value] of ['*=', '* =', '*\n=', '*/*c*/='].entries()) {
        example('star-type-' + i + '-' + j, frame.replace('$', value), 0)
      }
    }
    const qFrames = ['type T = ($);', 'type T = [$ , number];', 'type T = T<$>;',
      'type T = $ | B;', 'type T = { x: $ };', 'let x:$=0;', 'type T = $;']
    for (const [i, frame] of qFrames.entries()) {
      for (const [j, value] of ['?', '??', '? \n ?', '?X', '??X', '? (X)', '?*', '?@'].entries()) {
        example('nullable-type-' + i + '-' + j, frame.replace('$', value), Number(j === 7 ||
          ((i === 1 || i === 2) && (j === 1 || j === 4)) || (i === 5 && j === 1) ||
          (i === 6 && j <= 2)))
      }
    }
    const docArguments = [
      '', 'T', 'T,', 'T,U,V', 'this:T', 'new:T', 'this: ...X=', 'this: this is T', 'new: ...X',
      '...new () => X', '...if', 'this:class', 'x is T', '...x is T=', 'this: x is T=, new: U, ...x is T=',
      'default, const, in, export, #x, -1, function(), (A),', 'T, this: A, new: B', 'this:class, ...if, new: U, this: ...x is T=,'
    ]
    for (const [i, body] of docArguments.entries()) {
      for (const [j, end] of ['', ': V', ': x is T', ': this is A', ': x is'].entries()) {
        example('doc-parameter-' + i + '-' + j, 'type J = function(' + body + ')' + end + ';', Number(j === 4))
      }
    }
    const invalidDoc = [',', 'if', 'class', '??T', '-foo', '*=', ']', '@D', 'this', 'new', 'new() => X',
      'this is T', '...', 'this:', 'x is', '...x is', 'x is T==', 'T U', ';', 'function(,)']
    for (const [i, body] of invalidDoc.entries()) {
      for (const [j, start] of ['', 'A, ', 'this:T, new: X, '].entries()) {
        example('bad-doc-parameter-' + i + '-' + j, 'type J = function(' + start + body + ');', 1)
      }
    }
    const paths = ['module', 'module:', 'module :x', 'module:#', 'module:x//y', 'module:x=', 'module:x\n',
      'module:x\r\n', 'module:😀', 'module:pkg/path~X.y', 'module:}x', 'module:X(0)', 'module:x/*block*/',
      'module:x /*c*/', 'module: x', 'module:x ', 'module:x\t', 'module:x\v', 'module:x\f', 'module:x\n ',
      'module "file name"', 'module:=ZZ', 'module x', 'module:abc=123', 'module: a,b', 'module:A#@T']
    for (const [i, body] of paths.entries()) {
      for (const [j, start] of ['', 'A, ', 'this:', 'new: '].entries()) {
        example('doc-path-' + i + '-' + j, 'type J = function(' + start + body + ',T);',
          Number(i === 10 || i >= 13 && i < 20 || i === 24))
      }
    }
    for (const [i, tail] of ['module:x);', 'module:x', 'module:x}', 'module:x=', 'module:x//y);'].entries()) {
      example('doc-path-end-' + i, 'type J = function(' + tail, 1)
    }
    const bangs = ['X', '!X', '!!X', '?X', '(X)', '(X | Y)', 'X[]', 'X[Y]', 'true', '-1', '{ x: T }',
      '[A, B]', 'this', 'function(...X=): T', 'import("m").X', 'void', '*', 'X!', '', '@', '=', ')', ';', '=>', '+', '!=', '-X']
    for (const [i, body] of bangs.entries()) {
      for (const [j, start] of ['!', '!!', '! ! ', '!'.repeat(30) + ' '].entries()) {
        example('non-null-type-' + i + '-' + j, 'type N = ' + start + body + ';', Number(i >= 18))
      }
    }
    for (const [i, suffix] of ['!!', '![]', '![A]', '![A]!', '![A]?', '! | B'].entries()) {
      example('non-null-suffix-' + i, 'type N = !A' + suffix + ';', 0)
    }
    const escapeCases = ['0', 'a', 't', 'x0a', 'xAF', 'uAa09', 'u{F}', 'u{10ffff}', 'u{0000000}',
      '1', '00', '09', '8', '9', 'x', 'xZ', 'x1z', 'u', 'uAb', 'u{}', 'u{Z}', 'u{abc',
      'u{110000}', 'u{ffffffffffff}', '1\\u', 'xZ\\9', 'u{110000}\\x']
    for (const [i, escape] of escapeCases.entries()) {
      for (const [j, frame] of ["const a = '~';", 'const a = "~";', 'const a = `~`;',
        'const a = `~${X}`;', 'const a = `${X}~`;', 'type T = "~";'].entries()) {
        example('escape-byte-' + i + '-' + j, frame.replace('~', '\\' + escape), Number(i >= 9))
      }
    }
    const tagEscapes = ['xZ', 'u{A', 'u{}', 'u{110000}', '8', '1', '00', 'x', 'uZZZZ', 'u{1}', 'x0a']
    for (const [i, body] of tagEscapes.entries()) {
      for (const [j, start] of ['tag`', 'a.tag`', 'tag`a${T}', 'tag`a${T}b${U}'].entries()) {
        for (const [k, end] of ['`;', '${X}z`;', '', '\\', '\\`'].entries()) {
          example('tagged-escape-' + i + '-' + j + '-' + k, start + '\\' + body + end, Number(k >= 2))
        }
      }
    }
    for (const [i, body] of tagEscapes.entries()) {
      for (const [j, frame] of ['type T = ~;', 'type T = [~];', 'let x: ~;', 'type T = Box<~>;',
        'interface T { foo: ~ }', 'type T = (a: ~) => B;'].entries()) {
        example('literal-backtick-' + i + '-' + j, frame.replace('~', '`\\' + body + '`'), 0)
      }
      for (const [j, value] of ['`\\~', '`\\~\\', '`\\~${T}`', '`${T}\\~`', '`${T}\\~${U}`'].entries()) {
        example('literal-backtick-tail-' + i + '-' + j, 'type T = ' + value.replace('~', body),
          Number(j < 2 || i < 9))
      }
    }
    for (const [i, body] of braceTails.entries()) {
      for (const [j, start] of ['type T = `${T', 'type T = `${T}b${U', 'let x:`${U',
        'x = `${T', 'x = `${T}b${U', 'x = tag`${T'].entries()) {
        example('template-close-' + i + '-' + j, start + body, 1)
      }
    }
    const inHoles = ['a in b', 'a + b in c', 'a in b, c', 'a, b in c', 'a in b ? x : y',
      'a in b && c in d', 'a in b in c', 'x = a in b', 'a in', 'in b', 'a in b,', 'a in b ?']
    for (const [i, body] of inHoles.entries()) {
      for (const [j, value] of ['`${~}`', 'tag`${~}`', '`${a}b${~}`', '`${~}${x in y}`'].entries()) {
        for (const [k, frame] of ['for (const x = #;;) {}', 'for (#;;) {}', 'for (let x = # in src) {}',
          'for (const x = # of src) {}', 'const x = #;'].entries()) {
          example('template-in-' + i + '-' + j + '-' + k, frame.replace('#', value.replace('~', body)), Number(i >= 8))
        }
      }
    }
    const attrText = ['', 'plain', '<>{}', '&quot;&#19;', 'é𐐷', '\r', '\n', '\r\n', '\u2028', '\u2029',
      '\\', '\\u', '\\9', '\\xg', '\\u{FFFFFF}', '\u0000', '/*', '//']
    for (const [i, body] of attrText.entries()) {
      for (const [j, q] of ["'", '"'].entries()) {
        for (const [k, end] of [q + '/>;', q + ' y="a"/>;', '', ' />;', '\\'].entries()) {
          example('jsx-string-' + i + '-' + j + '-' + k, 'const a = <C x=' + q + body + end, Number(k >= 2), '.tsx')
        }
      }
    }
    const attrSpaced = ['plain', 'a\nb', '\\u', '\\9', '\\xg', '\\u{FFFFFF}', '\\n', '\\', '\\\n', '\u2028', '\u2029', 'é𐐷', 'abc\\', '\\u00E9']
    for (const [i, body] of attrSpaced.entries()) {
      for (const [j, q] of ["'", '"'].entries()) {
        for (const [k, gap] of [' ', '\n', '/*c*/', '//x\n'].entries()) {
          example('jsx-spaced-' + i + '-' + j + '-' + k, 'const a = <C x=' + gap + q + body + q + '/>;', Number([1, 2, 3, 4, 5, 7, 12].includes(i)), '.tsx')
        }
      }
    }
    const jsxBodies = ['', ' ', '/*empty*/', 'x', 'a + b', 'a,b', 'x = a, b = 1', 'a in b', 'true',
      'v => v', 'a ? x : y', '(v: T) => v', '<C/>', '{ x: 1 }', 'x && <X/>', 'a,', 'x +', 'in', 'x ?']
    for (const [i, body] of jsxBodies.entries()) {
      for (const [j, frame] of ['<C x={#}/>', '<C>{#}</C>', '<>{#}</>', '<C x={...#}/>',
        '<C>{...#}</C>', '<>{...#}</>', '<C {...#}/>'].entries()) {
        const bad = j === 3 || (j >= 4 && i < 3) || i >= 15
        const value = j === 3 && body === '<C/>' ? '(<C/>)' : body
        example('jsx-body-' + i + '-' + j, 'const a = ' + frame.replace('#', value) + ';', Number(bad), '.tsx')
      }
    }
    for (const [i, body] of attrErrors.entries()) {
      for (const [j, end] of ['/>;', ''].entries()) {
        example('jsx-incomplete-' + i + '-' + j, 'const a = <C ' + body + end, 1, '.tsx')
      }
    }
    const afterRegex = ['\\u0067', '\\u{67}', '🌀', '€', '🥕', '\\x67', '#a', ' @', ' 9', ' x', '=>', '~']
    for (const [i, text] of afterRegex.entries()) {
      example('regex-flags-' + i, 'const r = /ab/g' + text + ';', 1)
    }
    const regexPatterns = ['a', '=', 'a\\/b', '[a/b]', '[\\]/]x', '[[a]', 'a\\\\', '(?:a|b)+', '(',
      '\\p{Script=Greek}', '𐐷', '\u0085', '[a-z]{2}', '[]', 'a*?']
    const regexFlags = ['', 'g', 'gguv9_$', 'x', 'Δ𝒜', '́', '\u200c\u200d', 'g42', '.test(s)', ' + v']
    for (const [i, body] of regexPatterns.entries()) {
      for (const [j, end] of regexFlags.entries()) {
        example('regex-' + i + '-' + j, 'const r = /' + body + '/' + end + ';', 0)
      }
    }
    const regexErrors = ['a', '=a', '[x/y', 'a\\', 'x\\/', '[\\]', '[a/b/', 'a\\\\']
    for (const [i, body] of regexErrors.entries()) {
      for (const [j, tail] of ['', '\n/;', '\r/;', '\r\n/g;', '\u2028/;', '\u2029/g;'].entries()) {
        example('regex-stop-' + i + '-' + j, 'const r = /' + body + tail, 1)
      }
    }
    const jsxIdentifiers = ['C', 'this', 'this-x', 'this-', 'data-id', 'a--b', 'δ-𝒜', 'A-7', 'x-́', 'a-$',
      'class', 'enum', 'import', 'return', 'await', 'default', 'new', 'if', '#x', '#x-y', '#𝒜', '#x-7']
    for (const [i, id] of jsxIdentifiers.entries()) {
      for (const [j, frame] of ['<~/>', '<~></~>', '<a ~/>', '<~:v/>', '<a:~/>', '<a ~:v/>',
        '<a x:~={v}/>', '<~.X/>', '<~<T>/>'].entries()) {
        example('jsx-name-' + i + '-' + j, 'const x = ' + frame.replaceAll('~', id) + ';', 0, '.tsx')
      }
    }
    const dotNames = ['a', 'this', 'A.B', 'class.if', 'this.foo', 'δ.𝒜', 'new.return', '\nnext',
      ' A', 'default', 'namespace', '/*c*/x', '#x', 'a.#x', 'a-b', 'x-', 'a.b-c', 'a:foo', '', '.a',
      '   ', '\nb c', '\nclass if', '9', '#x-y']
    for (const [i, id] of dotNames.entries()) {
      for (const [j, head] of ['this', 'Ab', 'a-b', '#x'].entries()) {
        example('jsx-dot-' + i + '-' + j, 'const x = <' + head + '.' + id + '/>;', Number(i >= 12), '.tsx')
      }
    }
    const letterEscapes = ['0061', '03B1', '{61}', '{000000061}', '{1D49C}', '00E1', '0030', '200C',
      '0301', '{200D}', '0000', 'D800', '{DFFF}', '{110000}', '{10FFFF}', '{}', '{x}', '0g', '', '{61', '123']
    for (const [i, text] of letterEscapes.entries()) {
      for (const [j, frame] of ['const ~ = 1;', 'const a~ = 1;', 'let x = o.~;', 'let x = o.#~;'].entries()) {
        example('escaped-name-' + i + '-' + j, frame.replace('~', '\\u' + text), Number(i >= (j === 1 ? 10 : 6)))
      }
    }
    for (const [i, source] of ['if', 'constructor', 'namespace', 'x', 'identifier123', 'é', '#tag', 'a\\u0062'].entries()) {
      for (const [j, tail] of ['\\', '\\u', '\\u0000', '\\u{20}', '\\u{110000}'].entries()) {
        example('name-boundary-' + i + '-' + j, 'obj.' + source + tail, 1)
      }
    }
    for (const [i, head] of ['\\u0069', '\\u{69}', 'i\\u006e', '\\u0061'].entries()) {
      for (const [j, middle] of ['', 'x', 'wa', 'abcdefghijklmnop', 'é', '𐐀'].entries()) {
        for (const [k, end] of ['\\u0066', '\\u{66}', '\\u{69}t', '\\u{74}erface', '\\u{61}'].entries()) {
          example('keyword-escape-' + i + '-' + j + '-' + k, 'obj.' + head + middle + end + ';', 0)
        }
      }
    }
    for (const [i, source] of [
      'constr\\u{75}ctor', 'constructo\\u0072', 'cons\\u0074ru\\u0063tor', 'a\\u{100}', 'bo\\u{10000}',
      '\\u{61}bcdefghijkl', '\\u{61}bcdefghijklm', 'abcdefghijkl\\u{61}', 'abcdefghijk\\u{61}',
      '\\u0069abcdefghijkl\\u0066', '\\u0069abcdefghijk\\u0066', '\\u0069abcdefghij\\u0066',
      '\\u0061wa\\u0069t', '\\u0061wa\\u{69}t', 'a\\u0077x\\u{61}it', 'co\\u006e\\u0073x\\u{74}ructor'
    ].entries()) {
      example('keyword-length-' + i, 'obj.' + source + ';', 0)
    }
    const keywordUses = [
      ['const \\u0061sync = 1;', 'const x={\\u0069f:1};', 'x.\\u0063lass;', 'type T = \\u0061sync;',
        'const x = \\u0061sync;', 'let x = {\\u0069f(){}};', 'const x={\\u0074rue: false};',
        'x.\\u{69}mport()', 'export {x as \\u0063lass};', 'import {\\u0069f as x} from "m";',
        'interface T { \\u0076oid: number }', 'type T = A.\\u0073tring;', 'const x = o?.\\u0072eturn;'],
      ['const x=\\u0074rue;', '\\u0063onst x = 1;', 'const f=\\u0061sync x=>x;', 'const x={\\u0061sync f(){}}',
        '\\u0069f (x) {}', 'type T = \\u0073tring;', 'type T = \\u0061ny;', 'x \\u0061s T;',
        'const x = \\u006eull;', 'function* f(){\\u0079ield x;}', 'class X { \\u0070ublic x; }',
        '\\u0065xport {\\u0061s as \\u0063lass};', '\\u{63}onst y = \\u006eull;', 'const π=tr\\u{75}e;',
        'function f(){ret\\u0075rn x;}', 'i\\u0066 (', 'const x = \\u0066alse + ;', 'let x = n\\u0065w F();',
        'const x = t\\u0068is;', 'async function f(){aw\\u0061it x;}', 'x \\u0069n o;',
        'cl\\u0061ss C {}', 'type T = \\u006beyof U;', 'type T = t\\u0079peof U;']
    ]
    for (const ext of ['.ts', '.tsx']) {
      for (const [status, rows] of keywordUses.entries()) {
        for (const [i, source] of rows.entries()) example('keyword-role-' + status + '-' + i, source, status, ext)
      }
    }
    const escapeEndings = ['', ' ', 'g', '}', 'g}', 'x', '\\u0061', '\n', ' + 1;', ';', '/*c*/;', '\\u{61']
    for (const [i, head] of ['let ', 'let v', 'a.', 'a.#', 'let x = '].entries()) {
      for (const [j, tail] of escapeEndings.entries()) {
        example('escape-tail-' + i + '-' + j, head + '\\u{61' + tail, Number(j !== 3))
      }
    }
    const jsxEscaped = ['\\u0061', 'a\\u0062', '\\u{61}', 'b\\u{62}', 'a-\\u0061', 'a-\\u0030', '\\u0074his',
      'x-\\u{1D49C}', '#\\u0061', '#a\\u0062', '#a-\\u0061', 'a-\\u002d', '-x', '9x']
    for (const [i, id] of jsxEscaped.entries()) {
      for (const [j, frame] of ['<a ~/>', '<a:~/>', '<a ~:v/>', '<a x:~={v}/>', '<a.~/>'].entries()) {
        example('jsx-escape-' + i + '-' + j, 'const x = ' + frame.replace('~', id) + ';', 1, '.tsx')
      }
    }
    const escapedTags = ['\\u0061', 'a\\u0062', '\\u{61}', 'b\\u{62}', 'a-\\u0061', 'a-\\u0030', '\\u0074his',
      'x-\\u{1D49C}', '#\\u0061', '#a\\u0062', '#a-\\u0061', 'a-\\u002d', 'a-\\u{61', 'a-\\u{61g',
      'a-\\u{110000}', '\\u{61', 'a.\\u{61', 'this-\\u0061']
    for (const [i, id] of escapedTags.entries()) {
      example('jsx-head-escape-' + i, 'const x = <' + id + '/>;', 1, '.tsx')
    }
    for (const [i, id] of ['9n', '012', '0x', '1__0', "'no", '/*', '€', '\\u002d', '@', '9e_'].entries()) {
      example('jsx-attr-name-' + i, 'const x = <C ' + id + '/>;', 1, '.tsx')
    }
    const tagPaths = ['X.Y.Z', '#a.B.C', 'a:foo-bar', 'this:default', 'this.if.this', 'namespace.class',
      'a.$._', 'a-b.c.d', 'a:', 'a..b', 'X.Y.', 'X.#z', 'X.Y.#z', 'a:b.c', 'a:b:c', 'a.b:c', 'a.b-c',
      'a.9x', 'a.\\u0061', 'A . #x', 'A.\nC D', 'A .\nB .\nC']
    for (const [i, id] of tagPaths.entries()) {
      for (const [j, end] of ['/>;', ' x={foo}/>;', ' {...x,y}/>;'].entries()) {
        example('jsx-path-' + i + '-' + j, 'const x = <' + id + end, Number((i >= 8 && i < 21) || (i === 21 && j === 1)), '.tsx')
      }
    }
    const invalidAttrValues = ['foo', 'true', 'null', 'this', 'class', 'enum', '#x', '123', '1_2n', '0x', '1e', '1_', '1__0',
      '0b2', '01', '00n', '1.0n', '(x)', '=>', '\x60lit\x60', '\x60bad', '/* bad', '/re/', '@x', '&foo;', '']
    const attrValues = [...invalidAttrValues, '{}', '{x,y}', '{/*c*/}', '<B/>', '<B<X>/>', '<></>', '<B>{a}</B>', "'v'", '"text"']
    for (const [i, value] of attrValues.entries()) {
      for (const [j, key] of ['a=', 'a:b = ', 'a a {...x} y-z='].entries()) {
        example('jsx-initializer-' + i + '-' + j, 'const x = <A ' + key + value + '/>;', Number(i < invalidAttrValues.length), '.tsx')
      }
    }
    for (const [i, token] of [...invalidAttrValues, '{}'].entries()) {
      example('jsx-ellipsis-' + i, 'const x = <A {' + token + '}/>;', 1, '.tsx')
    }
    for (const [i, start] of ['<A {', '<A {...', '<A x={'].entries()) {
      for (const [j, tail] of ['', ' ', '  /*', '/*c*/', '//x', ' \n', '   /*c*/\n'].entries()) {
        example('jsx-empty-' + i + '-' + j, 'const x = ' + start + tail, 1, '.tsx')
      }
    }
    const spacePoints = [9, 10, 11, 12, 13, 32, 133, 160, 5760, ...Array.from({ length: 12 }, (_, i) => 8192 + i),
      8232, 8233, 8239, 8287, 12288, 65279]
    for (const cp of spacePoints) {
      const blank = String.fromCodePoint(cp)
      for (const [i, body] of [blank, blank.repeat(3), ' \t' + blank, blank + ' \u0085', '\u0085' + blank + '\t',
        '\r' + blank, '\u2029 ' + blank + '\u3000', ' ' + blank + '𐐷'].entries()) {
        example('scanner-space-' + cp + '-' + i, 'var' + body + 'x = 0;', 0)
      }
    }
    for (const cp of spacePoints) {
      const blank = String.fromCodePoint(cp)
      for (const [j, word] of ['//hi', '/*c*/tail', '//a\n  b', '/*', '𐐷', '', '  \t ', '\u0085 /*c*/'].entries()) {
        example('jsx-text-space-' + cp + '-' + j, 'const x = <A>' + blank + word + '</A>;', 0, '.tsx')
      }
    }
    const rawText = ['a', '\n', '   ', '//abc', '/*c*/tail', '\u2028#', '&gt; &rbrace; ', '😀', 'α/β ', 'a\u0085',
      '\x60s\x60', '"', "'", ']', '[]', 'a>y}', '}y>', '>', '}', '/*>*/', '//}', 'a\n>>>>>>> theirs', 'a\n}   ',
      '💡>\u2028}', 'a\n<<<<<<< head\n', '}\n<<<<<<< head\n', 't}\n<<<<<<< head\n']
    for (const [i, body] of rawText.entries()) {
      for (const [j, pair] of [['<A>', '</A>'], ['<>', '</>'], ['<A>{x}', '</A>'], ['<B><X/>', '{q}</B>']].entries()) {
        example('jsx-text-' + i + '-' + j, 'const x = ' + pair[0] + body + pair[1] + ';', Number(i >= 15), '.tsx')
      }
    }
    for (const [i, head] of ['<A>', '< A >', '<>', '< >', '<A.B>', '<a:b>', '<A>{x}', '<>{x}'].entries()) {
      for (const [j, text] of ['', ' ', '\n', 'hello', 'a>y}', '}', '>', '/*', '//', '𐐷}', '\u2029 x >'].entries()) {
        example('jsx-text-eof-' + i + '-' + j, 'const x = ' + head + text, 1, '.tsx')
      }
    }
    for (const [i, head] of ['<A>', '<>', '<A.B>', '<A><B>', '<><B>', '<A><>'].entries()) {
      for (const [j, body] of ['{', '{...', '{x', '{x+', '{x + 1', '{a,b', '{x,y + ', '{x /*c*/', '{x /*', '{//', '{/foo', '{"</A>"'].entries()) {
        for (const [k, tail] of ['', ' ', ' \n'].entries()) {
          example('jsx-child-eof-' + i + '-' + j + '-' + k, 'const x = ' + head + body + tail, 1, '.tsx')
        }
      }
    }
    for (const [i, id] of ['A', 'this', 'A . X', 'a:foo', 'this.Y', 'A.B.C', '𝒜.β', 'x-y', 'this:foo', '#a.B'].entries()) {
      for (const [j, end] of [' A', 'A ', ' /*c*/ A', ' this', 'A.X', 'A . X', 'A/*1*/.X', 'a : foo', 'a:foo', 'this . Y', 'A.B .C',
        '𝒜 . β', 'x-y', 'x-z', 'this : foo', '#a.B', '#A.B', 'A:X', 'A.X.Y', 'A.B', 'A.B.D', 'A.𝒜', 'A.β'].entries()) {
        const same = id.replaceAll(' ', '') === end.replace('/*c*/', '').replace('/*1*/', '').replaceAll(' ', '')
        example('jsx-close-' + i + '-' + j, 'const x = <' + id + ' x={1}>ok</' + end + '>;', Number(!same), '.tsx')
      }
    }
    for (const [i, pair] of [['<A>', 'A'], ['<>', '']].entries()) {
      for (const [j, head] of ['', ' ', '/*c*/ ', ' /*c*/', '\n', '//t\n', '\t', '  \n/*c*/'].entries()) {
        for (const [k, end] of [pair[1] + '>', 'Y>', '*c*/A>', '/', '', 'A/>'].entries()) {
          example('jsx-slash-' + i + '-' + j + '-' + k, 'const x = ' + pair[0] + 'x</' + head + end, Number(k > 0), '.tsx')
        }
      }
    }
    for (const [i, id] of ['.', '9', '#x', 'A.', 'A.#x', 'Z.', 'Z..A', 'a:9', 'a:', 'a::b', 'X.Y.', 'A.:',
      'A. /*c*/', 'A.#', '*', '@', 'a: #p', 'A. this.'].entries()) {
      for (const [j, before] of ['', ' ', ' /*c*/'].entries()) {
        example('jsx-close-error-' + i + '-' + j, 'const x = <A></' + before + id + '>;', 1, '.tsx')
      }
    }
    for (const [i, role] of ['import', 'export'].entries()) {
      const both = ['type', 'type as', 'type as as', 'type as as as', 'type as x', 'type as as x',
        'type #x', 'type #x as y', 'type as #x', 'type as as #x', 'type "k" as #x', 'type\nas /*c*/ #y',
        'type\n#x', 'type /*c*/ as\nas\n#x', 'type default as #x', 'type as as await', 'type as as yield',
        'type as as from', 'type as from', 'type as as type', 'type type', 'type type as type']
      const exported = ['type as "x"', 'type "x"', 'type as as "x"', 'type default', 'type as default',
        'type as as default', 'type #x as "y"', 'type #x as default']
      const neither = ['type as 1', 'type as ;', 'type as [', 'type as as 1', 'type as as !', 'type as as #x y']
      for (const [j, specifier] of [...both, ...exported, ...neither].entries()) {
        const bad = j >= both.length + (role === 'export' ? exported.length : 0)
        example('type-specifier-' + i + '-' + j, role + ' { ' + specifier + ' } from "m";', Number(bad))
      }
    }
    for (const [i, fn] of ['', 'async function f(){', 'function* f(){', 'async function* f(){'].entries()) {
      for (const [j, word] of ['await', 'yield'].entries()) {
        for (const [k, roles] of ['import', 'export'].entries()) {
          for (const [l, spec] of [word, 'type ' + word, 'x as ' + word, 'type as as ' + word, 'type x as ' + word, word + ' as #x', 'type ' + word + ' as #x'].entries()) {
            const invalid = k === 0 && l < 5 && (j === 0 ? fn.includes('async') : fn.includes('*'))
            const body = roles + ' { ' + spec + ' } from "m";'
            example('import-binding-' + [i, j, k, l].join('-'), fn + body + (fn ? '}' : ''), Number(invalid))
          }
        }
      }
    }
    for (const [i, form] of ['import', 'export'].entries()) {
      for (const [j, body] of ['from "m";', 'a, from "m";', 'x as   ', 'x as // eof', 'x as   }', 'x as /*c*/ ', 'type x as \n ', 'type from "m";', 'x as from "m";', '1 }', ',x}', 'a b}', 'a, b c}', 'a,,}', 'x as {},', 'x as "y" as z }'].entries()) {
        example('specifier-unfinished-' + i + '-' + j, form + ' { ' + body, 1)
      }
    }
    for (const [i, head] of ['import', 'import type', 'import d,', 'export', 'export type'].entries()) {
      const valid = ['', 'a,', 'a, b', 'a, b,', 'type #x, y as #z,', 'type as, type as as, type as as as',
        '"s" as t, default as x', 'x as from, from as as, type as #x,', 'a, /*c*/ b,\n#q']
      const invalid = [',', 'a b', 'a, b c', 'a,,b', 'a, type #x b', 'x as from, from "m"', 'a, x as', 'a, @']
      for (const [j, body] of valid.concat(invalid).entries()) {
        example('specifier-list-' + i + '-' + j, head + ' { ' + body + ' } from "m";', Number(j >= valid.length))
      }
    }
    for (const [i, head] of ['import x from ', 'import * as y from ', 'import {x} from ',
      'export * from ', 'export * as n from ', 'export {x} from '].entries()) {
      const valid = ['"m"', 'x', 'm,n', 'f(x,y),z', '(m,n)', 'm + s', 'x ? y : z', '`m`',
        '"m" with {type:"json"}', 'm,n with {type:"json"}', 'm,n assert { x: f(1) }', 'm\nassert(x)']
      const invalid = ['', '"m"+s', '"m",n', 'x,', 'm,n,', 'x ? y', 'm with', 'x assert { y }', 'm with {type:}']
      for (const [j, body] of valid.concat(invalid).entries()) {
        example('module-source-' + i + '-' + j, head + body + ';', Number(j >= valid.length))
      }
    }
    for (const [i, head] of ['import a = require(', 'import type b = require('].entries()) {
      const valid = ['"m"', 'x', 'm,n', 'f(x,y),z', '(m,n)', 'm + s', 'x ? y : z', '`m`', 'm, n, x', '(m + s)', '("m", s)']
      const invalid = ['', '"m"+s', '"m",n', 'x,', 'm,n,', 'x ? y', 'm with', 'x assert { y }', 'm with {type:}']
      for (const [j, body] of valid.concat(invalid).entries()) {
        example('require-source-' + i + '-' + j, head + body + ');', Number(j >= valid.length))
      }
    }
    for (const [i, head] of ['import "m"', 'import x from f(), y', 'export * from "m"', 'export {x} from y'].entries()) {
      for (const [j, key] of ['with', 'assert'].entries()) {
        for (const [k, suffix] of [' {}', ' {x: f(1)}', ' {type: "json", "k": [1],}', ' {k: <A>v}', ' {k:}', ' {x}', ' {', ' {x: f(1),'].entries()) {
          example('module-options-' + [i, j, k].join('-'), head + ' /*c*/ ' + key + suffix + ';', Number(k >= 4))
        }
        for (const [k, gap] of ['\n', '\r\n', '/*\n*/', '\u2028', '\u2029'].entries()) {
          const body = key === 'assert' ? '(1);' : '(x) {}'
          example('module-break-' + [i, j, k].join('-'), head + gap + key + body, 0)
        }
      }
    }
    for (const [i, head] of ['import X = ', 'import type X = ', 'export import X = '].entries()) {
      const valid = ['require("m");', 'require(a,b);', 'require;', 'require.foo;', 'require.foo.bar;', 'x.y;', 'z', 'type.from;', 'x\ny;']
      const invalid = ['', 'require(', 'require(x', 'require(y) foo', 'require(,);', 'require("") foo;', 'require("m"+s);', 'x.;', 'x. #z;', 'x.<T>;', 'if;', '#x;', 'x.default;', 'require.class;', 'require\n(1,);']
      for (const [j, value] of valid.concat(invalid).entries()) {
        example('import-alias-' + i + '-' + j, head + value, Number(j >= valid.length))
      }
    }
    for (const [i, role] of ['type', 'defer'].entries()) {
      const both = ['from "m"', 'from from "m"', 'x from "m"', '{x} from "m"', '* as x from "m"',
        ', {x} from "m"', 'x, {y} from "m"', 'as from "m"', '= require("m")', 'type from "m"', 'defer from "m"',
        '/*p*/ from /*c*/ "m"', '\nfrom /*c*/ from "m"', '/*p*/ {type x} from "m"', 'yield from "m"', 'await from "m"']
      const typeOnly = ['from = require("m")', 'x = require("m")', 'x = y', 'from x']
      const deferred = ['"m"', 'from, {x} from "m"', 'class C{}', '() => x', 'true', 'true,false']
      const neither = ['', 'from', 'class from "m"', 'x,', ', y from "m"', 'x from', 'x =', 'x, y']
      const valid = both.concat(role === 'type' ? typeOnly : deferred)
      const invalid = neither.concat(role === 'type' ? deferred : typeOnly)
      for (const [j, tail] of valid.concat(invalid).entries()) {
        example('import-phase-' + i + '-' + j, 'import ' + role + ' ' + tail + ';', Number(j >= valid.length))
      }
    }
    for (const [i, tail] of ['true', 'true,false', 'default from "m"', 'x', 'class from "m"'].entries()) {
      example('import-ordinary-' + i, 'import ' + tail + ';', Number(i >= 2))
    }
    for (const [i, head] of ['import ', 'import d, ', 'import type ', 'import defer '].entries()) {
      const valid = ['x', 'type', 'from', 'as', 'yield', 'await', 'require', 'defer', 'override', 'x /*c*/']
      const invalid = ['break', 'class', 'super', 'default', 'export', 'new', 'true', 'this', '#x', '"x"', '...', '1', 'x.y']
      for (const [j, value] of valid.concat(invalid).entries()) {
        example('namespace-import-' + i + '-' + j, head + '* as ' + value + ' from "m";', Number(j >= valid.length))
      }
      for (const [j, tail] of ['*', '* foo', '* as', '* as  ', '* as // eof', '* as \n', '* as x'].entries()) {
        example('namespace-import-eof-' + i + '-' + j, head + tail, 1)
      }
    }
    for (const [i, fn] of ['async function f(){', 'function* f(){', 'async function* f(){'].entries()) {
      for (const [j, word] of ['await', 'yield'].entries()) {
        const bad = j === 0 ? fn.includes('async') : fn.includes('*')
        example('namespace-import-context-' + i + '-' + j, fn + 'import * as ' + word + ' from "m";}', Number(bad))
      }
    }
    for (const [i, clause] of ['', 'defer ', 'x from ', 'type x from ', 'type from ', 'defer x from ', 'x, {type y} from ',
      'type {x} from ', 'defer {x} from ', 'defer * as x from ', 'type * as x from ', 'defer from from '].entries()) {
      const positive = ['"m";', '"m"\nfoo();', '"m" with {type:"json"};', '"m" assert {x: f(1)};']
      const negative = ['"m" with {x:};', '"m" x;', '"m" + 1;', '"m" assert']
      for (const [j, source] of positive.concat(negative).entries()) {
        example('import-path-' + i + '-' + j, 'import ' + clause + source, Number(j >= positive.length))
      }
    }
    for (const [i, head] of ['export * as ', 'export type * as ', 'export as namespace '].entries()) {
      const both = ['A', 'type', 'async', 'from', 'await', 'yield', 'defer', 'require', 'as']
      const reexports = ['default', 'new', 'class', 'true', 'if', '#x', '"foo"']
      const invalid = ['123', '.', '@', 'a.b', 'a:', 'a()', 'x as y']
      for (const [j, value] of both.concat(reexports, invalid).entries()) {
        const bad = j >= both.length + (i < 2 ? reexports.length : 0)
        example('export-namespace-' + i + '-' + j, head + value + (i < 2 ? ' from "m";' : ';'), Number(bad))
      }
      for (const [j, tail] of ['', ' ', '\n', '/*c*/', '// eof'].entries()) {
        example('export-ns-eof-' + i + '-' + j, head + tail, 1)
      }
    }
    for (const [i, head] of ['export default ', 'export = ', 'export * from ', 'export type * from ', 'export {x} from ',
      'export type {x} from ', 'export * as n from '].entries()) {
      const positive = ['await(x)', 'await x', 'await (x + y)', 'await await x', 'foo(await (1))', '() => await(x)']
      const negative = ['await', 'await +', 'await .x', '(await)', 'x ? await : z']
      for (const [j, value] of positive.concat(negative).entries()) {
        example('export-async-' + i + '-' + j, head + value + ';', Number(j >= positive.length))
      }
    }
    for (const [i, head] of ['export * from "m"', 'export {x} from x'].entries()) {
      for (const [j, value] of ['await(x)', 'f(await x)', 'await', 'await+'].entries()) {
        example('export-attribute-await-' + i + '-' + j, head + ' with { x: ' + value + ' };', Number(j >= 2))
      }
    }
    for (const [i, head] of ['export ', 'export type '].entries()) {
      const positive = ['{x}', '{type x}', '{x} from "m"', '* from "m"', '* as "k" from "m"', '{x} from m,n',
        '* from "m"\nfoo()', '{x} from "m" with {type:"json"}']
      const negative = ['*', '* foo', '* as ns', '* as ns "m"', '* from', '{x} "m"', '{x} from', '{x} from "m" x']
      for (const [j, value] of positive.concat(negative).entries()) {
        example('export-form-' + i + '-' + j, head + value + ';', Number(j >= positive.length))
      }
    }
    for (const [i, head] of ['@d', '@d export @b', 'export @a', '@a @b @c'].entries()) {
      for (const [j, mod] of ['in', 'override', 'out', 'async', 'abstract', 'public', 'private', 'readonly', 'declare', 'static'].entries()) {
        for (const [k, gap] of [' ', '/*body*/ ', '\n', '/*\n*/'].entries()) {
          example('decorated-prefix-' + i + '-' + j + '-' + k, head + ' ' + mod + gap + 'class C {}', Number(k >= 2 && j !== 9))
        }
      }
      for (const [j, tail] of ['x;', '{}', ';', 'abstract;', 'static static class C {}', 'export @c class C {}', 'namespace {}', 'module {}'].entries()) {
        example('decorated-stop-' + i + '-' + j, head + ' ' + tail, Number(j !== 5 || i === 1 || i === 2))
      }
    }
    for (const [i, gap] of [' ', '/*x*/ ', '\n', '/*\n*/'].entries()) {
      for (const [j, tail] of ['async', 'abstract', 'async;', 'abstract;', 'abstract class C {}', 'async function f() {}'].entries()) {
        example('default-prefix-' + i + '-' + j, 'export default' + gap + tail.replace(' ', gap), 0)
      }
    }
    for (const [i, mod] of ['declare', 'export', 'static', 'declare static', 'abstract', 'readonly'].entries()) {
      for (const [j, tail] of ['defer X;', 'defer as;', 'defer yield;', 'defer\nX;', 'static static class C {}'].entries()) {
        example('modifier-end-' + i + '-' + j, mod + ' ' + tail, Number(j !== 3 || i !== 0))
      }
    }
    for (const [i, text] of [
      '0n;', '1n;', '0x1n;', '0o1n;', '0b1n;', '1_000n;', '.2;', '3e4;', '0.5e+2;'
    ].entries()) example('numeric-tail-ok-' + i, text, 0)
    for (const [i, text] of [
      '1nn;', '0nn;', '1_000nn;', '1nnn;', '1na;', '1e2n;', '1e2nn;', '1.e1n;', '1.2n;', '.3n;',
      '0x1nn;', '0o1nn;', '0b1nn;', '01n;', '08n;', '1π;', '1nπ;', '1_0x;', '1n\\u0061;',
      '1a\\u{61;', '1.2n\\u{61;', '1π\\u{61', '1nq\\u{61', '1e+nn;', '1_n;', '1_.2n;',
      '1e+n;', '1.0_e2n;', '0_1nn;', '1_0.0_1n;', '1.2n\\u0061;'
    ].entries()) example('numeric-tail-error-' + i, text, 1)
    for (const [j, start] of ['1.2n', '1e2n', '1nn'].entries()) {
      for (const [i, escape] of [
        '\\u{61}', 'xx\\u{61}', 'π\\u{61}', '\\u{1D400}', '\\u0061', '\\u{61}x', '\\u{61}\\u{62}',
        '\\u0061\\u{62}', '\\u{61}\\u0062', '\\u{30}', '\\u{2D}', '\\u{61', '\\u{', 'x\\u{0}'
      ].entries()) example('numeric-escape-' + j + '-' + i, start + escape + ';', 1)
    }
    for (const [i, text] of [
      '00', '07', '070', '00.5', '01n', '01e2', '01_3', '00n;', '0778', '0009;', '08', '08n',
      '08_', '08.5', '08e2', '08.0e2', '08.1_', '08._1', '08.0__2', '08e', '08e+', '08e_', '08.e+n',
      '008.0_1', '008e+9', '09.1n', '09.1__0n', '08e2n', '08a', '-08'
    ].entries()) example('leading-zero-' + i, text, 1)
    for (const [i, op] of ['++', '--'].entries()) {
      const operands = ['x', 'x.y', 'a[b]', '(x++)', '(++x)', 'a()', 'new A()', 'x!', 'x ** y', '\nx']
      const invalid = ['x++', 'x--', '++x', '--x', '+x', '-x', '!x', '~x', 'typeof x', 'void x', 'delete x.y', '<T>x']
      for (const [j, value] of [...operands, ...invalid].entries()) {
        example('update-' + i + '-' + j, 'x = ' + op + ' ' + value + ';', Number(j >= operands.length))
      }
    }
    const yieldBodies = [
      ['for (yield in obj) ;', 'for (x = yield in y) ;', 'for (var x = yield in xs) ;',
        'for (yield /* gap */ in obj) ;', 'for (yield\nin obj) ;', 'for (yield of in xs) ;',
        'yield import("m");', 'yield import.meta;', 'yield @d class {};', 'yield of;',
        'yield* [1];', 'yield ++x;', 'yield (x in xs);', 'yield\nreturn;', 'yield /r/;', 'yield await;'],
      ['for (yield* in obj) ;', 'yield in obj;', 'yield ? x:y;', 'yield ...x;', 'yield import foo;',
        'yield = 2;', 'yield ?;', 'yield >> x;', 'for(yield of xs);', 'yield ? a : b;', 'yield return;',
        'yield\nin obj;', 'yield break;', 'yield satisfies x;', 'yield import;', 'yield => x;']
    ]
    for (const ext of ['.ts', '.tsx']) {
      for (const [status, rows] of yieldBodies.entries()) {
        for (const [i, body] of rows.entries()) {
          example('yield-operand-' + status + '-' + i, 'function* f(){' + body + '}', status, ext)
        }
      }
    }
    example('yield-operand-assertion', 'function* f(){yield <number>x;}', 0)
    example('yield-operand-jsx', 'function* f(){yield <number>x;}', 1, '.tsx')
    const awaitPowers = [
      ['(await) ** y;', '(await.x) ** y;', '++await ** y;', 'await.x **= y;', 'await++ + y;', 'x ** await;'],
      ['await ** y;', 'x = await ** 2;', 'await.x ** y;', 'await++ ** y;', 'await-- ** y;',
        'await! ** y;', 'await(x) ** y;', 'await[1] ** y;', 'await\n** y;', '!!await ** y;']
    ]
    for (const ext of ['.ts', '.tsx']) {
      for (const [status, rows] of awaitPowers.entries()) {
        for (const [i, source] of rows.entries()) example('await-power-' + status + '-' + i, source, status, ext)
      }
    }
    const unaryPowers = [
      ['(!!x) ** y;', '(-!x) ** y;', '++x ** !!y;', 'x++ ** y;', 'type T<A extends ++x ** y> = A;'],
      ['!!x ** y;', '-~x ** y;', 'typeof !x ** y;', 'delete void x ** y;', 'x = ++x ** !y ** z;',
        '-(!!x ** y);', '!f(-x ** y);', 'type T<A extends ~-x ** y> = A;']
    ]
    for (const ext of ['.ts', '.tsx']) {
      for (const [status, rows] of unaryPowers.entries()) {
        for (const [i, source] of rows.entries()) example('outer-power-' + status + '-' + i, source, status, ext)
      }
    }
    example('power-assertion-outer', '<T>-x ** y;', 1)
    example('power-assertion-inner', '-<T>x ** y;', 1)
    example('power-assertion-grouped', '(<T>-x) ** y;', 0)
    example('power-tsx-prefix', '-<X/> ** y;', 1, '.tsx')
    example('power-tsx-update', '<X/> ** y;', 0, '.tsx')
    const constructorTargets = [
      'super', 'super()', 'super.x', 'super["x"]()', 'super!', 'super<T>', 'super<T>()',
      'new super', 'new super()', '(import("z"))', '(import.meta)', 'new.target', 'new.target.x', 'foo<T>()'
    ]
    const invalidTargets = ['import("z")', 'import<T>("z")', 'import.meta', 'import.x', 'new import.meta',
      'new import("z")', 'import', 'super<T>.x', 'super?.x', 'super?.()', 'super?.[0]', 'foo?.x', 'foo?.()']
    for (const [i, expr] of [...constructorTargets, ...invalidTargets].entries()) {
      example('constructor-target-' + i, 'x = new ' + expr + ';', Number(i >= constructorTargets.length))
    }
    for (const [i, expr] of ['super', 'super!', 'super?.x', 'import'].entries()) {
      example('constructor-control-' + i, 'x = ' + expr + ';', 1)
    }
    const jsxFollowers = ['.x', '[z]', '!', '?.x', '++', '--', '()', '`x`']
    const jsxValues = ['as T', 'satisfies T', '+ 1', '** 2', '&& <B/>', '? <B/> : <C/>', '=== 0']
    for (const [i, tag] of ['<A/>', '<A></A>', '<></>'].entries()) {
      for (const [j, tail] of jsxFollowers.entries()) {
        example('jsx-chain-' + i + '-' + j, 'x = ' + tag + tail + ';', 1, '.tsx')
        example('jsx-group-' + i + '-' + j, 'x = (' + tag + ')' + tail + ';', 0, '.tsx')
      }
      for (const [j, tail] of jsxValues.entries()) {
        example('jsx-infix-' + i + '-' + j, 'x = ' + tag + ' ' + tail + ';', 0, '.tsx')
      }
      for (const [j, prefix] of ['new ', '++', '--'].entries()) {
        example('jsx-target-' + i + '-' + j, 'x = ' + prefix + tag + ';', 1, '.tsx')
        example('jsx-paren-' + i + '-' + j, 'x = ' + prefix + '(' + tag + ');', 0, '.tsx')
      }
    }
    const tags = ['#foo/>', 'this/>', 'true/>', ' A/>', 'default/>', '></>', '/* c */A/>']
    const badTags = ['1/>', '@A/>', ' /A>', '/A>', '', '.', '<A/>>', '=A/>', '"A"/>', '!A/>', ' A.x.></A>']
    for (const [i, tag] of [...tags, ...badTags].entries()) {
      example('jsx-opener-' + i, 'x = <' + tag + ';', Number(i >= tags.length), '.tsx')
    }
    const markerCases = ['\ufffd', '\ufffdtext', 'a;\ufffdx', '\ufeff  \ufffd\r\n', 'x; //y\n\ufffd',
      '01;\ufffd', '\ufffc', '\ufffe', '\uffff', '\\uFFFDx']
    markerCases.forEach((s, i) => example('nontext-error-' + i, s, 1))
    const markerText = ['//\ufffd', '/*\ufffd*/', '"\ufffd"', '/\ufffd/', '`a${1}\ufffd`', '/x[\ufffd]/.test(s)']
    markerText.forEach((s, i) => example('nontext-quoted-' + i, s, 0))
    example('nontext-jsx', '<A>\ufffdx</A>', 0, '.tsx')
    const markerPriority = ['x\ufffd', 'x;01;\ufffd', 'x; 01\ufffd', 'let\ufffd', 'let x = 1\ufffd',
      'let x; y\ufffd', 'x;0_1;\ufffd', 'x;00;\ufffd', '\n -01;\ufffd', '01; x;\ufffd']
    markerPriority.forEach((s, i) => example('nontext-order-' + i, s, 1))
    const headers = [
      'function f', 'async function f', 'function* f', 'async function* f', 'export function f',
      'export default async function f', 'export function* f', 'export default async function* f',
      'x = function f', 'x = async function* f'
    ]
    headers.forEach((head, i) => {
      for (const word of ['await', 'yield']) {
        const active = Number(head.includes(word === 'await' ? 'async ' : 'function*'))
        const exported = Number(head.startsWith('export ') && word === 'await')
        const key = 'function-context-' + i + '-' + word
        example(key + '-type', head + '<' + word + '>() {}', 0)
        example(key + '-default', head + '(x = ' + word + '()) {}', active)
        example(key + '-predicate', head + '(x: T): ' + word + ' is T {}', exported)
        example(key + '-call', head + '() { ' + word + '(); }', active)
        example(key + '-bare', head + '() { ' + word + '; }', word === 'await' ? active : 0)
      }
    })
    const functions = ['function', 'export default function', 'x = function']
    functions.forEach((head, mode) => {
      for (let k = kinds.FirstKeyword; k <= kinds.LastKeyword; k++) {
        example('function-identifier-' + mode + '-' + k, head + ' ' + ts.tokenToString(k) + '() {}',
          Number(k <= kinds.LastReservedWord))
      }
      for (const [j, name] of ['', 'f', '#x', '123', '"x"', '{}', '[]'].entries()) {
        for (const [i, star] of [' ', '*'].entries()) {
          example('function-star-' + mode + '-' + j + '-' + i, head + star + name + '() {}',
            Number(j >= 2 || (j === 0 && mode === 0)))
        }
      }
    })
    const methodHeads = ['m()', '*gen()', 'async m()', 'm<T>(): T', 'get x()', 'set x(v)', 'get x<T>(): T']
    const methodTails = [' {}', '\n{}', ';', '', '\n', ',', ';\n,', '\n,', ' = 0', ' #', ' 1__2', ' "bad']
    methodHeads.forEach((head, i) => {
      methodTails.forEach((tail, j) => {
        example('literal-method-' + i + '-' + j, 'const o = { ' + head + tail + ' };', Number(j === 5 || j >= 8))
        example('class-method-' + i + '-' + j, 'class C { ' + head + tail + ' }', Number(j >= 5))
      })
    })
    for (const [i, word] of ['function f()', 'function* f()', 'async function f()'].entries()) {
      for (const [j, tail] of [' {}', '\n{}', ';', '', '\n', ' = 0', ' 1__2'].entries()) {
        example('function-end-' + i + '-' + j, word + tail, Number(j >= 5))
        example('expression-end-' + i + '-' + j, 'x = ' + word + tail, Number(j >= 2))
      }
    }
    example('decorator-object-invalid', '@{@x a:1} class C {}', 1)
    example('decorator-parameter-nested', '@function(@function(@d a){} x){} class C {}', 0)
    const delimiters = [['[', ']'], ['f(', ')'], ['new F(', ')'], ['{', '}']]
    const invalidItems = [
      '?.x', '?', ':', '=>', '=', '+=', '/=', '%=', '&&=', ';', 'return', 'const', 'class', 'if',
      'throw', 'break', 'var', 'function', 'extends', 'try', 'catch', 'export', 'finally', 'default'
    ]
    delimiters.forEach(([start, end], i) => {
      for (const prefix of ['', 'a,']) {
        const key = 'item-' + i + '-' + prefix.length + '-'
        invalidItems.forEach((value, j) => {
          example(key + j, 'x = ' + start + prefix + value + end + ';', 1)
        })
        const values = i === 3 ? ['...a in b', 'a: a in b', 'a = a in b', '...(a in b)', '[a in b]: 1'] :
          ['...a in b', 'a in b', 'a = a in b', '...(a in b)', '(a in b)']
        values.forEach((value, j) => {
          const expr = start + prefix + value + end
          const blocked = (i === 0 && j < 3) || (i === 3 && j === 0)
          example('in-' + key + j, 'for (const x = ' + expr + ';;) {}', Number(blocked))
          example('free-' + key + j, 'x = ' + expr + ';', 0)
        })
      }
    })
    for (const ext of ['.ts', '.tsx']) {
      const tails = ['\n[x]()', '/*\n*/[x]<U>(y)', '\n[]', '\n[x]?.()', '\n[x].d(v)']
      for (const prefix of ['f', 'new f']) {
        for (const [t, angle] of ['<T>', '<T,U>', '<V<W>>', '<T,>', ' /* a */ <T>'].entries()) {
          tails.forEach((suffix, j) => {
            const bad = suffix === '\n[]' || (prefix === 'new f' && suffix.includes('?.'))
            example('index-' + prefix.length + '-' + t + '-' + j, 'x = ' + prefix + angle + suffix + ';', Number(bad), ext)
          })
        }
      }
      const controls = [
        'new new A<T>\n[x]();', 'new A<T>()\n[x]();', 'new A<T>[x]();',
        'class C { @new A<T>\n[x]() {} }', 'class C { @new A<T>\n[x]: T }',
        'class C { @(new A<T>\n[x]()) foo() {} }'
      ]
      controls.forEach((s, j) => example('index-control-' + j, s, 0, ext))
    }
    for (const ext of ['.ts', '.tsx']) {
      const heads = [
        '(a)', 'async(a)', '(a, b)', '(a = x)', '([a])', '({a})', '(a /*b*/)',
        'k = (a)', 'h => (a)', 'q ? z : (a)', '(a) => (a)', 'h => async(a)'
      ]
      const tails = ['b', 'b : z', 'q ? x : y', 'q ? x : y : z', '{}', '{} : z', 'b +']
      heads.forEach((head, i) => {
        tails.forEach((tail, j) => {
          example('colon-arrow-' + i + '-' + j, 'x = c ? ' + head + ' : b => ' + tail + ';', Number(tail === 'b +'), ext)
        })
      })
      const definite = ['(a:T)', '()', '(...a)', '(a?)', '(h:T) => (a)']
      definite.forEach((head, i) => {
        const input = 'x = c ? ' + head + ' : b => b'
        example('colon-required-' + i, input + ';', 1, ext)
        example('colon-present-' + i, input + ' : z;', 0, ext)
      })
    }
    const instantiationTails = [
      ['.x', 1], ['.#p', 1], ['.', 1], ['?.x', 1], ['?.#p', 1], ['?.class', 1],
      ['?.\nname', 1], ['?.\n#private', 1], ['?.', 1], ['?.+3', 1], ['()?.x', 0],
      ['()[x]', 0], ['.x()', 1], ['?.()', 0], ['?.[a]', 0], ['?.<U>()', 0],
      ['?.0:1', 0], ['()', 0], ['[x]', 0], ['[x]()', 0], ['!', 1], ['!()', 1]
    ]
    for (const [prefix, constructor] of [['f', false], ['new f', true]]) {
      for (const [t, angle] of ['<T>', '<T,U>', '<V<W>>', '<T,>', ' /* a */ <T>'].entries()) {
        for (const [j, [suffix, bad]] of instantiationTails.entries()) {
          const optional = suffix.startsWith('?.') && !suffix.startsWith('?.0')
          const dangling = angle === '<T,>' && suffix.startsWith('[')
          const status = Number(bad || dangling || (constructor && optional))
          example('instantiated-' + constructor + '-' + t + '-' + j, 'x = ' + prefix + angle + suffix + ';', status)
        }
      }
    }
    const separators = [' ', '/* x */', '\n', '/*\n*/', '\r\n', '\u2028', '\u2029', '// c\n']
    separators.forEach((gap, i) => {
      const prefix = 'x = async' + gap + 'function'
      example('async-named-' + i, prefix + ' f() {};', 0)
      example('async-anonymous-' + i, prefix + '() {};', Number(i >= 2))
      example('async-group-' + i, 'x = (async' + gap + 'function f() {});', Number(i >= 2))
      for (const word of ['await', 'yield']) {
        for (const [j, operand] of ['#x', 'v', '42', '"text"'].entries()) {
          const key = 'operand-' + word + '-' + i + '-' + j
          example(key, 'x = ' + word + gap + operand + ';', 0)
        }
      }
    })
    for (const [mode, prefix, word] of [
      ['async', 'async function f()', 'await'], ['generator', 'function* f()', 'yield']
    ]) {
      for (const name of ['await', 'yield', 'v']) {
        example('new-' + mode + '-' + name, prefix + '{ x = new ' + name + '(); }', Number(name === word))
      }
    }
    for (const [i, tag] of ['in', 'out'].entries()) {
      for (const n of [1, 300]) {
        example('jsx-probe-' + i + '-' + n, 'x = <' + tag + " A='\\8'>(x: " + 'keyof '.repeat(n) + 'T)</' + tag + '>;', 0, '.tsx')
      }
      example('jsx-probe-block-' + i, 'x = <' + tag + " A='t'>(x){y}</" + tag + '>;', 0, '.tsx')
    }
    for (const [i, head] of ['T,', 'T extends object', 'T = string', 'const T,', 'const T extends {}', 'const T=string'].entries()) {
      for (const [j, prefix] of ['', 'async '].entries()) {
        for (const [k, end] of ['=>x', '', '=>'].entries()) {
          example('tsx-generic-' + i + '-' + j + '-' + k, 'const f = ' + prefix + '<' + head + '>(x:T)' + end + ';', Number(k > 0), '.tsx')
        }
      }
    }
    for (const [i, body] of ['<T extends/>', '<T extends></T>', '<T extends="yes"/>', '<T>(x){y}</T>', '<const T>(x){y}</const>'].entries()) {
      example('tsx-extends-' + i, 'const f = ' + body + ';', 0, '.tsx')
    }
    for (const ext of ['.ts', '.tsx']) {
      const wrappers = ['', 'function f()', 'async function f()', 'function* f()', 'async function* f()']
      for (const [site, scope] of wrappers.entries()) {
        for (const name of ['x', 'async', 'await', 'yield', 'type', 'defer']) {
          for (const prefix of ['', 'async ']) {
            const bad = name === 'yield' && scope.includes('*') || name === 'await' && scope.startsWith('async')
            const expr = 'x = ' + prefix + name + ' => d;'
            example('single-head-' + site + '-' + name + '-' + prefix.length,
              scope ? scope + '{' + expr + '}' : expr, Number(bad), ext)
          }
        }
      }
    }
    for (const ext of ['.ts', '.tsx']) {
      const tails = ['=> d', ' /*x*/ => d', '\n=> d', 'x => d', '(x) => d', 'async x => d', '*x => d']
      for (const [site, scope] of ['function* f()', 'async function* f()'].entries()) {
        for (const [position, prefix] of ['', 'a = ', 'return '].entries()) {
          tails.forEach((tail, j) => example('yield-arrow-' + site + '-' + position + '-' + j,
            scope + '{' + prefix + 'yield ' + tail + ';}', Number(j < 3), ext))
        }
      }
    }
    for (const ext of ['.ts', '.tsx']) {
      const heads = ['b', 'async', 'async b', 'async type', 'async await', 'async (b)', '(b)', 'async /*c*/ b']
      const seams = [' ', '/* x */', '\n', '\r', '\r\n', '\u2028', '\u2029', ' /*\n*/ ', ' //x\n']
      heads.forEach((head, i) => seams.forEach((gap, j) => {
        const bad = [2, 3, 4, 7].includes(i) && j > 1
        example('parameter-line-' + i + '-' + j, 'x = ' + head + gap + '=> d;', Number(bad), ext)
      }))
    }
    for (const ext of ['.ts', '.tsx']) {
      const heads = ['(a)', 'async(a)', '(a:T)', '()']
      const annotations = ['function()', '(function())', '((function()))', 'function(x):number',
        'function()[]', 'function()|T', '() => function()']
      heads.forEach((head, i) => annotations.forEach((type, j) => {
        const stem = head + ' : ' + type
        example('doc-body-' + i + '-' + j, 'x = ' + stem + '{};', 1, ext)
        example('doc-arrow-' + i + '-' + j, 'x = ' + stem + '=>d;', 0, ext)
        example('doc-clause-' + i + '-' + j, 'x = c ? ' + stem + '{};', Number(i > 1 || (j !== 0 && j !== 3 && j !== 6)), ext)
        example('doc-head-' + i + '-' + j, 'x = c ? ' + stem + '=>d : z;', 0, ext)
      }))
    }
    const arrowHeads = [
      '()', '(x)', '(x = 0)', '(x?)', '(...a)', '(...a:T[])', '([x])', '(this:T)', '(a,b)',
      '(x): T', '<T>(x:T)', 'x', 'async'
    ]
    for (const [mode, prefix] of ['', 'async '].entries()) {
      arrowHeads.forEach((head, i) => {
        for (const [body, tail] of ['=>x;', '=>{}', '=>'].entries()) {
          example('arrow-' + mode + '-' + i + '-' + body, 'const f = ' + prefix + head + tail, Number(body === 2))
        }
      })
      for (const [i, head] of ['()', '(...a)', '(...a:T[])'].entries()) {
        example('arrow-brace-' + mode + '-' + i, 'const f = ' + prefix + head + '{}', 1)
      }
    }
    const definite = [
      '() : void', '(this:T)', '(x?)', '(x?=1)', '(x?, y)', '(x?: T)', '(public x)',
      '(readonly x)', '(x:T)', '(x:T, ...rest: any[])'
    ]
    for (const [mode, prefix] of ['', 'async '].entries()) {
      function probe(name, heads, tails) {
        heads.forEach((head, i) => tails.forEach(([tail, status], j) =>
          example(name + '-' + mode + '-' + i + '-' + j, 'const f = ' + prefix + head + tail, status)))
      }
      probe('arrow-definite', definite, [['{}', 1], [';', 1], ['=>{}', 0], ['\n{}', 1]])
      probe('arrow-invalid-type', ['(x:)', '(x: T, y:)', '(x?:)'], [['{}', 1], [';', 1], ['=>{}', 1]])
      probe('arrow-block', ['(x)', '(x): T', '<T>(x:T)', '(x = 0)', '([x])', '(a,b)'], [['{}', 1], ['\n{}', 1]])
      probe('arrow-ordinary', ['(readonly as T)', '(x ? a : b)', '(x? y : z)'], [[';', 0], ['\n{}', 0]])
    }
    const declined = ['(x)', '(x = 0)', '(a,b)', 'async(x)', 'async\n(x)', 'async<T>(x)', 'async\n(x)=>x']
    declined.forEach((rhs, i) => example('arrow-decline-' + i, 'const f = ' + rhs + ';', Number(i === 6)))
    const contexts = [
      ['async', 'async function f()', 'await'],
      ['generator', 'function* f()', 'yield'],
      ['plain', 'function f()', '']
    ]
    for (const [mode, head, reserved] of contexts) {
      for (const word of ['await', 'yield']) {
        const name = mode + '-' + word
        const options = [word, 'T, ' + word, '(' + word + ')', 'A<' + word + '>']
        options.forEach((type, i) => {
          const reject = Number(i < 2 && word === reserved)
          const run = (kind, body, status, extension) =>
            example(name + '-' + kind + '-' + i, head + '{ ' + body + ' }', status, extension)
          run('type', 'type V = B<' + type + '>;', 0)
          run('call', 'const a=b<' + type + '>();', reject)
          run('element', 'const a=<C<' + type + '>/>;', reject, '.tsx')
          run('closed', 'const a=<C<' + type + '>></C>;', reject, '.tsx')
          run('class', 'class C extends B<' + type + '> {}', reject)
        })
      }
    }
    const indexed = [
      '', 'k,', 'k, v', 'k?, v', 'k?', 'k?: K', 'readonly k: K', '...k: K[],',
      'k /* a */ ? /* b */ , v', 'k: string, v: number', 'public k: K'
    ]
    const computed = [
      'k', 'readonly', 'Symbol.iterator', '(a,b)', 'k ? m : n', 'true, false', 'this, k'
    ]
    const badIndex = ['a, b.c', 'this: K', '...', 'x, 0']
    for (const [j, start] of ['interface A', 'class A', 'type A ='].entries()) {
      for (const [status, names] of [[...indexed, ...computed], badIndex].entries()) {
        names.forEach((name, i) => example('bracket-' + j + '-' + status + '-' + i,
          start + ' { [' + name + ']: T }', status))
      }
    }
    const badParameters = [
      ':', ';', ',', '=', '=>', '.', '(', '}', '??', '+', '/', '%', '&&', '||', '^',
      ']', '...', '!', '?', '*', 'break', 'class', 'function', 'return', 'switch'
    ]
    badParameters.forEach((bad, i) => {
      example('parameter-list-' + i, 'function f(x: K, ' + bad + ') {}', 1)
      example('index-list-' + i, 'interface A { [x: K, ' + (bad === ']' ? ')' : bad) + ']: T }', 1)
    })
    for (const [i, rest] of ['...', ',', ':', 'k,', ''].entries()) {
      example('parameter-eof-' + i, 'function f(x: K, ' + rest, 1)
      example('index-eof-' + i, 'interface A { [x: K, ' + rest, 1)
    }
    example('multiple-rest', 'function f(...x?: T[], ...y: T[],) {}', 0)
    example('rest-leading', 'function f(...x?: T[], y: T,) {}', 0)
    example('index-annotation', 'interface A { [x: K, y: V]: ; }', 1)
    example('index-end', 'interface A { [x: K]: T next }', 1)
    for (let k = kinds.FirstKeyword; k <= kinds.LastKeyword; k++) {
      const word = ts.tokenToString(k)
      const reserved = k <= kinds.LastReservedWord
      example('parameter-word-' + k, 'function f(' + word + ') {}', Number(reserved && k !== kinds.ThisKeyword))
      example('parameter-rest-' + k, 'function f(...' + word + ') {}', Number(reserved))
    }
    const illegal = [
      '#p', '...#p', 'public #p', '@d #p', 'public this', '@d this', 'public /*a*/ this',
      'this?: T', 'this: T = 0', 'public class', 'readonly true', '...this: T', 'this:', 'x ='
    ]
    illegal.forEach((parameter, i) =>
      example('invalid-parameter-' + i, 'function f(y,  ' + parameter + ') {}', 1))
    example('late-this', 'function f(x: T, this: T) {}', 0)
    example('async-bindings', 'async function* f(await, yield, {await:a, yield:b}, [await,yield]) {}', 0)
    const decorated = [
      'static static: T', 'static public static: T', 'export @a @b private x',
      '@a @b export @c @d readonly x', '@a.b() x', '@a export @b readonly x'
    ]
    const badDecorated = [
      'static static x', 'static public static x', 'static static\nx', 'export @a static static x',
      'export @a export @b x', '@a export @b export @c x', 'public @a private x', '@a static @b readonly x', '@a +x'
    ]
    for (const [status, cases] of [decorated, badDecorated].entries()) {
      cases.forEach((value, i) =>
        example('parameter-modifiers-' + status + '-' + i, 'function f(' + value + ') {}', status))
    }
    const groups = [
      'for (const {[k in obj]: x} of xs) {}',
      'for (const {[k in obj]: x} in xs) {}',
      'for (class A { get [k in obj]() {} };;) {}',
      'for (const C = class { [k in obj] = 1 };;) {}',
      'for (const C = class { [a.b, b in obj]() {} };;) {}',
      'for (let x = (k in obj); x;) {}',
      'for (let x = items[k in obj]; x;) {}',
      'class A { get/* hi\n */[a,b]() {} set/*\n*/[k ? m : n](x:T) {} }',
      'interface A { get/*\n*/[a,b](): T, set [k](x:T); get?(): T; set?: K; }',
      'const x = { get\n[foo]() {}, set\n#p(x){}, get() {}, set: 1 };'
    ]
    const badGroups = [
      'for (const C = class { [a, b in obj]() {} };;) {}',
      'for (const {[k in obj: x} of xs) {}',
      'for (const {[k in ]: x} of xs) {}',
      'const o = { [a,]: 1 };', 'const o = { [x: 1 };', 'items[k in obj;', '(k in obj;'
    ]
    for (const [status, cases] of [groups, badGroups].entries()) {
      cases.forEach((value, i) => example('group-' + status + '-' + i, value, status))
    }
    for (let k = kinds.FirstKeyword; k <= kinds.LastKeyword; k++) {
      const word = ts.tokenToString(k)
      const reserved = Number(k <= kinds.LastReservedWord)
      example('array-target-' + k, 'const [' + word + '] = y;', reserved)
      example('rest-target-' + k, 'const [...' + word + '] = y;', reserved)
      example('shorthand-target-' + k, 'const {' + word + '} = y;', reserved)
      example('alias-target-' + k, 'const {a: ' + word + '} = y;', reserved)
      example('literal-key-' + k, 'const {' + word + ': a} = y;', 0)
    }
    const patterns = [
      '[ /*hole*/, , a, ,]', '[...[a]]', '[...{x}]', '{...class: y}', '{[a,b]: x}',
      '{default:a, 0:b, #p:c, [k]: d}', '[x, {e: [, y = 1]}]', '{...a:b}'
    ]
    const badPatterns = [
      '[#p]', '[0]', '[...#p]', '[...]', '{#p}', '{0}', '{...class}', '{a: #p}',
      '{...(}', '{...}', '{+}', '{[x]}', '{,}', '{{}}', '[a, )', '{a,)'
    ]
    for (const [status, cases] of [patterns, badPatterns].entries()) {
      cases.forEach((value, i) => example('pattern-' + status + '-' + i, 'const ' + value + ' = y;', status))
    }
    example('pattern-array-in', 'for (const [x = k in obj] of xs) {}', 0)
    example('pattern-object-in', 'for (const {x = k in obj} of xs) {}', 0)
    example('pattern-array-bad', 'function f([this]) {}', 1)
    example('pattern-object-bad', 'function f({default}) {}', 1)
    const init = ['x', 'obj.x', 'let y', 'var z', 'const {a}', 'using x', 'await using x',
      'const [x]', '(x in y)', 'let a: A', 'x, y']
    for (const [async, head] of ['for', 'for await'].entries()) {
      for (const [i, start] of init.entries()) {
        for (const [j, end] of [' of xs', ' in obj', ';;', ';', ' of a in b', ' of a, b'].entries()) {
          const invalid = j === 3 || j === 5 || async && (j === 1 || j === 2)
          example('loop-' + async + '-' + i + '-' + j, head + ' (' + start + end + ') {}', Number(invalid))
        }
      }
    }
    const goodLoops = [
      'for (;;) break;', 'for (; a in b; i++,j++) {}', 'for (let x = 0; x < 5; x++) for (k in obj) f(k)',
      'for (const x = function(){ for (k in x in y) {} };;) {}',
      'for (const x = function(){ for (k of x in y) {} };;) {}',
      'for (const x = function(){ for (;a in b;i = x in y) {} };;) {}'
    ]
    const badLoops = [
      'for {}', 'for await {}', 'for (let x=; ; ) {}', 'for (x + ; ; ) {}', 'for (; ) {}',
      'for await (;;) {}', 'for (x in ) {}', 'for (x of ) {}', 'for (;x+; ) {}', 'for (;x;i+) {}',
      'for (;;) }', 'for (;;) {', 'for (x in obj) try {}', 'for (x of xs) { let #p; }'
    ]
    for (const [status, cases] of [goodLoops, badLoops].entries()) {
      cases.forEach((value, i) => example('loop-body-' + status + '-' + i, value, status))
    }
    for (const [i, token] of [')', ']', '.', '?.', '...', 'else', 'case', 'default', 'catch', 'finally'].entries()) {
      example('missing-loop-body-' + i, 'for (;;) ' + token, 1)
    }
    const conditions = [
      'if (E) {}', 'while (E) {}', 'do {} while (E);', 'with (E) {}', 'switch (E) {case 1:break;}'
    ]
    const tests = ['x in obj', 'x in obj, y in other', 'x in (y in z)', '(x in y)', 'x in y ? a : b', 'x in']
    for (const [i, statement] of conditions.entries()) {
      for (const [j, expr] of tests.entries()) {
        const inner = statement.replace('E', expr)
        example('grouped-test-' + i + '-' + j, 'for (const f = function(){ ' + inner + ' };;) {}', Number(j === 5))
      }
    }
    const clauseTokens = [')', ']', '.', '...', ',', '?.', '=>', '?', ':', 'else', 'catch', 'finally']
    for (let k = kinds.FirstAssignment; k <= kinds.LastAssignment; k++) {
      if (![kinds.SlashEqualsToken, kinds.GreaterThanGreaterThanEqualsToken,
        kinds.GreaterThanGreaterThanGreaterThanEqualsToken].includes(k)) clauseTokens.push(ts.tokenToString(k))
    }
    for (const [mode, prefix] of ['', 'case 1: ', 'default: ; '].entries()) {
      clauseTokens.forEach((token, i) =>
        example('clause-invalid-' + mode + '-' + i, 'switch(a) { ' + prefix + token + ' }', 1))
    }
    const outsideClause = [...clauseTokens, 'case', 'default', 'extends']
    for (const [mode, prefix] of ['', '{ ', 'namespace N { ', 'if (x) ', 'label: '].entries()) {
      outsideClause.forEach((token, i) =>
        example('statement-start-' + mode + '-' + i, prefix + token + ' ;', 1))
    }
    example('extends-in-clause', 'switch (s) {case x: extends;}', 1)
    const switches = [
      'switch (x) {}', 'switch (x,y) {case a,b: case c: f(); break; default: default:}',
      'switch (x) {case 1: try {} catch {} case 2: for (;;) break; default: { let x = 1; }}',
      'switch (x) {default: switch(y) {case a: case b: break;} case z: debugger;}',
      'for (const f = function(){switch(x) {case a in b: case c in d, e: break;}};;) {}'
    ]
    const badSwitches = [
      'switch {}', 'switch() {}', 'switch (x {', 'switch(x) case 1:', 'switch(x) {', 'switch(x) {x;}',
      'switch(x) {case }', 'switch(x) {case a + :}', 'switch(x) {case a }', 'switch(x) {default}',
      'switch(x) {case a: try {}}', 'switch(a) {default: let #p;}', 'switch(x) {default: break;'
    ]
    for (const [status, cases] of [switches, badSwitches].entries()) {
      cases.forEach((value, i) => example('switch-' + status + '-' + i, value, status))
    }
    const moduleSites = [
      ['', ''], ['if (x) ', ''], ['{ ', ' }'], ['namespace N { ', ' }'], ['switch(x){case 0: ', ' }']
    ]
    for (const [site, [prefix, suffix]] of moduleSites.entries()) {
      for (const word of ['import', 'export']) {
        const tails = ['', ';', ' 1;', ' [];', ' /x/;', ' + x;', ' /* a */ : ;']
        if (word === 'export') tails.push(' #p;', ' (m);', ' true;', ' x;', ' if;')
        tails.forEach((tail, i) =>
          example('module-start-' + site + '-' + word + '-' + i, prefix + word + tail + suffix, 1))
      }
    }
    for (let k = kinds.FirstKeyword; k <= kinds.LastKeyword; k++) {
      const stmt = ts.tokenToString(k) + ': ;'
      const reserved = k <= kinds.LastReservedWord
      example('label-script-' + k, stmt, Number(reserved))
      example('label-body-' + k, 'if (a) ' + stmt, Number(reserved))
      example('label-async-' + k, 'async function f(){' + stmt + '}', Number(reserved || k === kinds.AwaitKeyword))
      example('label-generator-' + k, 'function* f(){' + stmt + '}', Number(reserved || k === kinds.YieldKeyword))
    }
    const labelGood = [
      'x\n: ;', 'x: y: ;', 'outer: for(;;) break outer;', 'x: foo in obj;', 'x: (a, b);',
      'for (const f = function(){ x: a in b; };;) {}', 'for (const f = function(){ a in b; };;) {}',
      'name\n42;', 'name\n{}', 'name\n#x;', 'if (a) name\nelse next;'
    ]
    const labelBad = [
      '(x): ;', 'x,y: ;', 'x.y: ;', 'is T;', 'name 1;', 'name #x;', 'name {}', 'name )',
      'name() 1;', 'is "x";', 'x: try {}', 'x: y: .', 'x: a + ;', 'x: if (a) else b;'
    ]
    for (const [status, cases] of [labelGood, labelBad].entries()) {
      cases.forEach((value, i) => example('label-expression-' + status + '-' + i, value, status))
    }
    const mandatory = ['if (x)', 'if (x) f(); else', 'while (x)', 'do', 'with (obj)', 'label:']
    const misplaced = ['}', ')', ']', '.', '?.', '...', 'else', 'case', 'default', 'catch', 'finally']
    for (const [i, head] of mandatory.entries()) {
      misplaced.forEach((token, j) => example('missing-body-' + i + '-' + j, head + ' ' + token, 1))
      for (const [j, content] of [';', '{}', 'label2: ;', 'if (ok) f(); else g();'].entries()) {
        example('required-body-' + i + '-' + j, head + ' ' + content + (head === 'do' ? ' while (x)' : ''), 0)
      }
    }
    const starters = [
      'let in x;', 'let instanceof T;', 'let\nclass A {}', 'using in x;', 'using instanceof T;',
      'using\nclass A {}', 'using\n[x] = y;', 'using[x] = y;', 'using {x} = y;', 'let\n[x] = y;',
      'await\nusing x = y;', 'await\nusing {x} = y;', 'await using\nx = y;', 'using of = y;',
      'await using of = y;', 'let of = y;', 'for (let ;;) {}', 'for (using in obj) {}',
      'for (using of;;) {}', 'for (using of: T = x;;) {}', 'for (using of: T of xs) {}',
      'for (using\nof: T = x;;) {}', 'for (using of = x;;) {}', 'for (using of xs) {}',
      'for (await\nusing x of xs) {}', 'for (using {x} of xs) {}', 'for (using [x] of xs) {}'
    ]
    const badStarters = [
      'for (let #x in o) {}', 'for (let = 0; let < 3; let++) {}', 'for (let class = y;;) {}',
      'let null;', 'let #p = x;', 'let return 1;', 'let "x";', 'let 1;', 'let class {}',
      'using null;', 'using #p = x;', 'using return 1;', 'using "x";', 'using 1;', 'using class {}'
    ]
    for (const [status, cases] of [starters, badStarters].entries()) {
      cases.forEach((value, i) => example('variable-start-' + status + '-' + i, value, status))
    }
    for (const [mode, prefix] of ['let', 'var', 'const', 'await using'].entries()) {
      for (const [i, rest] of ['xs', 'of', 'await', 'yield', 'of xs', 'in obj', 'of xs.f', 'of xs()'].entries()) {
        example('list-of-' + mode + '-' + i, 'for (' + prefix + ' of ' + rest + ') {}', 0)
      }
      for (const [i, rest] of ['xs.f', 'xs()', 'true', '0', 'xs, x', 'xs[0]', 'this', 'class'].entries()) {
        example('list-of-bad-' + mode + '-' + i, 'for (' + prefix + ' of ' + rest + ') {}', 1)
      }
    }
    const lists = [
      'const;', 'const x,;', 'const\n42;', 'const x,\n42;', 'const x,\nclass A {}',
      'let a,\n{x}, [y] = z;', 'const x,\nof;', 'const\n[a] = obj;', 'for (let x, of of xs) {}',
      'for (let x, of in xs) {}', 'for (let x, of = xs;;) {}', 'for (const x = function(){ let z = a in b; };;) {}'
    ]
    const badLists = [
      'const in x;', 'const x, => y;', 'const x, in y;', 'const of x);', 'const x, of x;',
      'const ,;', 'const\n#x;', 'const x, 12;', 'const x, null;', 'for (let x, of xs) {}',
      'async function f(){ for (let of await) {} }', 'function* f(){ for (let of yield) {} }'
    ]
    for (const [status, cases] of [lists, badLists].entries()) {
      cases.forEach((value, i) => example('variable-list-' + status + '-' + i, value, status))
    }
    const positions = [
      ['const ', ';'], ['let first, ', ';'], ['try {} catch (', ') {}'], ['for (const ', ';;) {}']
    ]
    for (const [mode, [start, end]] of positions.entries()) {
      for (const [i, name] of ['x', 'await', 'yield', '{x}', '[x]', '#p', 'class'].entries()) {
        for (const [j, suffix] of ['', ': T', ' = v', '!: T', '!: T = v'].entries()) {
          const invalid = i >= 5 || j >= 3 && (mode >= 2 || i >= 3)
          example('variable-' + mode + '-' + i + '-' + j, start + name + suffix + end, Number(invalid))
        }
      }
    }
    example('variable-line', 'let x\n!y;', 0)
    example('catch-rest', 'try {} catch ({a: [b, ...c]}: unknown) {}', 0)
    example('catch-incomplete', 'try {} catch ({a: }: unknown) {}', 1)
    example('variable-type-missing', 'const a, b!: = v;', 1)
    example('variable-default-missing', 'let x: T = ;', 1)
    const methods = [
      ['function g()', '{}'], ['async function g()', '{}'], ['function* g()', '{}'],
      ['const g = async function()', '{};'], ['const g = function*()', '{};'],
      ['class A { async g()', '{} }'], ['class A { *g()', '{} }'],
      ['const a = { async g()', '{} };'], ['const a = { *g()', '{} };']
    ]
    for (const word of ['await', 'yield']) {
      const predicate = ': ' + word + ' is T '
      methods.forEach(([start, end], i) => {
        const name = 'return-' + word + '-' + i
        const src = start + predicate + end
        example(name, src, 0)
        for (const [mode, head, reserved] of contexts) {
          example(name + '-' + mode, head + '{ ' + src + ' }', Number(word === reserved))
        }
        example(name + '-asserts', start + ': asserts ' + word + ' is T ' + end, 0)
      })
      for (const prefix of ['export', 'export default async']) {
        example('return-export-' + word + '-' + prefix.length, prefix + ' function f()' + predicate + '{}',
          Number(word === 'await'))
      }
    }
    example('generator-operand', 'function* f(){ a + yield 1; }', 1)
    example('generator-resume', 'function* f(){ type V = B<yield>; yield 1; }', 0)
    example('async-resume', 'async function f(){ type V = B<await>; await f(); }', 0)
    const modifiers = 'abstract accessor async declare export in out override private protected public readonly static'.split(' ')
    for (const word of modifiers) {
      example('parameter-' + word, 'function f(' + word + ' x:T){}', 0)
      example('parameter-pattern-' + word, 'function f(' + word + ' [x]:T){}', 0)
      if (word !== 'in') {
        const rejected = !['export', 'static'].includes(word)
        example('parameter-line-' + word, 'function f(' + word + ' /*\n*/ x:T){}', Number(rejected))
      }
      if (!['export', 'in'].includes(word)) {
        example('parameter-name-' + word, 'function f(' + word + ':T){}', 0)
        example('member-line-' + word, 'class A { ' + word + '\nx:T }', 0)
      }
    }
    example('bigint-member', 'class A { readonly 1n:T }', 0)
    const awaitArrows = [
      'async function f(){ const g=<T,>(@await() x:T)=>x; }',
      'async function f(){ const g=<T,>(@await.m() x:T)=>x; }',
      'async function f(){ const g=<T,>(a,@await x)=>x; }',
      'async function f(){ const g=<T,>(@await() x:T); }',
      'async function f(){ const g=<T,>(@await())=>0; }',
      'async function f(){ const g=<T,>(@await(x) y)=>x; }',
      'async function f(){ const g=<T,>(@await(a + b) x)=>x; }',
      'async function f(){ const g=<T,>(@await x)=>x; }',
      'async function f(){ const g=<T,>(@await?.(x) y)=>y; }',
      'async function f(){ const g=<T,>(@await?.foo y)=>y; }',
      'async function f(){ const g=<T,>(@await() x:T)=>; }',
      'async function f(){ const g=<T,>(@await() x:T) => x +; }',
      'async function f(){ const g=<T,>(@await() x:T), z = 2; }',
      'async function f(){ const g=<T,>(@await() x:T):Y=>x; }'
    ]
    for (const ext of ['.ts', '.tsx']) {
      awaitArrows.forEach((source, i) => example('await-arrow-' + i, source, 1, ext))
      example('await-arrow-script', 'const g=<T,>(@await() x:T)=>x;', 0, ext)
    }
    for (const [i, body] of ['(x)', '(x,y)', '(@d class C {})'].entries()) {
      example('assertion-after-probe-' + i, 'async function f(){ const g=<T>' + body + '; }', 0)
    }
    const ambiguousHeads = [
      ['const x = (@d x:T) => x;', 1],
      ['const x = async (@d x) => x;', 1],
      ['const x = (a, @d x:T) => x;', 0],
      ['const x = <T,>(@d x:T) => x;', 0],
      ['const x = ({x}) => x;', 0],
      ['const x = ([x]) => x;', 0],
      ['const x = (x = 0) => x;', 0],
      ['const x = (@deco() x) => x;', 1],
      ['const x = async (@d() x) => x;', 1],
      ['const x = (x, @d y) => y;', 0],
      ['const x = (@d class C {});', 0],
      ['const x = (@d class C {},x);', 0],
      ['const x = (this) => x;', 0],
      ['const x = (x as T) => x;', 1],
      ['const x = (this: T) => x;', 0],
      ['const x = (public x: T) => x;', 0],
      ['const x = (a = @d class C {})=>a;', 0],
      ['const x = (@d x: T);', 1],
      ['const x = (@d x:T) {};', 1],
      ['const x = (async x) => x;', 1],
      ['const x = (x ? a : b);', 0],
      ['const x = (...xs: T[])=>xs;', 0],
      ['const f=async (@await() x:T)=>x;', 1],
      ['async function f(){ const g=(@await() x:T)=>x; }', 1],
      ['async function f(){ const g=(@d(await(p)) x=await(y))=>x; }', 1]
    ]
    for (const [i, [source, status]] of ambiguousHeads.entries()) {
      for (const ext of ['.ts', '.tsx']) example('arrow-head-' + i, source, status, ext)
    }
    const decoratorModes = [
      ['async function f(@await() x:T) {}', 0],
      ['export function f(@await() x:T) {}', 1],
      ['async function f(@d(await(x)) y=await(x)){}', 0],
      ['export function f(@d(await(x)) y=await(x)){}', 0],
      ['async function f(){interface I{m(@d(await(x)) y=await(x)):U}}', 0],
      ['async function f(){interface I{m(@await() x:T):U}}', 1],
      ['async function f(){interface I{new(@await() x:T):U}}', 1],
      ['async function f(){interface I{(@await() x:T):U}}', 1],
      ['async function f(){interface I{set m(@await() x:T)}}', 1],
      ['async function f(){type T={m(@await() x:T):U}}', 0],
      ['export async function f(x:new(@await() y:T)=>U){}', 0],
      ['export async function f(x:new(@await() y:T)=>U,@await() z:T){}', 1],
      ['export async function f(x=class{[k:T,@await() y:U=await(p)]:V}){}', 0],
      ['export async function f(x=class{[k:T,@await() y:U=await(p)]:V},@await() z:T){}', 1],
      ['const f=async (a,@await() x:T)=>x;', 0],
      ['const f=async <T,>(@await() x:T)=>x;', 0],
      ['async function f(){ const g=(a,@await() x:T)=>x; }', 1],
      ['async function f(){ const g=(a,@d(await(p)) x=await(y))=>x; }', 0],
      ['async function f(){ const g=<T,>(@d(await(p)) x=await(y))=>x; }', 0],
      ['class X { async f(@d(await(x)) y=await(x)){} }', 0],
      ['export class X { f(@d(await(x)) y=await(x)){} }', 0],
      ['async function f(){ function g(@d(await(x)) y=await(x)){} }', 0],
      ['export function f(@await x:T) {}', 1],
      ['function f(@await() x:T) {}', 0],
      ['async function f(@await() x=await()) {}', 1],
      ['async function f(@d((await(x))) x: T, @await() y=await(p)){}', 0]
    ]
    for (const [i, [source, status]] of decoratorModes.entries()) {
      for (const ext of ['.ts', '.tsx']) example('parameter-await-' + i, source, status, ext)
    }
    example('export-decorator', 'function f(export @d x:T){}', 0)
    example('default-decorator', 'function f(default @d x:T){}', 0)
    example('export-default-decorator', 'function f(export default @d x:T){}', 0)
    example('export-static', 'function f(export static x:T){}', 0)
    example('export-type', 'function f(export type x:T){}', 1)
    example('export-type-pattern', 'function f(export type [x]:T){}', 1)
    for (const word of modifiers) {
      example('function-type-' + word, 'type F = (' + word + ' x:A) => R;', 0)
    }
    const signatures = [
      '(readonly [X])', '(readonly [X]) => R', '(public {x}: A) => R',
      '(public readonly x:A) => R', '(x?:A) => R', '(this:A) => R', '(this is X)',
      '(yield:A) => R', '(await:A) => R', '(x:A, @d y:B) => R', '<T>(@d x:T) => T',
      'new (@d x:A) => R', 'X | ((public x:A) => R)', 'X | ([x:A])',
      '({[k]: x}:A) => R', '([,x,,]) => R', '([x=42]) => R', '([{x}, {default:a}]) => R',
      '(public:A) => R', '(readonly:A) => R', '(static\nx:A) => R', '(export\nx:A) => R'
    ]
    const refused = [
      '(@d x:A) => R', '(true:A) => R', '(x? | B) => R', '(public\nx:A) => R',
      'X | (public x:A) => R', 'X & (public x:A) => R', 'X | (x? | Y)',
      'X | (@d x:A) => R', 'X | (true:A) => R'
    ]
    for (const [status, cases] of [signatures, refused].entries()) {
      cases.forEach((type, i) => example('function-head-' + status + '-' + i, 'type F = ' + type + ';', status))
    }
    for (let k = kinds.FirstKeyword; k <= kinds.LastKeyword; k++) {
      const word = ts.tokenToString(k)
      const reserved = k <= kinds.LastReservedWord && k !== kinds.ThisKeyword
      example('asserts-type-' + k, 'type A = asserts ' + word + ';', Number(reserved))
      example('asserts-return-' + k, 'declare function f(): asserts ' + word + ';',
        Number(reserved || k === kinds.IsKeyword))
    }
    const assertionHeads = [
      'type A = ', 'declare function f(value: unknown): ', 'type F = (value: unknown) => '
    ]
    const assertionTypes = [
      ['T extends U ? A : B', 'T[U][keyof V]', 'T extends infer Q extends P ? Q : never',
        'import("m").A<B<C>>', '`pre${T}mid${U}`'],
      ['T extends ? A : B', 'T[', 'import("m").A<,>', '`pre${T}mid${}`', '']
    ]
    assertionTypes.forEach((types, invalid) => types.forEach((type, i) => {
      for (const subject of ['this', 'value', 'type']) {
        assertionHeads.forEach((start, j) => {
          example(`asserted-${invalid}-${i}-${subject}-${j}`, start + 'asserts ' + subject + ' is ' + type + ';', invalid)
        })
      }
    }))
    const assertions = [
      'asserts x', 'asserts x is T', 'asserts this is T', 'asserts x | T',
      'asserts x\nis T', 'asserts\nx', 'asserts /*\n*/ x', 'asserts asserts is T'
    ]
    assertions.forEach((type, i) => {
      example('assertion-type-' + i, 'type A = ' + type + ';', 0)
      example('assertion-return-' + i, 'declare function f(): ' + type + ';', 0)
    })
    example('assertion-name', 'declare function f(): asserts is T;', 0)
    example('assertion-private', 'type A = asserts #x;', 1)
    example('assertion-empty', 'declare function f(): asserts this is;', 1)
    const arrowScopes = [
      ['const g = ', ';'],
      ['async function f() { const g = ', '; }'],
      ['function* f() { const g = ', '; }'],
      ['async function* f() { const g = ', '; }'],
    ]
    for (const ext of ['.ts', '.tsx']) {
      for (const [site, [start, end]] of arrowScopes.entries()) {
        for (const [j, head] of ['', 'async ', '<T,>', 'async <T,>'].entries()) {
          for (const [i, arg] of ['await(p)', 'yield(p)', 'obj.await(p)', 'obj.yield(p)', '[await(p), yield(p)]'].entries()) {
            const prefix = 'arrow-default-' + site + '-' + j + '-' + i
            example(prefix, start + head + '(a = ' + arg + ') => a' + end, 0, ext)
            example(prefix + '-typed', start + head + '(a: T = ' + arg + '): T => a' + end, 0, ext)
          }
        }
      }
    }
    const jumpBodies = ['return key in obj;', 'throw key in obj;', 'return x + y in obj;',
      'throw a in b in c;', 'return x, y in z;', 'throw x && y in z;', 'return\nx in y;',
      'return;', 'return (key in obj);', 'if (a) return b in c; throw d in e;']
    const jumpSites = [
      ['for (const f = function(){ ', ' };;) {}'],
      ['for (a = function f(){ ', ' };;);'],
      ['for (a = class C { m(){ ', ' } };;);'],
      ['for (a = () => { ', ' };;);'],
      ['function f(){ ', ' }'],
    ]
    for (const ext of ['.ts', '.tsx']) {
      for (const [j, [begin, end]] of jumpSites.entries()) {
        jumpBodies.forEach((v, i) => example('jump-in-' + j + '-' + i, begin + v + end, 0, ext))
        example('jump-in-error-' + j, begin + 'return key in ;' + end, 1, ext)
      }
      example('jump-in-outer', 'for (var a = function() { return x in y; } in items) {}', 0, ext)
    }
    for (const jump of ['break', 'continue']) {
      for (let k = kinds.FirstKeyword; k <= kinds.LastKeyword; k++) {
        const statement = jump + ' ' + ts.tokenToString(k) + ';'
        const reserved = k <= kinds.LastReservedWord
        example(jump + '-script-' + k, statement, Number(reserved))
        example(jump + '-generator-' + k, 'function* f(){' + statement + '}',
          Number(reserved || k === kinds.YieldKeyword))
        example(jump + '-async-' + k, 'async function f(){' + statement + '}',
          Number(reserved || k === kinds.AwaitKeyword))
      }
      example(jump + '-private', jump + ' #x;', 1)
      example(jump + '-number', jump + ' 3;', 1)
      example(jump + '-line', jump + ' /*\n*/ true;', 0)
    }
    const conflict = ['<<<<<<< HEAD', 'let a = 1', '=======', 'let a = 2', '>>>>>>> theirs']
    example('merge', conflict.join('\n') + '\n', 1)
    conflict.splice(2, 0, '||||||| base', 'let a = 0')
    example('three-way', 'const x = 1\u2028' + conflict.join('\r\n') + '\n', 1)
    example('shift', 'const x = 1 <<<<<<<<< 2;\n', 1)
    example('indented', '   <<<<<<< branch\n', 1)
    example('assertion', 'const f = < <T>(x:T)=>T>fn;\n', 0)
  } finally {
    rmSync(dir, { recursive: true })
  }
}

function deletion(source) {
  const scanner = ts.createScanner(ts.ScriptTarget.Latest, true, ts.LanguageVariant.Standard, source)
  const spans = []
  while (scanner.scan() !== ts.SyntaxKind.EndOfFileToken) {
    spans.push([scanner.getTokenPos(), scanner.getTextPos()])
  }
  if (!spans.length) return null
  const [start, end] = spans[Math.floor(spans.length / 2)]
  return source.slice(0, start) + source.slice(end)
}

function main([mode, group, binary]) {
  if (!['tokens', 'tree'].includes(mode)) throw Error('Specify tokens or tree')
  if (group === 'dump') {
    console.log(reference(binary, mode).rows.join('\n'))
    return
  }
  let matches = 0
  let count = 0
  let rejected = 0
  function test(path, status) {
    const expected = reference(path, mode)
    rejected += expected.status
    if (compare(path, mode, binary, status, expected)) matches++
    count++
  }
  if (group === 'corpus') {
    const dir = mkdtempSync(join(tmpdir(), 'seedbed-ts-'))
    try {
      const failures = files('fixtures/fail').filter(path => path.endsWith('.ts'))
      if (!failures.length) throw Error('No negative fixtures')
      let index = 0
      for (const path of corpus()) {
        test(path, 0)
        const broken = join(dir, path.replaceAll('/', '_'))
        const suffix = failures[index++ % failures.length]
        writeFileSync(broken, readFileSync(path, 'utf8') + '\n;\n' + readFileSync(suffix, 'utf8'))
        test(broken, 1)
      }
    } finally {
      rmSync(dir, { recursive: true })
    }
  } else if (group === 'deletions') {
    const dir = mkdtempSync(join(tmpdir(), 'seedbed-ts-'))
    let empty = 0
    try {
      for (const path of corpus()) {
        const source = deletion(readFileSync(path, 'utf8'))
        if (source === null) {
          empty++
          continue
        }
        const edited = join(dir, path.replaceAll('/', '_'))
        writeFileSync(edited, source)
        test(edited)
      }
    } finally {
      rmSync(dir, { recursive: true })
    }
    console.log(empty, 'files had no nontrivia token to delete')
  } else if (['arrow-angle', 'arrow-module', 'arrow-colon', 'arrow-statement', 'object-property', 'member-marker', 'member-error', 'declare-field', 'member-comment', 'field-recovery', 'field-terminator', 'field-names', 'heritage-start', 'method-context', 'condition-sequences', 'condition-eof', 'statement-comment', 'trailing-comment', 'comment-line', 'do-recovery', 'switch-boundary', 'for-header', 'catch-binding', 'condition-opener', 'missing-type-eof', 'required-eof', 'primary-eof', 'condition-recovery', 'chain-context', 'jsx-parent', 'jsx-outer-recovery', 'empty-index', 'assignment-context', 'assignment-operators', 'name-diagnostics', 'doc-value', 'doc-path', 'doc-optional', 'doc-leading', 'file-modes', 'module-await', 'await-boundary', 'await-recovery', 'angle-recovery', 'angle-nested', 'angle-nested-next', 'angle-nested-open', 'angle-nested-structured', 'angle-nested-unclosed', 'tuple-trivia', 'doc-starts', 'contexts', 'constructors', 'template-types', 'template-recovery', 'jsx-recovery', 'jsx-generic-recovery'].includes(group)) {
    generatedFixtures(test, group)
  } else if (group === 'fixtures') {
    for (const path of files('fixtures/pass')) test(path, 0)
    for (const path of files('fixtures/fail')) test(path, 1)
    if (mode === 'tree') coverage()
    generatedFixtures(test)
  } else {
    for (const path of files(group)) test(path)
  }
  if (!count) throw Error('No inputs')
  if (mode === 'tree') console.log('TypeScript accepted', count - rejected, 'and rejected', rejected)
  console.log(mode, group, binary || 'oracle only', matches, '/', count)
  if (matches !== count) process.exitCode = 1
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) main(process.argv.slice(2))
