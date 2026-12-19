import { spawnSync } from 'node:child_process'
import { mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import ts from 'typescript'

if (ts.version !== '5.9.3') throw Error('Run npm ci in rattle/typescript')

export function files(dir) {
  return readdirSync(dir, { withFileTypes: true }).sort((a, b) => a.name.localeCompare(b.name))
    .flatMap(entry => {
      const path = join(dir, entry.name)
      if (entry.isDirectory()) return files(path)
      return /\.tsx?$/.test(path) ? [path] : []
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
    const kind = scanner.scan()
    rows.push([kind, byte[scanner.getTokenPos()], byte[scanner.getTextPos()]].join(' '))
  } while (scanner.getToken() !== ts.SyntaxKind.EndOfFileToken)
  return rows
}

export function parse(path, source) {
  return ts.createSourceFile(path, source, ts.ScriptTarget.Latest, false)
}

function tree(root, byte) {
  const rows = []
  function visit(node) {
    const first = rows.length
    ts.forEachChild(node, visit)
    rows.push([node.kind, byte[node.getStart(root)], byte[node.end], first].join(' '))
  }
  visit(root)
  return rows
}

function reference(path, mode) {
  const source = readFileSync(path, 'utf8')
  const byte = offsets(source)
  if (mode === 'tokens') return { status: 0, rows: scan(source, byte) }
  const root = parse(path, source)
  const [error] = root.parseDiagnostics
  if (error) return { status: 1, rows: [`error ${error.code} ${byte[error.start]}`] }
  return { status: 0, rows: tree(root, byte) }
}

function compare(path, mode, binary, status) {
  const expected = reference(path, mode)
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

function main([mode, group, binary]) {
  if (!['tokens', 'tree'].includes(mode)) throw Error('Specify tokens or tree')
  if (group === 'dump') {
    console.log(reference(binary, mode).rows.join('\n'))
    return
  }
  let matches = 0
  let count = 0
  function test(path, status) {
    if (compare(path, mode, binary, status)) matches++
    count++
  }
  if (group === 'corpus') {
    const dir = mkdtempSync(join(tmpdir(), 'seedbed-ts-'))
    try {
      for (const path of corpus()) {
        test(path, 0)
        const broken = join(dir, path.replaceAll('/', '_'))
        writeFileSync(broken, readFileSync(path, 'utf8') + '\nconst = 0;\n')
        test(broken, 1)
      }
    } finally {
      rmSync(dir, { recursive: true })
    }
  } else if (group === 'fixtures') {
    for (const path of files('fixtures/pass')) test(path, 0)
    for (const path of files('fixtures/fail')) test(path, 1)
  } else {
    for (const path of files(group)) test(path)
  }
  if (!count) throw Error('No inputs')
  console.log(mode, group, binary || 'oracle only', matches, '/', count)
  if (matches !== count) process.exitCode = 1
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) main(process.argv.slice(2))
