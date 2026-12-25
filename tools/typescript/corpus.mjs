import assert from 'node:assert/strict'
import { execFileSync, fork, spawnSync } from 'node:child_process'
import { mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs'
import { availableParallelism } from 'node:os'
import { basename, dirname, join, relative, resolve } from 'node:path'
import { inventory } from './fixtures.mjs'
import { diagnostics, parse } from './oracle.mjs'
import { sourceView } from './source.mjs'

const root = resolve(import.meta.dirname, '../..')
const units = join(root, 'target/ts-corpus')
const driver = join(root, 'target/release/examples/ts_corpus')
const probe = join(root, 'target/debug/examples/ts_scan')
const supported = /\.(?:tsx?|mts|cts)$/
const heading = /^\/\/\s*@filename\s*:\s*(\S+)\s*$/i

export function* walk(path) {
  for (const entry of readdirSync(path, { withFileTypes: true })) {
    if (entry.name === '.git') continue
    const child = join(path, entry.name)
    if (entry.isDirectory()) yield* walk(child)
    else if (entry.isFile() && supported.test(entry.name)) yield child
  }
}

function split(text, name) {
  const parts = []
  let current = null
  const lead = []
  for (const line of text.split(/(?<=\n)/)) {
    const found = heading.exec(line.trim())
    if (found) {
      current = { name: basename(found[1]), lines: [] }
      parts.push(current)
    } else (current?.lines ?? lead).push(line)
  }
  if (!parts.length) return [{ name, text }]
  return parts.map(part => ({ name: part.name, text: part.lines.join('') }))
}

function collect(folders) {
  rmSync(units, { recursive: true, force: true })
  const files = []
  for (const folder of folders) {
    for (const path of walk(resolve(folder))) {
      const bytes = readFileSync(path)
      let text
      try {
        text = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true }).decode(bytes)
      } catch {
        continue
      }
      const plain = text.replaceAll('@ts-', '@tz-')
      const parts = split(plain, basename(path))
      if (parts.length === 1 && parts[0].text === text) {
        files.push(path)
        continue
      }
      for (const [i, part] of parts.entries()) {
        if (!supported.test(part.name)) continue
        const target = join(units, relative(resolve(folder), path) + '.parts', String(i), part.name)
        mkdirSync(dirname(target), { recursive: true })
        writeFileSync(target, part.text)
        files.push(target)
      }
    }
  }
  return files
}

function compilerAnswer(path) {
  const text = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true }).decode(readFileSync(path))
  const file = parse(basename(path), text)
  const { syntactic, later } = diagnostics(file)
  const view = sourceView(file)
  function inside(index) {
    return index > 0 && index < text.length && text.codePointAt(index - 1) > 0xffff
  }
  const rows = found => found.map(({ code, start, length }) => {
    if (start === undefined) return [code, -1, -1]
    const stop = start + length
    return [code, view.offset(inside(start) ? start - 1 : start), view.offset(inside(stop) ? stop + 1 : stop)]
  })
  return { syntactic: rows(syntactic), later: rows(later) }
}

function worker() {
  process.on('message', ({ paths }) => {
    for (const path of paths) {
      let answer
      try {
        answer = compilerAnswer(path)
      } catch (error) {
        answer = { failed: error.message.split('\n')[0] }
      }
      process.send({ path, answer })
    }
    process.disconnect()
  })
}

async function compilerAnswers(files) {
  const count = Math.min(availableParallelism(), Math.max(1, Math.ceil(files.length / 64)))
  const answers = new Map()
  const groups = Array.from({ length: count }, (_, i) => files.filter((_, j) => j % count === i))
  await Promise.all(groups.map(paths => new Promise((done, fail) => {
    const child = fork(import.meta.filename, ['--worker'])
    child.on('message', ({ path, answer }) => answers.set(path, answer))
    child.on('exit', code => code === 0 ? done() : fail(new Error('Compiler worker exited with ' + code)))
    child.send({ paths })
  })))
  return answers
}

function registry() {
  const line = execFileSync(probe, ['rule'], { input: 'ts full/check_registry/ts 0\n', encoding: 'utf8' })
  return new Map(JSON.parse(line.split('\x1f')[0]).map(([id, priority]) => [priority, id]))
}

function runDriver(files, timeout) {
  const { status, stdout } = spawnSync('bash', ['-c', 'ulimit -v 4000000; exec "$0"', driver],
    { input: files.join('\n') + '\n', encoding: 'utf8', maxBuffer: 1 << 28, timeout, killSignal: 'SIGKILL' })
  if (status !== 0) return null
  return stdout.trimEnd().split('\n').map(line => {
    const [path, , kind, ...rest] = line.split('\t')
    return [path, { kind, rest }]
  })
}

function rustAnswers(files) {
  const answers = new Map()
  for (let i = 0; i < files.length; i += 256) {
    const batch = files.slice(i, i + 256)
    const rows = runDriver(batch, 120000) ??
      batch.flatMap(path => runDriver([path], 20000) ?? [[path, { kind: 'limit', rest: ['time or memory'] }]])
    for (const [path, answer] of rows) answers.set(path, answer)
  }
  return answers
}

const semantic = new Set([
  1058, 1202, 1203, 1238, 1239, 1240, 1241, 1268, 1270, 1271, 1278, 1279, 1280, 1281, 1329, 1337,
  1345, 1360, 1361, 1362, 1380, 17005, 17009, 17011, 18004, 18013, 18014, 18028, 18033, 18046,
  18047, 18048, 18049, 18050,
])

function grammatical(code) {
  if (semantic.has(code)) return false
  return code < 2000 || (code >= 8000 && code < 9000) || code >= 17000
}

function classify(rust, compiler, order) {
  if (compiler.failed) return [['compiler failed', compiler.failed]]
  if (rust.kind === 'limit' || rust.kind === 'pending') return [[rust.kind, rust.rest[0]]]
  if (rust.kind === 'syntax') {
    if (compiler.syntactic.length) return []
    return [['only Rust rejects the syntax', rust.rest[0]]]
  }
  if (compiler.syntactic.length) {
    return [['only the compiler rejects the syntax', 'TS' + compiler.syntactic[0][0]]]
  }
  if (rust.kind === 'ok') {
    const found = new Map(compiler.later.filter(([code]) => grammatical(code)).map(row => [row[0], row]))
    return [...found.values()].map(([code, ...at]) =>
      ['only the compiler reports a check', 'TS' + code, at.join(':')])
  }
  const [priority, start, stop] = rust.rest.map(Number)
  const id = order.get(priority)
  if (compiler.later.some(([, a, b]) => a === start && b === stop)) return []
  const near = compiler.later.filter(([, a]) => a === start).map(([code]) => 'TS' + code)
  return [['only Rust reports a check', id + (near.length ? ' near ' + near.join(',') : '')]]
}

async function main(folders) {
  assert.ok(folders.length, 'Usage: corpus.mjs <folder>...')
  const files = collect(folders)
  const order = registry()
  assert.equal(order.size, inventory('check').size, 'Every check must be registered')
  const rust = rustAnswers(files)
  const compiler = await compilerAnswers(files)
  let different = 0
  const groups = new Map()
  const totals = { files: files.length, accepted: 0, syntax: 0, check: 0 }
  for (const path of files) {
    const answer = rust.get(path)
    assert.ok(answer, 'Missing Rust answer for ' + path)
    if (answer.kind === 'ok') totals.accepted++
    if (answer.kind === 'syntax') totals.syntax++
    if (answer.kind === 'check') totals.check++
    const found = classify(answer, compiler.get(path), order)
    if (found.length) different++
    for (const [reason, detail, at = answer.rest.join(':')] of found) {
      const key = reason + ': ' + detail
      if (!groups.has(key)) groups.set(key, [])
      groups.get(key).push(path + ' ' + at)
    }
  }
  for (const [key, paths] of [...groups].sort((a, b) => b[1].length - a[1].length)) {
    console.log(`${paths.length}\t${key}`)
    for (const path of paths.slice(0, Number(process.env.SHOW ?? 3))) console.log('\t' + relative(root, path))
  }
  console.log(`${totals.files} files, ${totals.accepted} accepted, ${totals.syntax} with syntax errors, ` +
    `${totals.check} refused by a check, ${different} different`)
}

if (import.meta.main) {
  if (process.argv[2] === '--worker') worker()
  else await main(process.argv.slice(2))
}
