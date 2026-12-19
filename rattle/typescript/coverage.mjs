import { readdirSync, readFileSync, writeFileSync } from 'node:fs'

function files(dir, suffix) {
  return readdirSync(dir, { withFileTypes: true })
    .flatMap(entry => {
      const path = dir + '/' + entry.name
      if (entry.isDirectory()) return files(path, suffix)
      return path.endsWith(suffix) ? [path] : []
    }).sort()
}

const columns = ['Total with postcondition', 'Total only', 'Postcondition only', 'Neither']
const counts = columns.map(() => 0)
const sections = []
const quote = name => '`' + name + '`'

for (const path of files('src', '.rt')) {
  const text = readFileSync(path, 'utf8').split('#[cfg(test)]')[0]
  const functions = columns.map(() => [])
  const names = new Set()
  const declaration = /^ *(?:#\[total\]\s+)?(?:pub(?:\(\w+\))? +)?fn (\w+)\b.*$/gm
  for (const match of text.matchAll(declaration)) {
    const [line, name] = match
    if (names.has(name)) throw Error('Ambiguous function ' + path + ' ' + name)
    names.add(name)
    const total = line.includes('#[total]')
    const head = line.endsWith('{') ? line : text.slice(match.index).split(/^ *\{$/m)[0]
    const ensures = /^ +ensures\b/m.test(head)
    const index = (total ? 0 : 2) + (ensures ? 0 : 1)
    functions[index].push(quote(name))
    counts[index]++
  }
  if (names.size !== (text.match(/\bfn +\w+/g) || []).length) {
    throw Error('Unrecognized declaration in ' + path)
  }
  if (!names.size) continue
  sections.push('## [' + path + '](' + path + ')', '')
  for (const [i, group] of functions.entries()) {
    if (group.length) sections.push('**' + columns[i] + '** — ' + group.join(', '), '')
  }
}

for (const path of [...files('specs', '.antt'), ...files('proofs', '.antt')]) {
  if (/\b(sorry|axiom|admit|assume)\b/.test(readFileSync(path, 'utf8'))) {
    throw Error('Check for an unproved assumption in ' + path)
  }
}

if (counts[2] || counts[3]) throw Error('Every library function must be total')
const size = counts.reduce((a, b) => a + b, 0)
const report = [
  '# TypeScript library contracts', '',
  'Regenerate with `node coverage.mjs --write` after reviewing contract changes.',
  'This inventory counts explicit `#[total]` and `ensures` annotations in production functions.',
  'Bazel checks the corresponding AnTT obligations. Some postconditions only constrain bounds.',
  'See the [proof scope](README.md#proof-scope) for what the contracts establish.', '',
  '| Library functions | Count |', '| --- | ---: |',
  ...columns.map((label, i) => '| ' + label + ' | ' + counts[i] + ' |'),
  '| All | ' + size + ' |', '', ...sections
].join('\n')

if (process.argv[2] === '--write') writeFileSync('CONTRACTS.md', report)
else if (report !== readFileSync('CONTRACTS.md', 'utf8')) throw Error('Stale CONTRACTS.md')
console.log(size, 'functions,', counts[0] + counts[1], 'total,', counts[0] + counts[2], 'with postconditions')
