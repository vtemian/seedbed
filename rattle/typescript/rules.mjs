import { readFileSync, readdirSync } from 'node:fs'

const read = path => readFileSync(path, 'utf8')
const tracked = new Set(['derivation', 'failure', 'nested', 'start', 'jumps', 'transition', 'grammar', 'run'])
const sections = ['terminal', 'composition', 'success', 'dispatch', 'pending']

function obligations() {
  const pattern = /^abbrev pub parser-\w+-(\w+)-size :/gm
  const measures = read('proofs/Invariants/Termination.antt')
  const recursive = new Set([...measures.matchAll(pattern)].map(([, name]) => name))
  if (!recursive.size) throw Error('Missing recursive measures')
  const wanted = new Map()
  const directory = 'src/parser/'
  const parts = readdirSync(directory).filter(name => name.endsWith('.rt'))
  for (const path of ['src/parser.rt', ...parts.map(name => directory + name)]) {
    const source = read(path).split('#[cfg(test)]')[0]
    const imports = new Map([...source.matchAll(/use Rattle\.seedbed_typescript\.specs\.(\w+) as (\w+)/g)]
      .map(([, spec, alias]) => [alias, spec]))
    const heads = /^(?:pub(?:\(\w+\))? )?fn (\w+)\b([^\n]*)([\s\S]*?)^(?:\{|\})/gm
    for (const [, name, signature, contracts] of source.matchAll(heads)) {
      if (!recursive.has(name) && !signature.endsWith(' -> Step')) continue
      if (wanted.has(name)) throw Error('Duplicate production ' + name)
      const clauses = new Map()
      for (const [, label, alias, spec] of contracts.matchAll(
        /ensures (\w+) \{[^{}]*?\b(\w+)\.([A-Z]\w*)\b/g)) {
        clauses.set(label, imports.get(alias) + '.' + spec)
      }
      wanted.set(name, clauses)
    }
  }
  for (const name of recursive) {
    if (!wanted.has(name)) throw Error('Missing recursive production ' + name)
  }
  return wanted
}

export function inventory(text = read('rules.tsv')) {
  const wanted = obligations()
  const counts = Object.fromEntries(sections.map(scope => [scope, 0]))
  const [header, ...rows] = text.trimEnd().split('\n')
  if (header !== 'function\tscope\tclauses\tremaining') throw Error('Bad rules.tsv header')
  for (const row of rows) {
    const [name, scope, labels, gap, extra] = row.split('\t')
    if (!wanted.has(name)) throw Error('Unknown or repeated rule ' + name)
    if (!sections.includes(scope) || !gap?.trim() || extra !== undefined ||
        (scope === 'pending') !== (labels === '-')) throw Error('Bad scope or gap for ' + name)
    if (scope !== 'pending') {
      for (const reference of labels.split(',')) {
        const [label, spec, rest] = reference.split('=')
        if (!spec || rest !== undefined || wanted.get(name).get(label) !== spec) {
          throw Error('Stale clause ' + name + ' ' + reference)
        }
        wanted.get(name).delete(label)
        const [module, relation] = spec.split('.')
        const declared = new RegExp('^(abbrev pub|pub data) ' + relation + '\\b', 'm')
        if (!declared.test(read('specs/' + module + '.antt'))) throw Error('Missing ' + spec)
      }
    }
    for (const label of wanted.get(name).keys()) {
      if (tracked.has(label)) throw Error('Unlisted grammar clause ' + name + ' ' + label)
    }
    wanted.delete(name)
    counts[scope]++
  }
  if (wanted.size) throw Error('Unlisted rules ' + [...wanted.keys()].join(', '))
  return counts
}
