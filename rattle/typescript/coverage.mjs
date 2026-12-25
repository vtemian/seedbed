import { readdirSync, readFileSync, writeFileSync } from 'node:fs'
import { compilerGraph, compilerRules, listSites, parserFunctions, productionEvidence } from './compiler.mjs'
import { agreement, budgets, compilerInventory, entryPoints, evidenceInventory, terminalInventory, growth, inventory, listInventory, replay } from './rules.mjs'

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

if (counts[1] || counts[2] || counts[3]) throw Error('Every library function needs totality and a postcondition')
entryPoints()
const size = counts.reduce((a, b) => a + b, 0)
const scopes = inventory()
const graph = compilerGraph()
const upstream = compilerRules(graph)
const compiler = compilerInventory(upstream)
const parser = parserFunctions()
const lists = listInventory(listSites(parser))
const evidence = productionEvidence(parser)
const links = evidenceInventory(graph, evidence)
const terminals = terminalInventory(graph)
const sites = [...graph.values()].flat()
const pairs = [...graph.values()].reduce((n, refs) => n + new Set(refs.map(s => s.target)).size, 0)
const pathToGap = name => links.missing.get(name)?.map(quote).join(' → ') ?? 'None'
const goals = agreement()
const limits = budgets(Object.values(goals).flat())
const { steps, pending } = replay(Object.values(goals).flat())
const forests = growth(Object.values(goals).flat())
const rows = [
  ['Induction step', goals.step],
  ['Agreement still required', goals.premise],
  ['Trivial conclusion', goals.trivial]
]
const report = [
  '# TypeScript library contracts', '',
  'Regenerate with `node coverage.mjs --write` after reviewing contract changes.',
  'This inventory counts explicit `#[total]` and `ensures` annotations in production functions.',
  'The check also pins selected public postconditions in [rules.mjs](rules.mjs) and rejects new entry preconditions.',
  'Bazel checks the corresponding AnTT obligations. Some postconditions only constrain bounds.',
  'See the [proof scope](README.md#proof-scope) for what the contracts establish.', '',
  '| Library functions | Count |', '| --- | ---: |',
  ...columns.map((label, i) => '| ' + label + ' | ' + counts[i] + ' |'),
  '| All | ' + size + ' |', '',
  '## Grammar obligations', '',
  '[rules.tsv](rules.tsv) tracks mutually recursive parser functions and free parser functions',
  'returning `Step` alone or alongside a parser. Each scope describes the local contract.',
  'The check validates names and contract references. It cannot establish semantic completeness.',
  'These counts exclude unimplemented language productions. See the [definitions](README.md#grammar-obligations).', '',
  '| Scope | Functions |', '| --- | ---: |',
  ...Object.entries(scopes).map(([scope, n]) => '| ' + scope + ' | ' + n + ' |'),
  '| All | ' + Object.values(scopes).reduce((a, b) => a + b) + ' |', '',
  '## TypeScript compiler inventory', '',
  'The [compiler map](compiler-rules.tsv) starts at TypeScript 5.9.3’s `parseSourceFileWorker`.',
  'It follows references to functions in the parser closure, including callbacks, and selects',
  'names starting with `parse`, `tryParse`, `reparse` or `tryReparse`. The nested comment parser',
  'and separate JSON entry point are outside this inventory.', '',
  '| Status | Functions | Meaning |', '| --- | ---: | --- |',
  '| Mapped | ' + compiler.mapped + ' | Corresponding Rattle production identified |',
  '| Partial | ' + compiler.partial + ' | Known limitation listed alongside the production |',
  '| Support | ' + compiler.support + ' | Shared operation or repeated parsing pattern |',
  '| Pending | ' + compiler.pending + ' | No matching production |',
  '| All | ' + upstream.length + ' | Reachable names in the selected families |', '',
  'The check enforces complete bookkeeping and validates production names. A mapping gives',
  'no guarantee of compiler equivalence. See [grammar obligations](README.md#grammar-obligations)',
  'for the AnTT statements and [known differences](README.md#known-differences) for counterexamples.', '',
  '## Production evidence', '',
  'The compiler graph has ' + graph.size + ' reachable parser helpers across all name families.',
  'It includes ' + sites.length + ' reference sites and ' + pairs + ' distinct directed pairs.',
  'Of the sites, ' + sites.filter(s => s.direct).length + ' call the helper directly. Other references include callbacks.', '',
  '[CompilerEvidence](specs/CompilerEvidence.antt) requires a two-way theorem between a recursive run',
  'and a production using compiler-derived predicates. It also checks that the implementation contract',
  'implies the production. The [inventory check](rules.mjs) pins the production, arguments, depth limit,',
  'preconditions and predicate declarations. Run the Rattle build to check the proofs.', '',
  'For `parseNonArrayType`, [base-selection](proofs/Arguments.antt) combines the generated',
  'postconditions of `parse_base` at the current source mark. [BaseResult](specs/BaseResult.antt)',
  'proves uniqueness, stability for ordinary results and termination at sufficient depth.', '',
  '| Evidence | Helpers |', '| --- | ---: |',
  '| Local theorem and contract | ' + links.local.size + ' |',
  '| Local theorem and every reachable dependency listed | ' + links.closed.size + ' |',
  '| No local theorem in this inventory | ' + (graph.size - links.local.size) + ' |', '',
  '| Compiler function | Rattle function | Production | Shortest path to missing evidence |',
  '| --- | --- | --- | --- |',
  ...[...evidence].map(([name, row]) => '| ' + quote(name) + ' | ' +
    (row.entries ?? [row]).map(entry => quote(entry.production)).join(', ') + ' | [' +
    row.grammar + '](specs/' + row.grammar + '.antt) | ' + pathToGap(name) + ' |'),
  '',
  'The dependency check includes cycles, recovery and shared helpers. It counts only the typed',
  'links above. A gap can include a separate proof with a different signature. Static references',
  'alone cannot establish equivalence to TypeScript. The file entry currently has this path to a gap',
  'in the inventory — ' + pathToGap('parseSourceFileWorker') + '.', '',
  '## Terminal helper proofs', '',
  '[TerminalEvidence](specs/TerminalEvidence.antt), [TokenEvidence](specs/TokenEvidence.antt) and ' +
    '[SiteEvidence](specs/SiteEvidence.antt) cover ' + terminals.size + ' reachable helpers.',
  'The second compares contracts with [token tests](specs/CompilerTokens.antt) read from the compiler.',
  'The table states the result proved for each helper. The production counts above exclude these',
  'separate results. Token spans use significant bytes. Node flags, trivia ownership and compiler',
  'error recovery are outside this comparison. Lookahead uses the supplied context flags.',
  'Node flags and trivia ownership remain outside the finishNode result.', '',
  '| Compiler helper | Rattle entry | Verified behavior |', '| --- | --- | --- |',
  ...[...terminals].map(([name, [target, scope]]) =>
    '| ' + quote(name) + ' | ' + target.split(',').map(quote).join(', ') + ' | ' + scope + ' |'),
  '',
  '## Compiler list calls', '',
  'The [extractor](compiler.mjs) finds ' + lists.length + ' direct calls in ' +
    new Set(lists.map(site => site.context)).size + ' contexts. It checks that ordinary',
  'lists test the terminator first. Delimited lists test the item first and continue on a comma.',
  'Bracketed lists forward to the delimited helper. Bracket numbers below are opening and',
  'closing token kinds. The semicolon option affects recovery after a missing comma.', '',
  '[CompilerLists](specs/CompilerLists.antt) specifies all 26 termination tests.',
  'JSX children and JSDoc comments have dedicated loops. RestProperties has no direct call.',
  'The final column names the [AnTT comparison](specs/ListAgreement.antt) of the stop',
  'condition with the local grammar. Source and heritage use one-way implications.',
  'Variable and generic lists require a failed start test. The type argument comparison',
  'applies after an item. These results leave item parsing and recovery as separate obligations.', '',
  '| Context | Caller | Helper and options | Item | Local productions | Stop proof |',
  '| --- | --- | --- | --- | --- | --- |',
  ...lists.map(site => '| ' + [site.context, site.caller, [site.helper, site.delimiters].filter(Boolean).join(' '),
    quote(site.callback.replaceAll('|', '\\|')), site.productions.map(quote).join(', '), quote(site.proof)].join(' | ') + ' |'), '',
  '## Agreement of recursive calls', '',
  'These counts classify the contracts for [linked goals](specs/Goals.antt) in',
  '[the induction](specs/Induction.antt). An induction step can still depend on',
  'agreement for its children. The inventory reads declarations only. AnTT checks',
  'the proof terms. The two sequence modes count as one constructor.', '',
  '| Contract | Count |', '| --- | ---: |',
  ...rows.map(([group, names]) => '| ' + group + ' | ' + names.length + ' |'),
  '| All | ' + rows.flatMap(([, names]) => names).length + ' |', '',
  ...rows.flatMap(([group, names]) => ['**' + group + '** — ' + (names.map(quote).join(', ') || 'None'), '']),
  '## Sufficient depth for grammar calls', '',
  'The [budget theorem](specs/ProductionBudget.antt) constructs a stable result for each',
  'complete call from its stated entry conditions. Intermediate prefixes retain a given',
  'ordinary derivation at larger limits. This inventory counts theorem cases. It separates',
  'the two sequence modes, two annotation modes and four destructuring modes. Binary',
  'success and failure are two cases of the same evaluation.', '',
  '| Case | Count |', '| --- | ---: |',
  '| Stable answer | ' + limits.answers.length + ' |',
  '| Prefix replay | ' + limits.prefixes.length + ' |', '',
  '**Prefix cases** — ' + limits.prefixes.map(quote).join(', '), '',
  '## Replay at larger depth budgets', '',
  'Each public [Lift](specs/Replay.antt) declaration below concerns one ordinary result',
  'and its child calls. The inventory reads signatures in registered replay modules.',
  'AnTT checks each proof. The counts do not establish replay of an entire file.', '',
  '| Local step | Proof |', '| --- | --- |',
  ...[...steps].map(([name, { module, fn }]) =>
    '| ' + quote(name) + ' | [' + module + '.' + fn + '](specs/' + module + '.antt) |'),
  '', '**Declared** ' + steps.size + ' of ' + (steps.size + pending.length), '',
  '**Pending** ' + (pending.map(quote).join(', ') || 'None'), '',
  '## Raw syntax tree construction', '',
  'A [growth step](specs/GrowthAt.antt) assumes the child steps for the same derivation.',
  'Only successful calls require a forest. Error-only goals are listed separately.',
  'This is an inventory of signatures. The proof for the complete file is separate.', '',
  '| Local step | Proof |', '| --- | --- |',
  ...[...forests.steps].map(([name, { module, fn }]) =>
    '| ' + quote(name) + ' | [' + module + '.' + fn + '](specs/' + module + '.antt) |'),
  '', '**Declared** ' + forests.steps.size + ' of ' + (forests.steps.size + forests.pending.length), '',
  '**Trivial** ' + (forests.trivial.map(quote).join(', ') || 'None'), '',
  '**Pending** ' + (forests.pending.map(quote).join(', ') || 'None'), '',
  ...sections
].join('\n')

if (process.argv[2] === '--write') writeFileSync('CONTRACTS.md', report)
else if (report !== readFileSync('CONTRACTS.md', 'utf8')) throw Error('Stale CONTRACTS.md')
console.log(size, 'functions,', counts[0] + counts[1], 'total,', counts[0] + counts[2], 'with postconditions')
