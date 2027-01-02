import { readFileSync, readdirSync } from 'node:fs'
import { tokenPredicate } from './compiler.mjs'

const read = path => readFileSync(path, 'utf8')
const tracked = new Set(['derivation', 'failure', 'nested', 'start', 'jumps', 'transition', 'grammar', 'run', 'compiler', 'origin', 'pass', 'choice', 'literal'])
const sections = ['terminal', 'composition', 'success', 'dispatch', 'pending']

function contractImports(source) {
  const pattern = /^ghost \{ use Rattle\.seedbed_typescript\.specs\.(\w+)(?: 256)? as (\w+) \};$/gm
  return new Map([...source.matchAll(pattern)].map(([, spec, alias]) => [alias, spec]))
}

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
    const imports = contractImports(source)
    const heads = /^(?:pub(?:\(\w+\))? )?fn (\w+)\b([^\n]*)([\s\S]*?)^(?:\{|\})/gm
    for (const [, name, signature, contracts] of source.matchAll(heads)) {
      const header = (signature + contracts).split(/\n +(?:ensures|requires|total_if|panics_only_if) /, 1)[0].trimEnd()
      if (!recursive.has(name) && !/-> (?:Step$|\(Parser<[^>]+>, Step[,)])/.test(header)) continue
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

export function declared(module, relation, load = read) {
  const pattern = new RegExp('^(abbrev pub|pub data) ' + relation + ' ', 'm')
  const body = load('specs/' + module + '.antt')
  if (pattern.test(body)) return true
  const parameter = /^mod (\w+) \((\w+) : ℕ\) where$/m
  const owner = parameter.exec(body)
  const exported = /^pub from Rattle\.seedbed_typescript\.specs\.(\w+)(?: (\w+))? use ([\w, -]+)$/gm
  for (const [, target, budget, names] of body.matchAll(exported)) {
    if (!names.split(', ').includes(relation)) continue
    const rules = load('specs/' + target + '.antt')
    if (!pattern.test(rules)) continue
    if (budget) {
      if (parameter.exec(rules)?.[1] !== target) continue
      if (owner?.[1] === module && budget === owner[2]) return true
      if (!/^\s*mod\s/m.test(body) && budget === '256') return true
    } else if (!/^\s*mod\s/m.test(rules)) {
      return true
    }
  }
  return false
}

export function inventory(text = read('rules.tsv')) {
  const wanted = obligations()
  const modules = new Set([...read('specs/Lib.antt').matchAll(/^pub mod (\w+)$/gm)].map(m => m[1]))
  const counts = Object.fromEntries(sections.map(scope => [scope, 0]))
  const [header, ...rows] = text.trimEnd().split('\n')
  if (header !== 'function\tscope\tclauses\tconstruction') throw Error('Bad rules.tsv header')
  for (const row of rows) {
    const [name, scope, labels, construction, extra] = row.split('\t')
    if (!wanted.has(name)) throw Error('Unknown or repeated rule ' + name)
    if (!sections.includes(scope) || extra !== undefined ||
        (scope === 'pending') !== (labels === '-')) throw Error('Bad scope for ' + name)
    const path = /^([A-Z]\w*)\.([a-z][\w-]*)$/.exec(construction ?? '')
    if (!path || !modules.has(path[1]) ||
        !new RegExp('^(?:pub )?' + path[2] + ' :', 'm').test(read('specs/' + path[1] + '.antt'))) {
      throw Error('Missing construction for ' + name)
    }
    if (scope !== 'pending') {
      for (const reference of labels.split(',')) {
        const [label, spec, rest] = reference.split('=')
        if (!spec || rest !== undefined || wanted.get(name).get(label) !== spec) {
          throw Error('Stale clause ' + name + ' ' + reference)
        }
        wanted.get(name).delete(label)
        const [module, relation] = spec.split('.')
        if (!declared(module, relation)) throw Error('Missing ' + spec)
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

export function agreement(
  links = read('specs/Goals.antt'),
  proof = read('specs/ObligationsAt.antt') + '\n' + read('specs/Induction.antt')
) {
  const block = links.match(/^pub data Goal : Type 0 where\n((?: +[^\n]+\n)+)/m)
  if (!block) throw Error('Missing Goal constructors')
  const goals = new Map()
  for (const line of block[1].trimEnd().split('\n')) {
    const name = line.match(/^ +([\w-]+) : .*\bGoal$/)?.[1]
    if (!name || goals.has(name)) throw Error('Bad Goal constructor ' + line)
    goals.set(name, { modes: new Set(), step: false })
  }
  for (const line of proof.split('\n')) {
    if (!/^(Contract|step) /.test(line)) continue
    const clause = line.match(/^(Contract|step) \(links\.([\w-]+) ([^()]+)\)(.*)$/)
    if (!clause || !goals.has(clause[2])) throw Error('Unknown agreement clause ' + line)
    const [, kind, name, args, rest] = clause
    const entry = goals.get(name)
    if (kind === 'step') {
      if (entry.step) throw Error('Duplicate induction step ' + name)
      entry.step = true
      continue
    }
    const mode = name === 'seq' ? args.split(' ')[0] : 'all'
    if (entry.modes.has(mode)) throw Error('Duplicate agreement contract ' + name)
    const scope = rest.startsWith(' mode = Proved mode (') ? 'step'
      : rest === ' _ = ⊤' ? 'trivial'
        : /^ _ = (Fixed|Unique) /.test(rest) ? 'premise' : null
    if (!scope || entry.scope && scope !== entry.scope) throw Error('Review agreement contract ' + name)
    entry.scope = scope
    entry.modes.add(mode)
  }
  const groups = { step: [], premise: [], trivial: [] }
  for (const [name, entry] of goals) {
    const required = name === 'seq' ? ['true', 'false'] : ['all']
    if (entry.modes.size !== required.length || required.some(mode => !entry.modes.has(mode))) {
      throw Error('Missing agreement contract ' + name)
    }
    if (!entry.step) throw Error('Missing induction step ' + name)
    groups[entry.scope].push(name)
  }
  return groups
}

export function budgets(names, load = read) {
  if (!/^pub mod ProductionBudget$/m.test(load('specs/Lib.antt'))) throw Error('Unregistered ProductionBudget')
  const source = load('specs/ProductionBudget.antt').replace(/\n +/g, ' ')
  if (!/^pub complete : \(goal : Goal\) → Sufficient goal$/m.test(source)) throw Error('Missing budget theorem')
  const modes = {
    seq: ['true', 'false'],
    annotation: ['flag true', 'flag false'],
    destructure: ['g.target', '(g.element array)', 'g.items', '(g.selected array)']
  }
  const prefixes = new Set(['seq false', 'destructure g.items', 'destructure (g.selected array)',
    'cases', 'clause', 'prefix'])
  const missing = new Set(names.flatMap(name => modes[name]?.map(m => name + ' ' + m) ?? [name]))
  const clauses = new Set()
  const result = { answers: [], prefixes: [] }
  for (const line of source.split('\n')) {
    if (!/^(Sufficient|complete) /.test(line)) continue
    const match = /^(Sufficient|complete) (\(g\.([\w-]+) (.+?)\)) = (.+)$/.exec(line)
    if (!match) throw Error('Review budget clause ' + line)
    const [, kind, pattern, name, args, body] = match
    if (kind === 'complete') {
      if (!clauses.delete(pattern)) throw Error('Unexpected budget proof ' + pattern)
      continue
    }
    const mode = modes[name]?.find(m => args.startsWith(m + ' '))
    const key = mode ? name + ' ' + mode : name
    if (!missing.delete(key)) throw Error('Unexpected budget pattern ' + pattern)
    clauses.add(pattern)
    if (prefixes.has(key)) {
      if (body !== 'Prefix ' + pattern) throw Error('Review budget prefix ' + pattern)
      result.prefixes.push(key)
    } else {
      if (!/(^| → )Start a → (Answer cap |.* × Stable cap )/.test(body)) {
        throw Error('Review budget result ' + pattern)
      }
      result.answers.push(key)
    }
  }
  if (missing.size || clauses.size) throw Error('Missing budget cases ' + [...missing, ...clauses].join(', '))
  return result
}

export function replay(names, load = read) {
  const pending = new Set(names)
  const steps = new Map()
  const modules = load('specs/Lib.antt').matchAll(/^pub mod (\w+Replay)$/gm)
  for (const [, module] of modules) {
    const body = load('specs/' + module + '.antt')
    for (const [, fn, signature] of body.matchAll(/^pub ([\w-]+) : ([^\n]+(?:\n +[^\n]+)*)/gm)) {
      if (!/\bLift\b/.test(signature)) continue
      const step = /lo ≤ hi →\s+Lift \(([\w-]+) ([\w -]+)\)/.exec(signature)
      if (!step || !names.includes(step[1])) throw Error('Review replay step ' + module + '.' + fn)
      const [, name, args] = step
      if (/\b(true|false|\d+|_)\b/.test(args)) throw Error('Restricted replay step ' + name)
      if (!pending.delete(name)) throw Error('Duplicate replay step ' + name)
      steps.set(name, { module, fn })
    }
  }
  return { steps, pending: [...pending] }
}

export function growth(names, load = read) {
  const ordinary = new Set(names)
  const trivial = []
  const definitions = load('specs/GrowthAt.antt').split('\n').filter(line => /^Growth /.test(line))
  for (const line of definitions) {
    const [, name, rhs] = /^Growth \(goal\.([\w-]+) [\w -]+\) = (.*)$/.exec(line) || []
    if (!ordinary.delete(name)) throw Error('Review growth contract ' + line)
    if (rhs === '⊤') trivial.push(name)
    else if (!/^(Append|Enclose|Cases|Clause|Grows) /.test(rhs)) throw Error('Review growth result ' + line)
  }
  if (ordinary.size) throw Error('Missing growth contract ' + [...ordinary].join(', '))
  const pending = new Set(names.filter(name => !trivial.includes(name)))
  const steps = new Map()
  for (const [, module] of load('specs/Lib.antt').matchAll(/^pub mod (\w+Growth)$/gm)) {
    const body = load('specs/' + module + '.antt')
    for (const [, fn, signature] of body.matchAll(/^pub ([\w-]+) : ([^\n]+(?:\n +[^\n]+)*)/gm)) {
      if (!/\bGoalStep\b/.test(signature)) continue
      const [, name, args] = /^\{cap : ℕ\}(?: \{[\w -]+ : [\wℕ -]+\})* →\s+GoalStep cap \(([\w-]+) ([\w -]+)\)$/.exec(signature) || []
      if (!names.includes(name) || trivial.includes(name)) throw Error('Review growth step ' + module + '.' + fn)
      const vars = args.split(' ')
      const bound = [...signature.matchAll(/\{([\w -]+) : /g)].flatMap(([, group]) => group.split(' ')).slice(1)
      if (new Set(vars).size !== vars.length || vars.length !== bound.length || vars.some(v => !bound.includes(v))) {
        throw Error('Restricted growth step ' + name)
      }
      if (!pending.delete(name)) throw Error('Duplicate growth step ' + name)
      steps.set(name, { module, fn })
    }
  }
  return { steps, trivial, pending: [...pending] }
}

const required = {
  tokenize: ['lexer', {
    trace: 'TokenProof.Exact source.now result',
    kinds: 'TokenDomain.All result',
    first: 'SelectDriver.First source.now result',
    computed: 'result ≡ (RawDriver.tokenize source.now).0',
    rebuild: 'Rebuild.source source.now result ≡ source.now'
  }],
  sufficient_depth: ['parser', { capacity: 'SourceDepth.Capacity bytes result' }],
  parse: ['parser', {
    run: 'File.Parse source.now tsx result',
    exact: 'FileProof.Exact File.Parse source.now tsx result',
    stable: 'FileBudget.Raw source.now tsx result',
    grammar: 'FileContract.Raw 256 source.now tsx result',
    settled: 'FileResult.Raw source.now tsx result',
    language: 'Language.Raw source.now tsx result',
    verdict: 'File.Reading source.now tsx result',
    actions: 'ActionResult.Raw source.now tsx result',
    stages: 'RouteProduction.Raw source.now tsx result',
    interpreted: 'FileViewProof.RawAgreement source.now tsx result'
  }],
  parse_javascript: ['parser', {
    run: 'File.JavaScript source.now jsx result',
    exact: 'FileProof.Exact File.JavaScript source.now jsx result'
  }],
  parse_javascript_checked: ['check', {
    run: 'File.JavaScriptChecked source.now jsx result',
    exact: 'FileProof.Exact File.JavaScriptChecked source.now jsx result'
  }],
  parse_declaration_file: ['parser', {
    run: 'DeclarationFile.Parse 256 source.now false result',
    exact: 'FileProof.Exact (DeclarationFile.Parse 256) source.now false result',
    stable: 'FileBudget.Stable DeclarationFile.Parse source.now false result',
    grammar: 'FileContract.Declaration 256 source.now false result',
    settled: 'DeclarationFile.Raw source.now false result'
  }],
  parse_declaration_file_checked: ['check', {
    run: 'DeclarationFile.Checked 256 source.now false result',
    exact: 'FileProof.Exact (DeclarationFile.Checked 256) source.now false result',
    stable: 'FileBudget.Stable DeclarationFile.Checked source.now false result',
    grammar: 'FileContract.DeclarationChecked 256 source.now false result',
    settled: 'DeclarationFile.AfterCheck source.now false result'
  }],
  check: ['check', {
    recursive: '(result ≡ true) ↔ ViewCheck.Checked nodes.now size'
  }],
  syntax_issue: ['check', {
    preorder: 'TypeChecks.Result restricted nodes.now result'
  }],
  parse_syntax: ['check', {
    exact: 'SyntaxFile.Exact source.now tsx restricted result',
    language: 'SyntaxFile.Language source.now tsx restricted result'
  }],
  parse_checked: ['check', {
    run: 'File.Checked source.now tsx result',
    exact: 'FileProof.Exact File.Checked source.now tsx result',
    stable: 'FileBudget.AfterCheck source.now tsx result',
    grammar: 'FileContract.Checked 256 source.now tsx result',
    settled: 'FileResult.AfterCheck source.now tsx result',
    verified: 'CheckedFile.Agrees source.now tsx result',
    pipeline: 'TokenizedFile.ForTokens source.now tsx result',
    refusal: 'FileFailure.Agreement source.now tsx result',
    language: 'Language.AfterCheck source.now tsx result',
    verdict: 'File.Verdict source.now tsx result',
    actions: 'ActionResult.Checked source.now tsx result',
    stages: 'RouteProduction.Validated source.now tsx result',
    consumed: 'FileViewProof.Agreement source.now tsx result'
  }]
}

const methods = {
  kind: ['(&self) -> usize', { decision: 'TokenSite.Current self.now result' }],
  leaf: ['(&mut self)', {
    transition: 'Grammar.Emit self.old.token.kind self.old self.new',
    decision: 'TokenSite.Node self.old self.new'
  }],
  take: ['(&mut self, kind: usize) -> bool', {
    transition: 'result ≡ true → Grammar.Emit kind self.old self.new',
    decision: 'TokenSite.Optional kind self.old self.new result'
  }],
  eat: ['(&mut self, kind: usize) -> bool', {
    transition: 'result ≡ true → Grammar.Skip self.old self.new',
    decision: 'TerminalDecision.Optional kind self.old self.new result'
  }],
  expect: ['(&mut self, kind: usize) -> Step', {
    transition: 'Grammar.Expect kind self.old self.new result',
    decision: 'TerminalDecision.Expected kind self.old self.new result'
  }],
  semi: ['(&mut self) -> Step', {
    transition: 'Grammar.Semicolon self.old self.new result',
    decision: 'TerminalDecision.Finish self.old self.new result'
  }],
  split_less: ['(&mut self)', {
    transition: 'Grammar.Split self.old self.new',
    decision: 'ArgumentDecision.Rescan self.old self.new'
  }],
  mark: ['(&self) -> Mark', { transition: 'result ≡ Grammar.mark self.now' }],
  finish: ['(&mut self, mark: Mark, kind: usize)', {
    transition: 'self.new ≡ Grammar.close mark kind self.old'
  }]
}

function requireClause(name, source, body) {
  const imports = contractImports(source)
  const [head, ...extra] = [...source.matchAll(/^#\[total\]\n(?:pub(?:\(\w+\))? )?fn (\w+)\([^\n]*\n((?: +[^\n]*\n)*)^\{$/gm)]
    .filter(([, fn]) => fn === name)
  if (!head || extra.length) throw Error('Missing total entry point ' + name)
  if (/\brequires\b/.test(head[2])) throw Error('Conditional entry point ' + name)
  const clauses = [...head[2].matchAll(/^ +ensures (?:\w+ )?\{([^{}]+)\}$/gm)].map(([, text]) =>
    text.trim().replace(/\b(\w+)\./g, (original, alias) => imports.has(alias) ? imports.get(alias) + '.' : original))
  if (!clauses.includes(body)) throw Error('Changed decision contract ' + name)
}

function requireContract(name, source, expected, requires = '', visibility = 'pub', signature = '') {
  const imports = contractImports(source)
  const heads = /^#\[total\]\n(?:pub(?:\(super\))? )?fn (\w+)\([^\n]*\n((?: +[^\n]*\n)*)^\{$/gm
  const found = [...source.matchAll(heads)].filter(([, fn]) => fn === name)
  const prefix = '#[total]\n' + (visibility ? visibility + ' ' : '') + 'fn '
  if (found.length !== 1 || !found[0][0].startsWith(prefix)) {
    throw Error('Missing total entry point ' + name)
  }
  if (signature && found[0][0].split('\n')[1] !== prefix.split('\n')[1] + name + signature) {
    throw Error('Changed parser method ' + name)
  }
  const head = found[0][2].replace(/\b(\w+)\./g,
    (original, alias) => imports.has(alias) ? imports.get(alias) + '.' : original)
  const preconditions = [...head.matchAll(/^ +requires \{ ([^{}]+) \}$/gm)].map(m => m[1])
  if (preconditions.length !== (head.match(/\brequires\b/g) || []).length || preconditions.join(' ') !== requires) {
    throw Error('Conditional entry point ' + name)
  }
  const clauses = new Map()
  for (const [, label, body] of head.matchAll(/^ +ensures (\w+) \{([^{}]+)\}$/gm)) {
    if (clauses.has(label)) throw Error('Repeated clause ' + name + ' ' + label)
    clauses.set(label, body.trim().replace(/\s+/g, ' '))
  }
  for (const [label, body] of Object.entries(expected)) {
    if (clauses.get(label) !== body) throw Error('Changed entry contract ' + name + ' ' + label)
  }
}

function parserMethods(load) {
  const source = load('src/parser.rt').split('#[cfg(test)]')[0]
  const blocks = [...source.matchAll(/^impl<'a> Parser<'a> \{\n([\s\S]*?)^\}$/gm)]
  if (blocks.length !== 1) throw Error('Missing unique Parser implementation')
  const body = blocks[0][1].replace(/^    /gm, '')
  const imports = source.match(/^ghost \{ use .*$/gm).join('\n')
  for (const [name, [signature, clauses]] of Object.entries(methods)) {
    requireContract(name, imports + '\n' + body, clauses, '', '', signature)
  }
}

export function entryPoints(load = read) {
  parserMethods(load)
  for (const [name, [module, expected]] of Object.entries(required)) {
    const source = load('src/' + module + '.rt').split('#[cfg(test)]')[0]
    requireContract(name, source, expected)
  }
}

export function evidenceInventory(graph, evidence, load = read) {
  if (!/^pub mod CompilerEvidence$/m.test(load('specs/Lib.antt'))) throw Error('Missing evidence module')
  const proofs = load('specs/CompilerEvidence.antt')
  const modules = new Map(['CompilerLookahead', 'CompilerTypeSeries', 'CompilerAtoms'].map(name =>
    [name, load('specs/' + name + '.antt')]))
  const rows = new Map(load('compiler-rules.tsv').trimEnd().split('\n').slice(1).map(row => {
    const [name, status, targets] = row.split('\t')
    return [name, { status, targets: targets.split(',') }]
  }))
  const local = new Set()
  for (const [name, descriptor] of evidence) {
    const { production, source, flag, goal, contract, predicates, requires, fixed = [] } = descriptor
    const row = rows.get(name)
    if (!proofs.includes('\npub ' + name + ' :')) throw Error('Missing typed evidence ' + name)
    const definitions = modules.get(descriptor.predicateModule ?? 'CompilerLookahead')
    if (!definitions || !predicates.length || predicates.some(p => !definitions.includes('\nabbrev pub ' + p + ' :'))) {
      throw Error('Missing compiler predicate for ' + name)
    }
    const args = [...(flag ? [flag] : []), 'p.old p.new result'].join(' ')
    const call = [goal, ...(flag ? [flag] : []), ...fixed, 'p.old p.new result'].join(' ')
    const entries = descriptor.entries ?? [{ production, source, requires, clauses: {
      run: 'Derivations.Run (Links.' + call + ')',
      choice: contract + ' 256 ' + args
    } }]
    if (row?.status !== 'mapped' || !entries.length) throw Error('Unmapped evidence ' + name)
    for (const entry of entries) {
      if (!row.targets.includes(entry.production)) throw Error('Unmapped evidence ' + name)
      const code = load('src/parser/' + entry.source + '.rt').split('#[cfg(test)]')[0]
      requireContract(entry.production, code, entry.clauses, entry.requires, entry.visibility ?? 'pub(super)')
      if (entry.bridge) {
        const { file, theorem, conclusion } = entry.bridge
        const signature = load('proofs/' + file + '.antt').split('\npub ' + theorem + ' : ')[1]?.split('\n' + theorem + ' ')[0]
        const contract = 'contracts.parser-' + entry.source + '-' + entry.production + '-ensures-as-written'
        if (!signature?.endsWith(contract + ' ghost call p m r →\n    ' + conclusion)) {
          throw Error('Missing contract proof ' + theorem)
        }
      }
    }
    local.add(name)
  }
  const missing = missingDependencies(graph, local)
  return { local, missing, closed: new Set([...local].filter(name => !missing.has(name))) }
}

const terminals = {
  token: ['Parser.kind', 'current token kind and scanner range at a valid cursor'],
  parseTokenNode: ['Parser.leaf', 'leaf kind, span and following token kind'],
  parseOptionalToken: ['Parser.take', 'matched leaf or unchanged parser'],
  parseOptional: ['Parser.eat', 'unique parser and Boolean result with no leaf'],
  canParseSemicolon: ['Parser.semi', 'success exactly when explicit or insertable'],
  tryParseSemicolon: ['Parser.semi', 'success and cursor change before diagnostic recovery'],
  parseSemicolon: ['Parser.semi', 'unique result including the first error'],
  reScanLessThanToken: ['Parser.split_less', 'new token kind and end at a valid cursor'],
  isStartOfMappedType: ['mapped,mapped_key', 'unique decision with signed readonly and contextual key'],
  isIdentifier2: ['context_name', 'identifier decision on scanner tokens under supplied context flags'],
  nextTokenIsIdentifierOrKeywordOnSameLine: ['peek_same_line', 'same-line test after one scan']
}

const yes = '(result ≡ true) ↔ '
const tokenEvidence = {
  isBindingIdentifier: ['declaration', 'binding_name', yes + 'Prediction.Bindable k', 'decision on scanner tokens'],
  isLiteralPropertyName: ['declaration', 'accessor', 'Names.Accessor k next default result', 'property names after an accessor word'],
  canFollowModifier: ['declaration', 'modifier_target', yes + 'Prediction.Target k', 'decision on every token kind'],
  canFollowExportModifier: ['declaration', 'export_target', yes + 'Prediction.ExportTarget k', 'decision on every token kind'],
  canFollowGetOrSetKeyword: ['declaration', 'accessor', 'Names.Accessor k next default result', 'choice of getter or setter'],
  canParseModuleExportName: ['statement', 'module_name_kind', yes + 'Names.ModuleName k', 'decision on scanner tokens'],
  isImportAttributeName2: ['statement', 'attribute_name', 'Modules.AttributeName p.old p.new result', 'success exactly on this token set'],
  isBindingIdentifierOrPrivateIdentifierOrPattern: ['statement', 'variable_start', yes + 'Declarations.Start p.now', 'decision on scanner tokens'],
  isHeritageClause2: ['declaration', 'base_end', yes + 'Prediction.BaseEnd k', 'heritage keywords among the tokens ending a base list'],
  nextTokenIsOpenParenOrLessThanOrDot: ['declaration', 'import_follower', yes + 'Prediction.ImportFollower k', 'decision on the token after import'],
  isBinaryOperator2: ['operators', 'precedence', 'result ≡ Operators.precedence k', 'positive precedence under the supplied in flag'],
  nextTokenCanFollowDefaultKeyword: ['declaration', 'default_modifier', 'Prediction.Default p.now end result', 'decision on two tokens and a line break'],
  nextTokenIsClassKeywordOnSameLine: ['declaration', 'default_modifier', 'Prediction.Default p.now end result', 'decision after abstract'],
  nextTokenIsFunctionKeywordOnSameLine: ['declaration', 'default_modifier', 'Prediction.Default p.now end result', 'decision after async'],
  nextTokenCanFollowExportModifier: ['declaration', 'modifier', 'Prediction.Modifier p.now result', 'decision after export type'],
  nextTokenCanFollowModifier: ['declaration', 'modifier', 'Prediction.Modifier p.now result', 'decision at any modifier keyword'],
  nextTokenIsOnSameLineAndCanFollowModifier: ['declaration', 'modifier', 'Prediction.Modifier p.now result', 'decision at modifiers bound to their line'],
  isUnambiguouslyIndexSignature: ['types', 'is_index_signature', 'Prediction.Index p.now result', 'decision after an opening bracket'],
  isIndexSignature: ['types', 'is_index_signature', 'Prediction.Index p.now result', 'decision on four tokens'],
  isTupleElementName: ['types', 'tuple_label', 'Types.TupleLabel p.now result', 'decision on four tokens'],
  isNextTokenColonOrQuestionColon: ['types', 'tuple_label', 'Types.TupleLabel p.now result', 'decision after a name without dots'],
  isValidHeritageClauseObjectLiteral: ['declaration', 'base_start', 'Prediction.BaseStart p.now result', 'decision at an opening brace'],
  isStartOfLeftHandSideExpression: ['declaration', 'base_start', 'Prediction.BaseStart p.now result', 'decision except at a brace or implements'],
  isStartOfExpression: ['expression', 'item_start', 'Atoms.ItemStart close p.now result', 'argument start apart from a spread'],
  canFollowTypeArgumentsInExpression: ['expression', 'follows_instantiation', 'Prediction.Instantiation p.now result', 'decision unless the angle was split from a longer operator'],
  nextTokenIsNumericOrBigIntLiteral: ['types', 'starts_argument', 'Prediction.Argument p.now result', 'decision after a minus sign'],
  nextTokenIsOpenParenOrLessThan: ['types', 'starts_signature', yes + '((k ≡ 21) ⊎ (k ≡ 30))', 'decision after new in a type member'],
  nextTokenIsEqualsOrSemicolonOrColonToken: ['statement', 'starts_resource', 'Prediction.Binding plain_for p.now result', 'decision after of in a plain for header'],
  nextTokenIsIdentifierOrKeyword: ['declaration', 'class_name', 'Classes.ClassName p.now result', 'negated decision after implements'],
  isImplementsClause: ['declaration', 'class_name', 'Classes.ClassName p.now result', 'negated decision at implements'],
  canFollowContextualOfKeyword: ['statement', 'missing_list', 'Declarations.Omitted p.now result', 'decision at of'],
  nextTokenIsIdentifier: ['statement', 'missing_list', 'Declarations.Omitted p.now result', 'decision after of when one token and a closing parenthesis follow'],
  nextTokenIsStringLiteral: ['statement', 'import_phase', 'Prediction.ImportPhase p.now result', 'negated decision after defer from'],
  nextTokenIsFromKeywordOrEqualsToken: ['statement', 'import_phase', 'Prediction.ImportPhase p.now result', 'decision after type from'],
  tokenAfterImportDefinitelyProducesImportDeclaration: ['statement', 'import_phase', 'Prediction.ImportPhase p.now result', 'decision after type, together with a name'],
  nextTokenIsOpenBrace: ['declaration', 'modifier_in', 'Signatures.InMode member p.now result', 'rejection of static before a block'],
  nextTokenIsIdentifierOnSameLine: ['statement', 'declaration_step', 'Prediction.DeclAction p.old result', 'decision after interface, type or defer'],
  nextTokenIsIdentifierOrStringLiteralOnSameLine: ['statement', 'declaration_step', 'Prediction.DeclAction p.old result', 'decision after module or namespace'],
  nextTokenIsIdentifierOrKeywordOrLiteralOnSameLine: ['expression', 'contextual_operand', 'Prediction.Operand p.old result', 'decision outside an await reparse']
}

const siteDefinitions = [
  `abbrev pub FullStart : Parser → ℕ → Type 0
    FullStart p i = i ≤ p.token.start × ((stop k : ℕ) × Seen p.source.now i p.doc_token p.token.start stop k)`,
  `abbrev pub Finished : Mark → ℕ → Parser → Parser → Type 0
    Finished m k a b = (stop : ℕ) × FullStart a stop × stop ≡ a.end ×
      b ≡ record a { nodes = a.nodes ++ [ record { kind = k; start = m.start; end = stop; first = m.first } ] }`
]

const siteEvidence = {
  getNodePos: ['Parser.mark', 'scan from the end offset to the first significant byte at a valid cursor',
    '{p : Parser} → Valid (point p) → FullStart p p.end × (mark p).start ≡ p.token.start'],
  finishNode: ['Parser.finish', 'kind, children and end position at a valid cursor',
    '{m : Mark} {k : ℕ} {a b : Parser} → Valid (point a) → (b ≡ close m k a ↔ Finished m k a b)'],
  inYieldContext: ['context_name', 'yield case of the shared ContextName rule',
    '{p : Parser} → (ContextName p 127 ↔ ¬ (p.generator ≡ true))'],
  inAwaitContext: ['context_name', 'await case of the shared ContextName rule',
    '{p : Parser} → (ContextName p 135 ↔ ¬ (p.in_async ≡ true))'],
  inDisallowInContext: ['item_start', 'effect on in at the start of an argument',
    '{p : Parser} {answer : Bool} → ItemStart 22 p answer → p.token.kind ≡ 103 → (answer ≡ true ↔ ¬ (p.no_in ≡ true))']
}

export function terminalInventory(graph, load = read) {
  parserMethods(load)
  const types = load('src/parser/types.rt').split('#[cfg(test)]')[0]
  requireContract('mapped', types, {
    prediction: 'Prediction.Mapped p.now result', decision: 'MappedDecision.Test p.now result'
  }, '', '', '(p: &Parser) -> bool')
  requireContract('mapped_key', types, {
    prediction: 'Prediction.MappedKey p.now bracket result', decision: 'MappedDecision.Key p.now bracket result'
  }, '', '', '(p: &Parser, bracket: Token) -> bool')
  requireContract('context_name', types, {
    prediction: '(result ≡ true) ↔ Prediction.ContextName p.now k', decision: 'AtomDecision.Context p.now k result'
  }, '', 'pub(super)', '(p: &Parser, k: usize) -> bool')
  requireContract('peek_same_line', types, {
    prediction: 'Types.SameLine p.now result', decision: 'AtomDecision.Peek p.now result'
  }, '', 'pub(super)', '(p: &Parser) -> usize')
  if (!/^pub mod TerminalEvidence$/m.test(load('specs/Lib.antt'))) throw Error('Missing terminal evidence')
  const proofs = load('specs/TerminalEvidence.antt')
  const inventory = load('compiler-rules.tsv').trimEnd().split('\n')
  for (const [name, [target]] of Object.entries(terminals)) {
    if (!graph.has(name)) throw Error('Unreachable terminal ' + name)
    const rows = inventory.filter(row => row.startsWith(name + '\t'))
    const support = /^(?:parse|tryParse|reparse|tryReparse)/.test(name)
    if (support ? rows.length !== 1 || rows[0] !== [name, 'support', '-', target].join('\t') : rows.length) {
      throw Error('Changed terminal mapping ' + name)
    }
    if (!proofs.includes('\npub ' + name + ' :')) throw Error('Missing terminal proof ' + name)
  }
  const statements = load('src/parser/statement.rt').split('#[cfg(test)]')[0]
  requireClause('type_specifier', statements, '(result ≡ true) ↔ ModuleLookahead.TypeOnly p.now')
  requireClause('import_phase', statements, '(result ≡ true) ↔ ModuleLookahead.Phase p.now')
  requireClause('follows_instantiation', load('src/parser/expression.rt').split('#[cfg(test)]')[0],
    'TokenEvidence.Decision p.now result')
  if (!/^pub mod TokenEvidence$/m.test(load('specs/Lib.antt'))) throw Error('Missing token evidence')
  const theorems = load('specs/TokenEvidence.antt')
  const decisions = load('specs/CompilerTokens.antt')
  const result = new Map(Object.entries(terminals))
  for (const [name, [file, target, prediction, scope]] of Object.entries(tokenEvidence)) {
    if (!graph.has(name)) throw Error('Unreachable terminal ' + name)
    if (inventory.some(row => row.startsWith(name + '\t'))) throw Error('Changed terminal mapping ' + name)
    const predicate = tokenPredicate(name)
    if (!decisions.includes('\nabbrev pub ' + predicate + ' :')) throw Error('Missing token decision ' + name)
    const signature = theorems.split('\npub ' + name + ' :')[1]?.split('\n' + name + ' ')[0]
    if (!new RegExp('ts\\.' + predicate + '\\s').test(signature ?? '')) throw Error('Missing terminal proof ' + name)
    requireClause(target, load('src/parser/' + file + '.rt').split('#[cfg(test)]')[0], prediction)
    result.set(name, [target, scope])
  }
  if (!/^pub mod SiteEvidence$/m.test(load('specs/Lib.antt'))) throw Error('Missing site evidence')
  const spaced = text => text.replace(/\s+/g, ' ')
  const sites = spaced(load('specs/SiteEvidence.antt'))
  for (const [name, [target, scope, statement]] of Object.entries(siteEvidence)) {
    if (!graph.has(name)) throw Error('Unreachable terminal ' + name)
    const start = ' pub ' + name + ' :'
    if (!sites.includes(start)) throw Error('Missing site proof ' + name)
    if (!sites.includes(start + ' ' + statement + ' ' + name + ' ')) throw Error('Changed site proof ' + name)
    result.set(name, [target, scope])
  }
  if (!siteDefinitions.every(text => sites.includes(spaced(text) + ' pub '))) throw Error('Changed site definition')
  return result
}

export function missingDependencies(graph, local) {
  const callers = new Map([...graph.keys()].map(name => [name, new Set()]))
  for (const name of local) {
    if (!graph.has(name)) throw Error('Unreachable evidence ' + name)
  }
  for (const [caller, sites] of graph) {
    for (const { target } of sites) {
      if (!callers.has(target)) throw Error('Unknown dependency ' + target)
      callers.get(target).add(caller)
    }
  }
  const missing = new Map()
  for (const name of [...graph.keys()].sort()) {
    if (!local.has(name)) missing.set(name, [name])
  }
  for (const [callee, path] of missing) {
    for (const caller of callers.get(callee)) {
      if (!missing.has(caller)) missing.set(caller, [caller, ...path])
    }
  }
  return missing
}

export function compilerInventory(names, text = read('compiler-rules.tsv')) {
  const local = new Set(read('rules.tsv').trimEnd().split('\n').slice(1)
    .map(row => row.split('\t')).filter(([, scope]) => scope !== 'pending').map(([name]) => name))
  const counts = { mapped: 0, partial: 0, support: 0, pending: 0 }
  const unseen = new Set(names)
  const [header, ...rows] = text.trimEnd().split('\n')
  if (header !== 'compiler\tstatus\tproductions\tnote') throw Error('Bad compiler inventory header')
  for (const row of rows) {
    const [name, status, targets, note, extra] = row.split('\t')
    if (!unseen.delete(name)) throw Error('Unexpected compiler rule ' + name)
    const linked = status === 'mapped' || status === 'partial'
    if (!Object.hasOwn(counts, status) || extra !== undefined || !note?.trim() ||
        (status === 'mapped') !== (note === '-') || linked === (targets === '-')) {
      throw Error('Bad compiler rule ' + name)
    }
    const seen = new Set()
    for (const target of linked ? targets.split(',') : []) {
      if (!local.has(target) || seen.has(target)) throw Error('Bad production ' + name + ' ' + target)
      seen.add(target)
    }
    counts[status]++
  }
  if (unseen.size) throw Error('Missing compiler rules ' + [...unseen].join(', '))
  return counts
}

export function listInventory(sites, proofs = read('specs/ListAgreement.antt'), table = read('compiler-rules.tsv')) {
  const links = new Map()
  for (const [signature, name] of proofs.matchAll(/^pub ([\w-]+) : [^\n]+(?:\n +[^\n]+)*/gm)) {
    const context = signature.match(/\bts\.Stop(\w+)\b/)?.[1]
    if (!context) continue
    if (links.has(context)) throw Error('Duplicate stop proof for ' + context)
    links.set(context, name)
  }
  const callers = new Map(table.trimEnd().split('\n').slice(1).map(row => {
    const [name, status, targets] = row.split('\t')
    return [name, { status, targets: targets.split(',') }]
  }))
  const unused = new Set(links.keys())
  const rows = sites.map(site => {
    const proof = links.get(site.context)
    if (!proof) throw Error('Missing stop proof for ' + site.context)
    unused.delete(site.context)
    const caller = callers.get(site.caller)
    if (!caller || !['partial', 'mapped'].includes(caller.status)) throw Error('Unlinked list caller ' + site.caller)
    const productions = site.context === 'JSDocParameters' ? ['parse_jsdoc_function']
      : site.caller === 'parseParametersWorker' ? ['parse_parameters'] : caller.targets
    if (!productions.every(p => caller.targets.includes(p))) throw Error('Missing parameter list ' + site.context)
    return { ...site, productions, proof }
  })
  if (unused.size) throw Error('Unreferenced stop proofs for ' + [...unused].join(', '))
  return rows
}
