import { readFileSync, writeFileSync } from 'node:fs'
import ts from 'typescript'
import { reference } from './oracle.mjs'
import { atomicTypes, awaitBarrier, bindingFields, callableGuard, checkLayouts, conditionalProduction, containerFields, declarationCases, declarationChildren, declarationLookahead, docFields, docScan, expressionFields, genericProduction, inferGuard, invalidNames, jsxFields, listCases, listItemGuards, memberFields, nonArraySyntax, optionalProductions, parameterGuard, parserFunctions, primaryCases, productionEvidence, statementActions, statementCases, statementFields, templateProduction, tupleProduction, typeArguments, typeFields, typeOperators, typeSeries, typeStarts, updateCases, variableStatement, yieldCases, tokenDecisions, tokenPredicate, nodePositions, contextReaders } from './compiler.mjs'
import idStart from '@unicode/unicode-15.1.0/Binary_Property/ID_Start/code-points.mjs'
import idContinue from '@unicode/unicode-15.1.0/Binary_Property/ID_Continue/code-points.mjs'

if (ts.version !== '5.9.3') throw Error('Expected TypeScript 5.9.3')

function output(path, lines) {
  const text = lines.join('\n') + '\n'
  if (!process.argv.includes('--check')) writeFileSync(path, text)
  else if (text !== readFileSync(path, 'utf8')) throw Error(`Stale ${path}`)
}

function save(name, lines) {
  output(`src/${name}.rt`, ['#![dialect(Rust)]', '', ...lines])
}

const names = []
for (const [label, value] of Object.entries(ts.SyntaxKind)) {
  if (typeof value !== 'number' || names[value] || value > ts.SyntaxKind.JSDocNamepathType) continue
  names[value] = label.replace(/Token$/, '').replace(/Keyword$/, 'Kw')
    .replace(/([a-z])([A-Z])/g, '$1_$2').toUpperCase()
}
// Group keywords by initial and length to keep the dispatch table small. Any
// byte string can share a key, so every arm also compares the full spelling.
function keywordKey(text) {
  if (!/^[a-z]{2,11}$/.test(text)) throw Error(`Unexpected keyword ${text}`)
  return text.charCodeAt(0) + 4 * text.length
}

const kinds = names.map((name, i) => `pub const ${name}: usize = ${i};`)
kinds.push('', 'ghost { use Rattle.seedbed_typescript.specs.Keywords as keywords };', '',
  '#[total]', 'pub(crate) fn keyword(word: &[u8]) -> usize',
  '    ensures spelling { keywords.Classify word.now result }',
  '    ensures { 80 ≤ result × result ≤ 166 }', '{',
  '    let key = if word.len() >= 2 && word.len() <= 11 {',
  '        usize::from(word[0]) + 4 * word.len()',
  '    } else { 0 };',
  '    match (key, word) {')
for (let i = ts.SyntaxKind.FirstKeyword; i <= ts.SyntaxKind.LastKeyword; i++) {
  const text = ts.tokenToString(i)
  kinds.push(`        (${keywordKey(text)}, b"${text}") => return ${names[i]},`)
}
kinds.push('        _ => IDENTIFIER,', '    }', '}')

const parser = parserFunctions()
const yields = yieldCases(parser)
const update = updateCases(parser.get('isUpdateExpression'))
const kindsInCompiler = Array.from({ length: ts.SyntaxKind.Count }, (_, k) => k)
const levels = new Map()
const right = []
for (const k of kindsInCompiler) {
  const precedence = ts.getBinaryOperatorPrecedence(k)
  if (precedence === -1) continue
  const rank = precedence - ts.OperatorPrecedence.Conditional
  if (!(rank > 0)) throw Error(`Unexpected binary precedence for ${ts.SyntaxKind[k]}`)
  if (!levels.has(rank)) levels.set(rank, [])
  levels.get(rank).push(k)
  const assoc = ts.getOperatorAssociativity(ts.SyntaxKind.BinaryExpression, k)
  if (assoc === ts.Associativity.Right) right.push(k)
  else if (assoc !== ts.Associativity.Left) throw Error(`Missing associativity for ${ts.SyntaxKind[k]}`)
}

function alternatives(kinds, variable = 'k') {
  if (!kinds.length) throw Error('Empty syntax kind predicate')
  return kinds.map(k => `(${variable} ≡ ${k})`).join(' ⊎ ')
}

function listPredicates([name, test]) {
  const conditions = [alternatives(test.tokens)]
  const args = ['k']
  const types = ['ℕ']
  if (test.line) {
    args.push('line')
    types.push('Bool')
    conditions.push('(line ≡ true)')
  }
  if (test.pair) {
    args.push('next')
    types.push('ℕ')
    conditions.push(`(k ≡ ${test.pair[0]} × next ≡ ${test.pair[1]})`)
  }
  if (test.except !== undefined) conditions.push(`¬ (k ≡ ${test.except})`)
  const result = ['', `abbrev pub Stop${name} : ${types.join(' → ')} → Type 0`,
    `Stop${name} ${args.join(' ')} = ${conditions.join(' ⊎ ')}`]
  if (test.starts) {
    result.push('', `abbrev pub Start${name} : ℕ → Type 0`,
      `Start${name} k = ${alternatives(test.starts)}`)
  }
  return result
}

const lists = listCases(parser)
output('specs/CompilerLists.antt', [
  'from RattleGenerated.Prelude use ℕ, Bool, true, ◌≡◌, ◌⊎◌',
  ...[...lists].flatMap(listPredicates)
])

function statementPredicates(actions) {
  const groups = new Map()
  for (const [k, { name, guard, recovery }] of actions) {
    const rule = recovery ? 'Recovery' : guard ? guard.slice(2) : name.slice(5)
    if (!groups.has(rule)) groups.set(rule, [])
    groups.get(rule).push(k)
  }
  const tests = [...groups].flatMap(([rule, tokens]) => [
    '', `abbrev pub ${rule} : ℕ → Type 0`, `${rule} k = ${alternatives(tokens)}`
  ])
  return [
    'from RattleGenerated.Prelude use ℕ, ◌≡◌, ◌⊎◌',
    ...tests, '',
    'abbrev pub Control : ℕ → Type 0',
    'Control k = IfStatement k ⊎ DoStatement k ⊎ WhileStatement k ⊎ WithStatement k', '',
    'abbrev pub Jump : ℕ → Type 0',
    'Jump k = BreakOrContinueStatement k ⊎ ReturnStatement k ⊎ ThrowStatement k ⊎ DebuggerStatement k', '',
    'abbrev pub Fixed : ℕ → Type 0',
    'Fixed k = Block k ⊎ EmptyStatement k ⊎ Control k ⊎ ForOrForInOrForOfStatement k ⊎',
    '    SwitchStatement k ⊎ TryStatement k ⊎ Jump k', '',
    'abbrev pub Immediate : ℕ → Type 0',
    'Immediate k = FunctionDeclaration k ⊎ ClassDeclaration k ⊎ Declaration k', '',
    'abbrev pub Binding : ℕ → Type 0',
    'Binding k = LetDeclaration k ⊎ UsingDeclaration k ⊎ AwaitUsingDeclaration k', '',
    'abbrev pub Fallback : ℕ → Type 0',
    'Fallback k = ¬ (Fixed k ⊎ Recovery k ⊎ VariableStatement k ⊎ Immediate k ⊎ Binding k ⊎ StartOfDeclaration k)'
  ]
}

output('specs/CompilerStatements.antt', statementPredicates(statementActions(parser.get('parseStatement'))))

function declarationPredicates({ groups, tests }) {
  const cases = [...groups].flatMap(([name, tokens]) => {
    const guard = name[0].toUpperCase() + name.slice(1)
    return ['', `abbrev pub ${guard} : ℕ → Type 0`, `${guard} k = ${alternatives(tokens)}`]
  })
  return [
    'from RattleGenerated.Prelude use ℕ, Bool, true, false, ◌≡◌, ◌⊎◌, ◌<◌, ◌≤◌',
    ...cases, '',
    'abbrev pub Other : ℕ → Type 0',
    'Other k = ¬ (Direct k ⊎ Using k ⊎ AwaitUsing k ⊎ Typed k ⊎ Ambient k ⊎ Modifier k ⊎',
    '    Globals k ⊎ Imports k ⊎ Exports k ⊎ Advance k)', '',
    'abbrev pub Bindable : ℕ → Type 0',
    `Bindable k = (k ≡ ${tests.identifier}) ⊎ (${tests.reserved} < k)`, '',
    'abbrev pub Name : Bool → Bool → ℕ → Type 0',
    `Name gen async k = (k ≡ ${tests.identifier}) ⊎`,
    `    (¬ (k ≡ 127 × gen ≡ true) × ¬ (k ≡ 135 × async ≡ true) × ${tests.reserved} < k)`, '',
    'abbrev pub LetBinding : ℕ → Type 0',
    'LetBinding k = Bindable k ⊎ (k ≡ 19) ⊎ (k ≡ 23)', '',
    'abbrev pub Resource : ℕ → Bool → Type 0',
    'Resource k line = (Bindable k ⊎ (k ≡ 19)) × line ≡ false', '',
    'abbrev pub AfterOf : ℕ → Type 0',
    'AfterOf k = ' + alternatives(tests.of), '',
    'abbrev pub NextName : ℕ → Bool → Bool → ℕ → Bool → Type 0',
    'NextName first gen async k line = line ≡ false × (Name gen async k ⊎ (Ambient first × k ≡ 11))', '',
    'abbrev pub DeclareType : ℕ → ℕ → Type 0',
    `DeclareType first next = first ≡ ${tests.declare} × next ≡ ${tests.type}`, '',
    'abbrev pub GlobalStart : ℕ → Type 0',
    'GlobalStart k = ' + alternatives(tests.globals), '',
    'abbrev pub ImportStart : ℕ → Type 0',
    `ImportStart k = ${alternatives(tests.imports)} ⊎ (${tests.identifier} ≤ k)`, '',
    'abbrev pub SkipType : ℕ → Type 0',
    `SkipType k = k ≡ ${tests.skipType}`, '',
    'abbrev pub ExportStart : ℕ → Type 0',
    'ExportStart k = ' + alternatives(tests.exports)
  ]
}

function parameterPredicates({ identifier, reserved, patterns, receiver, rest, optional }) {
  return [
    '',
    'abbrev pub ParameterName : ℕ → Type 0',
    `ParameterName k = (k ≡ ${identifier}) ⊎ (${reserved} < k) ⊎ ${alternatives(patterns)}`, '',
    'abbrev pub receiverToken : ℕ',
    `receiverToken = ${receiver}`, '',
    'abbrev pub restToken : ℕ',
    `restToken = ${rest}`, '',
    'abbrev pub optionalToken : ℕ',
    `optionalToken = ${optional}`
  ]
}

function conditionalPredicates({ keyword, question, colon, modes }) {
  const operands = ['bound', 'trueBranch', 'falseBranch']
  return [
    '',
    'abbrev pub ConditionalStart : Bool → Bool → ℕ → Type 0',
    `ConditionalStart enabled newline k = enabled ≡ true × newline ≡ false × k ≡ ${keyword}`,
    ...modes.flatMap((mode, i) => ['', `abbrev pub ${operands[i]}Mode : Bool`, `${operands[i]}Mode = ${mode}`]),
    '',
    'abbrev pub conditionalQuestion : ℕ',
    `conditionalQuestion = ${question}`, '',
    'abbrev pub conditionalColon : ℕ',
    `conditionalColon = ${colon}`
  ]
}

function inferPredicates({ keyword, question }) {
  return [
    '',
    'abbrev pub InferStart : ℕ → Type 0',
    `InferStart k = k ≡ ${keyword}`, '',
    'abbrev pub InferCommit : Bool → ℕ → Type 0',
    `InferCommit conditional next = (conditional ≡ false) ⊎ ¬ (next ≡ ${question})`
  ]
}

function namePredicates(rows) {
  const cases = rows.map(({ head, blank, invalid, missing }) =>
    `    (k ≡ ${head} × (((next ≡ ${blank}) × code ≡ ${missing}) ⊎ (¬ (next ≡ ${blank}) × code ≡ ${invalid})))`)
  return [
    '',
    'abbrev pub DeclarationHead : ℕ → Type 0',
    'DeclarationHead k = ' + alternatives(rows.map(row => row.head)), '',
    'abbrev pub InvalidName : ℕ → ℕ → ℕ → Type 0',
    'InvalidName k next code =',
    cases.join(' ⊎\n')
  ]
}

function variablePredicates({ patterns, of, close, declaration: d }) {
  const [first, last] = d.keyword
  const [privateName, reserved, missing] = d.codes
  return [
    'abbrev pub VariableItem : ℕ → Type 0',
    `VariableItem k = ${alternatives(patterns)} ⊎ Bindable k`, '',
    'abbrev pub OmitVariables : ℕ → Bool → Bool → ℕ → ℕ → Type 0',
    `OmitVariables k gen async name next = k ≡ ${of} × Name gen async name × next ≡ ${close}`, '',
    'abbrev pub VariableHead : ℕ → Type 0',
    `VariableHead k = ${alternatives(d.heads)}`, '',
    'abbrev pub AwaitHead : ℕ → Type 0',
    `AwaitHead k = k ≡ ${d.await}`, '',
    'abbrev pub UsingHead : ℕ → Type 0',
    `UsingHead k = k ≡ ${d.using}`, '',
    'abbrev pub PrivateName : ℕ → Type 0',
    `PrivateName k = k ≡ ${d.private}`, '',
    'abbrev pub privateNameError : ℕ',
    `privateNameError = ${privateName}`, '',
    'abbrev pub DefiniteAssignment : Bool → ℕ → ℕ → Bool → Type 0',
    `DefiniteAssignment allow name k line = allow ≡ true × ¬ (${alternatives(d.patterns, 'name')}) ×`,
    `    k ≡ ${d.bang} × line ≡ false`, '',
    'abbrev pub VariableError : ℕ → ℕ → Type 0',
    `VariableError k code = let keyword = ${first} ≤ k × k ≤ ${last} in`,
    `    (keyword × code ≡ ${reserved}) ⊎ (¬ keyword × code ≡ ${missing})`
  ]
}

function listItemPredicates(items) {
  function token(name, condition) {
    return ['abbrev pub Start' + name + ' : ℕ → Type 0', 'Start' + name + ' k = ' + condition, '']
  }
  const identifier = '(' + items.identifier + ' ≤ k)'
  const literal = 'LiteralProperty k'
  return [
    ...token('ArrayBindingElements', alternatives(items.ArrayBindingElements) + ' ⊎ VariableItem k'),
    'abbrev pub StartTypeParameters : Bool → Bool → ℕ → Type 0',
    'StartTypeParameters gen async k = ' + alternatives(items.TypeParameters) + ' ⊎ Name gen async k', '',
    ...token('HeritageClauses', alternatives(items.HeritageClauses)),
    'abbrev pub LiteralProperty : ℕ → Type 0',
    literal + ' = ' + identifier + ' ⊎ ' + alternatives(items.literal), '',
    ...['EnumMembers', 'ObjectBindingElements', 'ObjectLiteralMembers'].flatMap(name =>
      token(name, alternatives(items[name]) + ' ⊎ ' + literal)),
    ...token('RestProperties', literal),
    ...['ImportAttributes', 'JsxAttributes'].flatMap(name =>
      token(name, identifier + ' ⊎ ' + alternatives(items[name])))
  ]
}

function typeStartPredicates({ ordinary, parameter, numeric, minus, paren }) {
  return [
    'abbrev pub PlainType : Bool → Bool → ℕ → Type 0',
    'PlainType gen async k = Name gen async k ⊎ ' + rangesOf(ordinary), '',
    'abbrev pub ParenthesizedStart : ℕ → Type 0',
    'ParenthesizedStart k = VariableItem k ⊎ ' + rangesOf(parameter), '',
    'abbrev pub NegativeLiteral : ℕ → ℕ → Type 0',
    `NegativeLiteral k next = k ≡ ${minus} × (${alternatives(numeric, 'next')})`, '',
    'abbrev pub typeParen : ℕ',
    `typeParen = ${paren}`, ''
  ]
}

function operatorPredicates({ prefix, ...tokens }) {
  return [
    'abbrev pub TypeOperator : ℕ → Type 0',
    'TypeOperator k = ' + alternatives(prefix), '',
    ...Object.entries(tokens).flatMap(([key, n]) => [
      `abbrev pub type_${key} : ℕ`, `type_${key} = ${n}`, ''
    ])
  ]
}

function argumentPredicates({ open, close, shift, comma, callers }) {
  return [
    'abbrev pub TryArguments : ℕ → Type 0',
    `TryArguments k = k ≡ ${open}`, '',
    'abbrev pub ReferenceArguments : Bool → ℕ → Type 0',
    `ReferenceArguments line k = line ≡ false × (TryArguments k ⊎ (k ≡ ${shift}))`, '',
    'abbrev pub ReferenceTail : Bool → Bool → Bool → ℕ → Type 0',
    'ReferenceTail query imported line k =',
    '    (query ≡ true × imported ≡ false × line ≡ false × TryArguments k) ⊎',
    '    (((query ≡ false) ⊎ (imported ≡ true)) × ReferenceArguments line k)', '',
    ...Object.entries(callers).flatMap(([key, n]) => [
      `abbrev pub ref_${key} : ℕ`, `ref_${key} = ${n}`, ''
    ]),
    'abbrev pub shiftLeft : ℕ',
    `shiftLeft = ${shift}`, '',
    'abbrev pub argumentClose : ℕ',
    `argumentClose = ${close}`, '',
    'abbrev pub argumentComma : ℕ',
    `argumentComma = ${comma}`, '',
    'abbrev pub TypeListItem : ℕ → Type 0 → Type 0',
    'TypeListItem k starts = (k ≡ argumentComma) ⊎ starts', ''
  ]
}

function genericPredicates({ open, close, constraint, fallback, comma, kind, diagnostic }) {
  const values = { genericOpen: open, genericClose: close, genericExtends: constraint, genericDefault: fallback,
    genericComma: comma, typeParameter: kind, typeParameterError: diagnostic }
  return Object.entries(values).flatMap(([name, value]) => [
    'abbrev pub ' + name + ' : ℕ', name + ' = ' + value, ''
  ])
}

const tokenHelpers = [
  'isBindingIdentifier', 'isLiteralPropertyName', 'canFollowModifier', 'canFollowExportModifier',
  'canFollowGetOrSetKeyword', 'canParseModuleExportName', 'isImportAttributeName2',
  'isBindingIdentifierOrPrivateIdentifierOrPattern', 'isHeritageClause2', 'nextTokenCanFollowModifier',
  'isIndexSignature', 'isTupleElementName', 'isValidHeritageClauseObjectLiteral',
  'nextTokenIsNumericOrBigIntLiteral', 'canFollowTypeArgumentsInExpression',
  'nextTokenIsIdentifier', 'canFollowContextualOfKeyword', 'isImplementsClause', 'nextTokenIsStringLiteral',
  'nextTokenIsFromKeywordOrEqualsToken', 'tokenAfterImportDefinitelyProducesImportDeclaration',
  'nextTokenIsOpenBrace', 'nextTokenIsIdentifierOnSameLine', 'nextTokenIsIdentifierOrStringLiteralOnSameLine',
  'nextTokenIsIdentifierOrKeywordOrLiteralOnSameLine', 'nextTokenIsOpenParenOrLessThan',
  'nextTokenIsEqualsOrSemicolonOrColonToken'
]
nodePositions(parser)
contextReaders(parser)
output('specs/CompilerTokens.antt', [
  'from RattleGenerated.Prelude use ℕ, Bool, true, ◌≡◌, ◌⊎◌, ◌<◌, ◌≤◌',
  'from Rattle.seedbed_typescript.specs.CompilerLookahead use Name',
  ...[...tokenDecisions(parser, tokenHelpers)].flatMap(([name, { formula, bools, kinds, lines }]) => [
    '', 'abbrev pub ' + tokenPredicate(name) + ' : ' +
      [...bools.map(() => 'Bool'), ...kinds.map(() => 'ℕ'), ...lines.map(() => 'Bool'), 'Type 0'].join(' → '),
    [tokenPredicate(name), ...bools, ...kinds, ...lines].join(' ') + ' =', '    ' + formula
  ])
])

const optional = optionalProductions(parser)
const statement = variableStatement(parser)
output('specs/CompilerLookahead.antt', [
  ...declarationPredicates(declarationLookahead(parser)), ...parameterPredicates(parameterGuard(parser)),
  ...namePredicates(invalidNames(parser)), ...inferPredicates(inferGuard(parser)),
  ...conditionalPredicates(conditionalProduction(parser)), '',
  ...variablePredicates(lists.get('VariableDeclarations').binding), '',
  ...listItemPredicates(listItemGuards(parser)),
  ...genericPredicates(genericProduction(parser)),
  ...typeStartPredicates(typeStarts(parser)),
  ...argumentPredicates(typeArguments(parser)),
  ...operatorPredicates(typeOperators(parser)),
  'abbrev pub ExplicitSemicolon : ℕ → Type 0',
  `ExplicitSemicolon k = k ≡ ${statement.explicit}`, '',
  'abbrev pub CanInsert : ℕ → Bool → Type 0',
  `CanInsert k line = ${alternatives(statement.implicit)} ⊎ (line ≡ true)`, '',
  'abbrev pub expectedError : ℕ',
  `expectedError = ${statement.diagnostic}`, '',
  'abbrev pub variableStatement : ℕ',
  `variableStatement = ${statement.kind}`, '',
  'abbrev pub AnnotationStart : ℕ → Type 0',
  `AnnotationStart k = k ≡ ${optional.colon}`, '',
  'abbrev pub InitializerStart : ℕ → Type 0',
  `InitializerStart k = k ≡ ${optional.equals}`, '',
  'abbrev pub DocStar : Bool → Bool → ℕ → Type 0',
  `DocStar enabled line k = enabled ≡ true × line ≡ true × k ≡ ${docScan(parser).token}`
])

function evidencePredicates(productions) {
  const modules = new Set()
  const goals = new Set()
  const proofs = []
  for (const [name, { grammar, contract, goal, projection, flag, kind, fixed = [] }] of productions) {
    modules.add(grammar)
    if (grammar === 'NamedSite') {
      modules.add('BaseProduction')
      modules.add('BaseResult')
      proofs.push('',
        'pub parseKeywordAndNoDot : {cap : ℕ} {a b : Parser} {r : Step} →',
        '    NamedSite.Keyword cap a →',
        '    (BaseProduction.Execution cap a b r ↔ NamedSite.Decision cap a b r) ×',
        '    (BaseResult.Result cap a b r → NamedSite.Decision cap a b r)',
        'parseKeywordAndNoDot {cap} h = (NamedSite.decision cap h, NamedSite.observed cap h)')
      continue
    }
    if (grammar === 'AssertionProduction' || grammar === 'TypeTemplateProduction') {
      const result = grammar.replace(/Production$/, 'Result')
      modules.add(result)
      proofs.push('',
        `pub ${name} : {cap : ℕ} {m : Mark} {a b : Parser} {r : Step} →`,
        `    (${grammar}.Execution cap m a b r ↔ ${grammar}.Meaning cap m a b r) ×`,
        `    (${result}.Result cap m a b r → ${grammar}.Meaning cap m a b r)`,
        `${name} {cap} = (${grammar}.agreement cap, λ d. d.0.0.0)`)
      continue
    }
    if (grammar === 'TupleProduction' || grammar === 'TupleMember' || grammar === 'TupleElement') {
      const root = grammar === 'TupleProduction'
      const member = grammar === 'TupleMember'
      const result = root ? 'TupleResult' : grammar + 'Result'
      modules.add(result)
      if (member) modules.add('TupleHeading')
      const args = (root ? 'm ' : '') + 'a b r'
      proofs.push('',
        `pub ${name} : {cap : ℕ} ${root ? '{m : Mark} ' : ''}{a b : Parser} {r : Step} →`,
        ...(member ? ['    TupleHeading.Site a →'] : []),
        `    (${grammar}.Execution cap ${args} ↔ ${grammar}.Meaning cap ${args}) ×`,
        `    (${result}.${member ? 'Checked' : 'Result'} cap ${args} → ${grammar}.Meaning cap ${args})`,
        `${name} {cap} ${member ? 'site ' : ''}=`,
        `    (${grammar}.agreement cap${member ? ' site' : ''}, λ d. ${member ? '(d site)' : 'd'}.0.0.0)`)
      continue
    }
    if (grammar === 'ReceiverSite') {
      for (const mod of ['BaseProduction', 'BaseResult', 'CompilerAtoms']) modules.add(mod)
      if (name === 'parseThisTypeNode') {
        for (const mod of ['LiteralProduction', 'AssertionProduction', 'AssertionResult']) modules.add(mod)
        proofs.push('',
          'pub parseThisTypeNode : {cap : ℕ} {m : Mark} {a b : Parser} {r : Step} →',
          '    (ReceiverSite.Guard cap a →',
          '        (BaseProduction.Execution cap a b r ↔ ReceiverSite.Meaning cap a b r) ×',
          '        (BaseResult.Result cap a b r → ReceiverSite.Meaning cap a b r)) ×',
          '    (ReceiverSite.Guard cap (LiteralProduction.leaf CompilerAtoms.assertsToken a) →',
          '        (AssertionProduction.Execution cap m a b r ↔ ReceiverSite.Asserted cap m a b r) ×',
          '        (AssertionResult.Result cap m a b r → ReceiverSite.Asserted cap m a b r))',
          'parseThisTypeNode {cap} =',
          '    (λ h. (ReceiverSite.agreement cap h, ReceiverSite.actual cap h),',
          '     λ h. (ReceiverSite.assertion cap h, ReceiverSite.asserted cap h))')
      } else {
        proofs.push('',
          'pub parseThisTypePredicate : {cap : ℕ} {a p b : Parser} {r : Step} →',
          '    ReceiverSite.Guard cap a → ReceiverSite.Node cap a p → CompilerAtoms.Receiver p.token.kind p.line →',
          '    (BaseProduction.Execution cap a b r ↔ ReceiverSite.Narrow cap a p b r) ×',
          '    (BaseResult.Result cap a b r → ReceiverSite.Narrow cap a p b r)',
          'parseThisTypePredicate {cap} = ReceiverSite.guarded cap')
      }
      continue
    }
    if (grammar === 'AtomBranch') {
      modules.add('BaseProduction')
      modules.add('BaseResult')
      const negative = kind === 'value'
      const form = negative ? '(AtomBranch.value negative)' : 'AtomBranch.' + kind
      const action = 'AtomBranch.Meaning cap ' + form + ' a b r'
      proofs.push('',
        `pub ${name} : {cap : ℕ} ${negative ? '{negative : Bool} ' : ''}{a b : Parser} {r : Step} →`,
        `    AtomBranch.Guard cap ${form} a →`,
        `    (BaseProduction.Execution cap a b r ↔ ${action}) ×`,
        `    (BaseResult.Result cap a b r → ${action})`,
        `${name} {cap} ${negative ? '{negative} ' : ''}h =`,
        `    (AtomBranch.agreement cap ${form} h, AtomBranch.actual cap ${form} h)`)
      continue
    }
    if (grammar === 'BaseProduction') {
      modules.add('BaseResult')
      proofs.push('',
        'pub parseNonArrayType : {cap : ℕ} {a b : Parser} {r : Step} →',
        '    (BaseProduction.Execution cap a b r ↔ BaseProduction.Meaning cap a b r) ×',
        '    (BaseResult.Result cap a b r → BaseProduction.Meaning cap a b r)',
        'parseNonArrayType {cap} = (BaseProduction.agreement cap, λ d. d.0.0)')
      continue
    }
    if (grammar === 'OperandProduction') {
      modules.add('OperandResult')
      proofs.push('',
        'pub parseTypeOperatorOrHigher : {cap : ℕ} {mode : Bool} {a b : Parser} {r : Step} →',
        '    (OperandProduction.Execution cap mode a b r ↔ OperandProduction.Meaning cap mode a b r) ×',
        '    (OperandResult.Result cap mode a b r → OperandProduction.Meaning cap mode a b r)',
        'parseTypeOperatorOrHigher {cap} = (OperandProduction.agreement cap, λ d. d.0.0.0)')
      continue
    }
    if (grammar === 'OperatorBranch') {
      modules.add('OperandProduction')
      modules.add('OperandResult')
      proofs.push('',
        'pub parseTypeOperator : {cap k : ℕ} {mode : Bool} {a b : Parser} {r : Step} →',
        '    OperatorBranch.Guard cap k a →',
        '    (OperandProduction.Execution cap mode a b r ↔ OperatorBranch.Meaning cap k mode a b r) ×',
        '    (OperandResult.Result cap mode a b r → OperatorBranch.Meaning cap k mode a b r)',
        'parseTypeOperator {cap} h = (OperatorBranch.agreement cap h, OperatorBranch.actual cap h)')
      continue
    }
    if (grammar === 'PostfixProduction') {
      for (const mod of ['OperandProduction', 'OperandResult', 'IndexProduction']) modules.add(mod)
      proofs.push('',
        'pub parsePostfixTypeOrHigher : {cap : ℕ} {mode : Bool} {m : Mark} {a b : Parser} {r : Step} →',
        '    (PostfixProduction.Plain cap a →',
        '        (OperandProduction.Execution cap mode a b r ↔ PostfixProduction.Meaning cap a b r) ×',
        '        (OperandResult.Result cap mode a b r → PostfixProduction.Meaning cap a b r) ×',
        '        (OperandProduction.Execution cap mode a b r ↔ OperandProduction.Execution cap true a b r)) ×',
        '    (IndexProduction.Execution cap m a b r ↔ IndexProduction.Meaning cap m a b r) ×',
        '    (IndexProduction.Result cap m a b r → IndexProduction.Meaning cap m a b r)',
        'parsePostfixTypeOrHigher {cap} =',
        '    (λ h. (OperandProduction.postfix-rule cap h, λ d. OperandProduction.selected cap h d.0.0.0,',
        '        OperandProduction.independent cap h), IndexProduction.agreement, λ d. d.0.0.0)')
      continue
    }
    if (grammar === 'InferProduction') {
      for (const mod of ['OperandProduction', 'OperatorBranch', 'CompilerLookahead', 'InferResult']) modules.add(mod)
      proofs.push('',
        'pub parseInferType : {cap : ℕ} {mode : Bool} {a b : Parser} {r : Step} →',
        '    (a.token.kind ≡ CompilerLookahead.type_infer →',
        '        (OperandProduction.Execution cap mode a b r ↔ InferProduction.Execution cap mode a b r)) ×',
        '    (InferProduction.Execution cap mode a b r ↔ InferProduction.Meaning cap mode a b r) ×',
        '    (InferResult.Result cap mode a b r → InferProduction.Meaning cap mode a b r)',
        'parseInferType {cap} = (OperatorBranch.inference cap, InferProduction.agreement cap, λ d. d.0.0.0)')
      continue
    }
    if (grammar === 'InferSite') {
      for (const mod of ['InferProduction', 'InferResult', 'InferAgreement', 'InferBoundResult']) modules.add(mod)
      proofs.push('',
        'pub parseTypeParameterOfInferType : {cap : ℕ} {mode : Bool} {a p b : Parser} {r : Step} →',
        '    (Skip a p → (InferSite.Execution cap mode p b r ↔ InferProduction.Parameter cap mode p b r)) ×',
        '    (InferResult.Result cap mode a b r → InferSite.Observed cap mode a b r) ×',
        '    (InferAgreement.Bound cap mode p b r ↔ InferAgreement.Meaning cap mode p b r) ×',
        '    (InferBoundResult.Result cap mode p b r → InferAgreement.Meaning cap mode p b r)',
        'parseTypeParameterOfInferType {cap} {a = a} =',
        '    (InferSite.agreement {a = a}, InferSite.observe, InferAgreement.agreement cap, λ d. d.0.0)')
      continue
    }
    if (grammar === 'SeriesResult') {
      if (name === 'parseUnionOrIntersectionType') {
        proofs.push('',
          'pub parseUnionOrIntersectionType : {cap : ℕ} {mode : Bool} {a b : Parser} {r : Step} →',
          '    (layer : SeriesResult.Layer) →',
          '    (SeriesResult.Execution layer mode cap a b r ↔ SeriesResult.Spec layer mode a cap b r) ×',
          '    (SeriesResult.Result layer cap mode a b r → SeriesResult.Spec layer mode a cap b r)',
          'parseUnionOrIntersectionType layer = (SeriesResult.equivalent layer, λ d. d.0.0)')
      } else {
        modules.add('SeriesAgreement')
        const union = name === 'parseUnionTypeOrHigher'
        const layer = union ? 'SeriesResult.union' : '(SeriesResult.intersection outer)'
        const flags = union ? 'mode' : 'mode outer'
        const args = (union ? 'Union' : 'Intersection') + ' cap ' + flags + ' a b r'
        proofs.push('',
          `pub ${name} : {cap : ℕ} {${flags} : Bool} {a b : Parser} {r : Step} →`,
          `    (SeriesResult.Execution ${layer} mode cap a b r ↔ SeriesAgreement.${args}) ×`,
          `    (SeriesResult.${args} → SeriesAgreement.${args})`,
          `${name} ${union ? '' : '{outer = outer} '}= (SeriesResult.equivalent ${layer}, λ d. d.0.0)`)
      }
      continue
    }
    if (grammar === 'ReferenceBranch') {
      for (const mod of ['ReferenceSourceDriver', 'ReferenceResult', 'CompilerLookahead']) modules.add(mod)
      const k = 'CompilerLookahead.' + kind
      const meaning = 'ReferenceBranch.Meaning cap ' + k + ' m a b r'
      proofs.push('',
        `pub ${name} : {cap : ℕ} {m : Mark} {a b : Parser} {r : Step} →`,
        `    ReferenceBranch.select cap a ≡ ${k} →`,
        `    (ReferenceSourceDriver.Parsed cap m a b r ↔ ${meaning}) ×`,
        `    (ReferenceResult.Result cap m a b r → ${meaning})`,
        `${name} {cap} h = (ReferenceBranch.agreement cap h, ReferenceBranch.actual cap h)`)
      continue
    }
    if (name === 'parseTypeArgumentsOfTypeReference') {
      for (const mod of ['ReferenceProduction', 'ReferenceResult', 'ArgumentProduction', 'ArgumentResult']) modules.add(mod)
      goals.add('type-arguments')
      proofs.push('',
        'pub parseTypeArgumentsOfTypeReference :',
        '    {cap : ℕ} {m : Mark} {q i : Bool} {a p b : Parser} {r : Step} →',
        '    (ReferenceSite.Site q i →',
        '        (ReferenceProduction.Tail cap m q i p b r ↔ ReferenceSite.Result cap m q i p b r)) ×',
        '    (ReferenceResult.Result cap m a b r →',
        '        (d : ReferenceProduction.Meaning cap m a b r) × ReferenceSite.Observed d) ×',
        '    (Run cap (type-arguments p b r) ↔ ArgumentProduction.Meaning cap p b r) ×',
        '    (ArgumentResult.Result cap p b r → ArgumentProduction.Meaning cap p b r)',
        'parseTypeArgumentsOfTypeReference {cap} =',
        '    (ReferenceSite.agreement, ReferenceSite.caller-result, ArgumentProduction.agreement cap, λ d. d.0.0.0)')
      continue
    }
    if (name === 'parseTypeParameter') {
      modules.add('GenericItemResult')
      proofs.push('',
        'pub parseTypeParameter : {cap : ℕ} {mode : Bool} {a b : Parser} {r : Step} →',
        '    GenericItemResult.Domain a →',
        '    (GenericParameter.Execution cap mode a b r ↔ GenericParameter.Item cap mode a b r) ×',
        '    (GenericParameter.Contract cap mode a b r → GenericParameter.Item cap mode a b r) ×',
        '    (GenericParameter.Execution cap mode a b r →',
        '        Verified (GenericItemResult.Spec mode a) cap b r (Ready cap 6 a))',
        'parseTypeParameter {cap} h =',
        '    (GenericParameter.parameter cap h, GenericParameter.checked cap h, GenericItemResult.result h)')
      continue
    }
    if (name === 'parseVariableStatement') {
      for (const mod of ['VariableResult', 'DirectVariable', 'StatementLookahead', 'ModifiedVariable', 'ModifiedResult']) {
        modules.add(mod)
      }
      for (const rule of ['variable-statement', 'statement', 'declaration']) goals.add(rule)
      proofs.push('',
        'pub parseVariableStatement : {cap : ℕ} {a b : Parser} {r : Step} →',
        '    (Run cap (variable-statement a b r) ↔ VariableBoundary.Statement cap a b r) ×',
        '    (VariableResult.Whole cap a b r → VariableBoundary.Statement cap a b r) ×',
        '    ((file : Bool) → DirectVariable.Direct cap (enter a) →',
        '        (Ready cap 7 a → (Run cap (statement file a b r) ↔ DirectVariable.Meaning cap a b r)) ×',
        '        (StatementLookahead.Verdict cap file a b r → DirectVariable.Meaning cap a b r)) ×',
        '    ((p : Parser) (f : Flags) → ModifiedVariable.Prefix cap a p f →',
        '        (Run cap (declaration a b r) ↔ ModifiedVariable.Meaning cap a p b r) ×',
        '        (ModifiedResult.Whole cap a b r → ModifiedVariable.Meaning cap a p b r))',
        'parseVariableStatement {cap} =',
        '    (VariableBoundary.agreement cap, λ d. d.0.0.0,',
        '     λ file guard. (DirectVariable.agreement cap {file = file} guard, λ d. (d.2 guard).0.0),',
        '     λ p f pre. (ModifiedVariable.agreement cap pre, λ d. (d.1 p f pre).0.0.0.1))')
      continue
    }
    modules.add(contract.split('.')[0])
    goals.add(goal)
    const parameter = flag ? '{flag : Bool} ' : ''
    const args = flag ? 'flag a b r' : 'a b r'
    const call = [goal, ...(flag ? ['flag'] : []), ...fixed, 'a b r'].join(' ')
    proofs.push('',
      `pub ${name} : {cap : ℕ} ${parameter}{a b : Parser} {r : Step} →`,
      `    (Run cap (${call}) ↔ ${grammar}.Meaning cap ${args}) ×`,
      `    (${contract} cap ${args} → ${grammar}.Meaning cap ${args})`,
      `${name} {cap} = (${grammar}.agreement cap, λ d. d.${projection})`)
  }
  return [
    'from RattleGenerated.Prelude use ℕ, Bool, true, false, ◌↔◌, ◌≡◌',
    'from Rattle.seedbed_typescript.types use parser-Parser as Parser, parser-Mark as Mark, parser-declaration-ModifierFlags as Flags',
    'from Rattle.seedbed_typescript.specs.Grammar use Step, Skip, enter',
    'from Rattle.seedbed_typescript.specs.DepthRoom use Ready',
    'from Rattle.seedbed_typescript.specs.ProductionLaw use Verified',
    'from Rattle.seedbed_typescript.specs.Derivations use Run',
    'from Rattle.seedbed_typescript.specs.Goals use ' + [...goals].join(', '),
    ...[...modules].map(mod => `use Rattle.seedbed_typescript.specs.${mod} as ${mod}`),
    ...proofs
  ]
}

output('specs/CompilerEvidence.antt', evidencePredicates(productionEvidence(parser)))

function callablePredicates({ angle, paren, abstract, construct, union, intersection }) {
  return [
    'abbrev pub Active : Bool → Bool → Type 0',
    'Active outer inner = (inner ≡ true) ⊎ (outer ≡ true)', '',
    'abbrev pub NonParen : Parser → Bool → Type 0',
    `NonParen a answer = ¬ (a.token.kind ≡ ${paren}) × ((answer ≡ true) ↔ (a.token.kind ≡ ${angle}))`, '',
    'abbrev pub Paren : Parser → Type 0',
    `Paren a = a.token.kind ≡ ${paren}`, '',
    'abbrev pub Constructor : Parser → Bool → Type 0',
    'Constructor a answer =',
    '    let k = a.token.kind in',
    `    (¬ (k ≡ ${abstract}) → ((answer ≡ true) ↔ (k ≡ ${construct}))) ×`,
    `    (k ≡ ${abstract} → (n : ℕ) × Nth a 1 n × ((answer ≡ true) ↔ (n ≡ ${construct})))`, '',
    'abbrev pub issue : Parser → Bool → Bool → Diagnostic',
    'issue a inner ctor =',
    `    let fn = cond inner ${intersection.fn} ${union.fn} in`,
    `    let construct = cond inner ${intersection.ctor} ${union.ctor} in`,
    '    record { code = cond ctor construct fn; offset = a.end }'
  ]
}

const { union, intersection } = typeSeries(parser)
output('specs/CompilerTypeSeries.antt', [
  'from RattleGenerated.Prelude use ℕ, Bool, true, cond, ◌↔◌, ◌≡◌, ◌⊎◌',
  'mod CompilerTypeSeries (cap : ℕ) where',
  'from Rattle.seedbed_typescript.types use parser-Parser as Parser, parser-Diagnostic as Diagnostic',
  'from Rattle.seedbed_typescript.specs.Prediction use Nth',
  'from Rattle.seedbed_typescript.specs.CompositionAt cap use Clause',
  'from Rattle.seedbed_typescript.specs.SeparatedProof cap use Series', '',
  'abbrev pub Intersection : (Bool → Bool → Clause) → Bool → Clause',
  `Intersection operand outer = Series ${intersection.op} ${intersection.kind} (operand outer)`, '',
  'abbrev pub Union : (Bool → Bool → Clause) → Clause',
  `Union operand = Series ${union.op} ${union.kind} (Intersection operand)`, '',
  ...callablePredicates(callableGuard(parser))
])

const levelTests = [...levels].sort(([a], [b]) => b - a).map(([rank, kinds]) =>
  `    (cond (${kinds.map(k => `eqb k ${k}`).join(' || ')}) ${rank}`)
output('specs/CompilerOperators.antt', [
  'from RattleGenerated.Prelude use ℕ, Bool, true, cond, eqb, ◌||◌, ◌≡◌, ◌⊎◌, ◌<◌, ◌≤◌', '',
  'abbrev pub rank : ℕ → ℕ', 'rank k =',
  ...levelTests, '    0' + ')'.repeat(levelTests.length), '',
  'abbrev pub Right : ℕ → Type 0', 'Right k = ' + alternatives(right), '',
  'abbrev pub Operand : ℕ → ℕ → ℕ → Type 0',
  'Operand k level other = (level < other) ⊎ (level ≡ other × Right k)', '',
  'abbrev pub Assign : ℕ → Type 0',
  'Assign k = ' + alternatives(kindsInCompiler.filter(k => ts.isAssignmentOperator(k))), '',
  'abbrev pub UpdateHead : Bool → ℕ → Type 0',
  'UpdateHead tsx k =',
  '    ¬ (' + alternatives(update.excluded) + ') ×',
  `    (k ≡ ${update.jsx} → tsx ≡ true)`, '',
  'abbrev pub YieldToken : Bool → ℕ → Type 0',
  'YieldToken no-in k =',
  `    ¬ (no-in ≡ true × k ≡ ${ts.SyntaxKind.InKeyword}) ×`,
  '    (' + rangesOf(yields.ordinary) + ')', '',
  'abbrev pub YieldImport : ℕ → Type 0',
  'YieldImport k = ' + alternatives(yields.afterImport)
])

function rangesOf(values) {
  const ranges = []
  for (const kind of values) {
    const last = ranges.at(-1)
    if (last && last[1] + 1 === kind) last[1] = kind
    else ranges.push([kind, kind])
  }
  const tests = ranges.map(([lo, hi]) =>
    lo === hi ? `(k ≡ ${lo})` : `(${lo} ≤ k × k ≤ ${hi})`)
  return tests.join(' ⊎ ')
}

function kindPredicate(name, accepts) {
  const values = kindsInCompiler.filter(kind =>
    kind <= ts.SyntaxKind.JSDocNamepathType && accepts({ kind }))
  return ['', `abbrev pub ${name} : ℕ → Type 0`, `${name} k =`, '    ' + rangesOf(values)]
}

function rootCases(name, cases) {
  const pairs = [...cases].filter(([, roots]) => roots.length)
    .map(([k, roots]) => {
      const test = roots.length === 1 ? `r ≡ ${roots[0]}` : `(${alternatives(roots, 'r')})`
      return `(k ≡ ${k} × ${test})`
    })
  return ['', `abbrev pub ${name} : ℕ → ℕ → Type 0`, `${name} k r =`, '    ' + pairs.join(' ⊎\n    ')]
}

const statements = statementCases(parser.get('parseStatement'))
const declarations = declarationCases(parser.get('parseDeclarationWorker'))
const primary = primaryCases(parser.get('parsePrimaryExpression'))
const nonArray = nonArraySyntax(parser)
function atomPredicates({ explicit, keyword, literal, star, question, stop, identifier, assertion }) {
  const k = ts.SyntaxKind
  const groups = { Explicit: explicit, Keyword: keyword, Literal: literal, Star: star, Question: question, Stop: stop }
  return [
    'from RattleGenerated.Prelude use ℕ, Bool, false, ◌≤◌, ◌≡◌, ◌⊎◌',
    'from Rattle.seedbed_typescript.specs.CompilerLookahead use Name', '',
    ...Object.entries(groups).flatMap(([name, values]) => [
      `abbrev pub ${name} : ℕ → Type 0`, `${name} k = ${rangesOf(values)}`, ''
    ]),
    'abbrev pub Word : ℕ → Type 0',
    `Word k = (k ≡ ${k.TypeOfKeyword}) ⊎ (k ≡ ${k.ImportKeyword}) ⊎ (${identifier} ≤ k × ¬ (Explicit k))`, '',
    'abbrev pub Primitive : ℕ → ℕ → Type 0',
    `Primitive k next = (k ≡ ${k.VoidKeyword}) ⊎ (Keyword k × ¬ (next ≡ ${k.DotToken}))`, '',
    'abbrev pub Receiver : ℕ → Bool → Type 0',
    `Receiver k line = k ≡ ${k.IsKeyword} × line ≡ false`, '',
    'abbrev pub Assertion : ℕ → Bool → Type 0',
    `Assertion k line = ${identifier} ≤ k × line ≡ false`, '',
    'abbrev pub Subject : ℕ → Type 0',
    `Subject k = (k ≡ ${k.ThisKeyword}) ⊎ Name false false k`, '',
    'abbrev pub Reserved : ℕ → Type 0',
    `Reserved k = ${k.FirstReservedWord} ≤ k × k ≤ ${k.LastReservedWord}`, '',
    ...Object.entries({ ...assertion, privateToken: k.PrivateIdentifier, receiver: k.ThisKeyword,
      assertsToken: k.AssertsKeyword, isToken: k.IsKeyword, identifier }).flatMap(([name, value]) => [
      `abbrev pub ${name} : ℕ`, `${name} = ${value}`, ''
    ]),
    'abbrev pub Function : ℕ → Type 0',
    `Function k = k ≡ ${k.OpenParenToken}`, '',
    'abbrev pub Key : Bool → Bool → ℕ → ℕ → ℕ → Type 0',
    `Key gen async k name op = k ≡ ${k.OpenBracketToken} × Name gen async name × op ≡ ${k.InKeyword}`, '',
    'abbrev pub Mapped : Bool → Bool → ℕ → ℕ → ℕ → ℕ → Type 0',
    'Mapped gen async a b c d =',
    `    (((a ≡ ${k.PlusToken}) ⊎ (a ≡ ${k.MinusToken})) × b ≡ ${k.ReadonlyKeyword}) ⊎`,
    `    (a ≡ ${k.ReadonlyKeyword} × Key gen async b c d) ⊎ Key gen async a b c`
  ]
}

function tuplePredicates({ identifier, tokens, ...values }) {
  return [
    ...Object.entries(values).flatMap(([name, value]) => [
      '', `abbrev pub tuple_${name} : ℕ`, `tuple_${name} = ${value}`
    ]),
    '', 'abbrev pub TupleLabel : ℕ → ℕ → ℕ → Type 0',
    `TupleLabel k n h = ${identifier} ≤ k × ((n ≡ tuple_colon) ⊎ (n ≡ tuple_question × h ≡ tuple_colon))`,
    '', 'abbrev pub TupleEnd : ℕ → Type 0',
    'TupleEnd k = ' + alternatives(tokens),
    '', 'abbrev pub TupleOptional : ℕ → ℕ → ℕ → Type 0',
    'TupleOptional k i j = k ≡ tuple_nullable × i ≡ j'
  ]
}

function templatePredicates(values) {
  return [
    ...Object.entries(values).flatMap(([name, value]) => [
      '', `abbrev pub template_${name} : ${typeof value === 'boolean' ? 'Bool' : 'ℕ'}`, `template_${name} = ${value}`
    ]),
    '', 'abbrev pub TemplateMore : ℕ → Type 0',
    'TemplateMore k = k ≡ template_middle'
  ]
}

output('specs/CompilerAtoms.antt', [
  ...atomPredicates(atomicTypes(parser, nonArray)),
  ...tuplePredicates(tupleProduction(parser)),
  ...templatePredicates(templateProduction(parser))
])
output('specs/CompilerKinds.antt', [
  'from RattleGenerated.Prelude use ℕ, ◌≤◌, ◌≡◌, ◌⊎◌',
  ...kindPredicate('Statement', ts.isStatement),
  ...kindPredicate('Expression', ts.isExpression),
  ...kindPredicate('Left', ts.isLeftHandSideExpression),
  ...kindPredicate('Unary', ts.isUnaryExpression),
  ...kindPredicate('ClassElement', ts.isClassElement),
  ...kindPredicate('ObjectElement', ts.isObjectLiteralElementLike),
  ...kindPredicate('TypeElement', ts.isTypeElement),
  ...kindPredicate('TypeNode', ts.isTypeNode),
  ...kindPredicate('AwaitBarrier', awaitBarrier),
  ...kindPredicate('Explicit', ({ kind }) => statements.has(kind)),
  ...rootCases('Direct', statements),
  ...kindPredicate('DeclarationToken', ({ kind }) => declarations.has(kind)),
  ...rootCases('Declaration', declarations),
  ...kindPredicate('PrimaryToken', ({ kind }) => primary.has(kind)),
  ...rootCases('Primary', primary),
  ...kindPredicate('NonArrayToken', ({ kind }) => nonArray.has(kind)),
  ...rootCases('NonArray', nonArray)
])

const fieldPredicates = new Map()
const existing = new Set(['Statement', 'Expression', 'TypeNode', 'ClassElement', 'TypeElement'])

const jsx = jsxFields()
const bindings = bindingFields()

function declaredUnion(layouts, kind, key, name) {
  const { type } = layouts.get(kind).fields.find(f => f.key === key)
  const values = new Set(type.split(' | ').map(member => ts.SyntaxKind[member]))
  if (values.has(undefined) || values.size === 0) throw Error('Unknown member of ' + name)
  return [type, [name, n => values.has(n.kind)]]
}

const unions = new Map([
  declaredUnion(jsx, ts.SyntaxKind.JsxAttribute, 'initializer', 'JsxAttributeValue'),
  declaredUnion(bindings, ts.SyntaxKind.BindingElement, 'propertyName', 'PropertyName'),
  ['Identifier | ThisTypeNode', ['PredicateName', n => ts.isIdentifier(n) || ts.isThisTypeNode(n)]],
  ['ReadonlyKeyword | PlusToken | MinusToken', ['MappedReadonly', n =>
    [ts.SyntaxKind.ReadonlyKeyword, ts.SyntaxKind.PlusToken, ts.SyntaxKind.MinusToken].includes(n.kind)]],
  ['QuestionToken | PlusToken | MinusToken', ['MappedQuestion', n =>
    [ts.SyntaxKind.QuestionToken, ts.SyntaxKind.PlusToken, ts.SyntaxKind.MinusToken].includes(n.kind)]],
  ['NullLiteral | BooleanLiteral | LiteralExpression | PrefixUnaryExpression', ['TypeLiteralValue', n =>
    n.kind === ts.SyntaxKind.NullKeyword || ts.isBooleanLiteral(n) || ts.isLiteralExpression(n) || ts.isPrefixUnaryExpression(n)]]
])

function fieldKind(type) {
  if (type === 'TypeNode | NamedTupleMember') return 'ts.TypeNode'
  if (unions.has(type)) {
    const [name, accepts] = unions.get(type)
    fieldPredicates.set(name, kindPredicate(name, accepts))
    return name
  }
  type = type.replace(/^Token<SyntaxKind\.(\w+)>$/, '$1')
  if (existing.has(type)) return 'ts.' + type
  if (type === 'ObjectLiteralElementLike') return 'ts.ObjectElement'
  if (type === 'TemplateMiddle | TemplateTail') type = 'TemplateMiddleOrTemplateTail'
  if (type === 'UnaryExpression') return 'ts.Unary'
  if (type === 'LeftHandSideExpression') return 'ts.Left'
  if (type === 'ModuleBody | JSDocNamespaceDeclaration') type = 'ModuleBody'
  if (!/^[A-Z][a-zA-Z]*$/.test(type)) throw Error('Unsupported syntax child ' + type)
  if (fieldPredicates.has(type)) return type
  const exact = ts.SyntaxKind[type === 'ParameterDeclaration' ? 'Parameter' : type]
  const accepts = Number.isInteger(exact) ? node => node.kind === exact : ts['is' + type]
  if (!accepts) throw Error('Missing SyntaxKind predicate for ' + type)
  fieldPredicates.set(type, kindPredicate(type, accepts))
  return type
}

function nodeLayout(kind, { name, fields }) {
  const constructor = name.replace(/^JSDoc/, 'js-doc').replace(/([a-z])([A-Z])/g, '$1-$2').toLowerCase()
  if (!fields.length) return [`    ${constructor} : Layout ${kind} nil`]
  const keys = fields.map(f => 'slot-' + f.key)
  const constraints = new Map(fields.map(({ type, array, optional }, i) => {
    if (type === null) return [keys[i], 'InternalModifiers']
    if (type === 'never') return [keys[i], 'Absent']
    const mode = array ? 'Many' : optional ? 'Optional' : 'One'
    return [keys[i], `${mode} ${fieldKind(type)}`]
  }))
  const parameters = [...keys].sort()
  const view = keys.reduceRight((x, y) => `(join ${y} ${x})`)
  return [
    `    ${constructor} : {${parameters.join(' ')} : View} →`,
    ...parameters.map(key => `        ${constraints.get(key)} ${key} →`),
    `        Layout ${kind} ${view}`
  ]
}

const syntax = [...statementFields(), ...expressionFields(), ...typeFields(), ...jsx, ...bindings,
  ...containerFields(), ...declarationChildren(), ...memberFields(), ...docFields()]
checkLayouts(syntax.map(([kind]) => kind))
const layouts = syntax.flatMap(([kind, node]) => nodeLayout(kind, node))
output('specs/CompilerFields.antt', [
  'from RattleGenerated.Prelude use ℕ, ◌≤◌, ◌≡◌, ◌⊎◌',
  'from Rattle.seedbed_typescript.specs.Forest use View, add, nil',
  'from Rattle.seedbed_typescript.specs.Fields use Item, join',
  'use Rattle.seedbed_typescript.specs.CompilerKinds as ts',
  ...[...fieldPredicates.values()].flat(), '',
  'abbrev pub One : (ℕ → Type 0) → View → Type 0',
  'One p v = (start stop : ℕ) × Item p start stop v', '',
  'abbrev pub Optional : (ℕ → Type 0) → View → Type 0',
  'Optional p v = (v ≡ nil) ⊎ One p v', '',
  'pub data Many (p : ℕ → Type 0) : View → Type 0 where',
  '    empty : Many p nil',
  '    append : {v kids : View} {k start stop : ℕ} →',
  '        Many p v → p k → Many p (add v k start stop kids)', '',
  'abbrev pub InternalModifiers : View → Type 0',
  'InternalModifiers v = Many ModifierLike v', '',
  'abbrev pub Absent : View → Type 0',
  'Absent v = v ≡ nil', '',
  'pub data Layout : ℕ → View → Type 0 where',
  ...layouts
])

function notation(items) {
  return items.length ? `[ ${items.join(', ')} ]` : '[]'
}

function blockTrace(source) {
  let i = 0
  function forest() {
    if (i === source.length || source[i] === '}') return 'done'
    if (source[i++] === ';') return `(semi (grind) ${forest()})`
    if (source[i - 1] !== '{') throw Error('Expected a block')
    const inside = forest()
    if (source[i++] !== '}') throw Error('Expected a closing brace')
    return `(brace (grind) ${inside} (grind) ${forest()})`
  }
  const proof = forest()
  if (i !== source.length) throw Error('Unexpected trailing bytes')
  return proof
}

function jumpTrace(spans) {
  const end = spans.length - 1
  let i = 0
  function forest() {
    if (i === end) return 'statement.empty'
    const at = i++
    const stop = i
    const semi = spans[i].kind === ts.SyntaxKind.SemicolonToken
    if (semi) i++
    else if (i !== end) throw Error('Expected jump terminator')
    const term = semi ? 'inl (refl, refl, refl)' : 'inr (grind)'
    const separator = `(${spans[stop].token}, false, a${stop}.1, ${term})`
    return `(statement.leaf {t = ${spans[at].token}} a${at} (inr (grind, ${separator})) ${forest()})`
  }
  return `(${spans[0].token}, ${spans[end].token}, ${spans[end].start}, a0, refl, ${forest()}, a${end}, refl, refl, refl)`
}

function singleTrace(spans, proof) {
  const end = spans.length - 1
  const semi = spans[end - 1].kind === ts.SyntaxKind.SemicolonToken
  const last = semi ? end - 1 : end
  const term = semi
    ? `inr (refl, ${spans[end].token}, a${end}, refl, refl, refl, refl)`
    : 'inl (refl, refl, refl, refl)'
  const head = `${proof} {t = ${spans[0].token}} {u = ${spans[last].token}}`
  const stop = `(a${last}, ${term})`
  if (proof === 'variable.pattern' && last === 3) {
    return `(${head} {v = ${spans[1].token}} {w = ${spans[2].token}} a0 refl refl a1 a2 (grind) ${stop})`
  }
  if (proof === 'arith.binary' && last === 3) {
    return `(${head} {op = ${spans[1].token}} {v = ${spans[2].token}} a0 (grind) refl a1 (grind) a2 (grind) ${stop})`
  }
  if (last !== 1) throw Error('Unexpected tokens for ' + proof)
  const kind = proof === 'atom.literal' ? '(grind)' : 'refl'
  return `(${head} a0 ${kind} refl ${stop})`
}

function example(name, source, proof = 'block') {
  function expected(mode) {
    const ts = reference('example.ts', mode, source)
    const tsx = reference('example.tsx', mode, source)
    if (JSON.stringify(ts) !== JSON.stringify(tsx)) throw Error(`Dialect difference in ${name}`)
    return ts
  }
  const bytes = notation([...Buffer.from(source)])
  let cursor = 0
  const spans = expected('tokens').rows.map(row => {
    const [kind, start, end] = row.split(' ').map(Number)
    if (start !== cursor || end < start || (end === start) !== (kind === ts.SyntaxKind.EndOfFileToken)) {
      throw Error('Expected adjacent token spans for ' + name)
    }
    cursor = end
    return { kind, start, end, token: 'token ' + row }
  })
  if (cursor !== Buffer.byteLength(source) || spans.at(-1).kind !== ts.SyntaxKind.EndOfFileToken) {
    throw Error('Expected a complete scan of ' + name)
  }
  const tokens = spans.map(span => span.token)
  const trail = tokens.slice(0, -1)
  const result = expected('tree')
  const rows = result.rows.map(row => 'node ' + row)
  const answer = result.status ? result.rows[0].replace(/^error /, 'failure ') : 'Ok ' + notation(rows)
  const lines = [
    '', `pub ${name} : Agrees ${bytes}`,
    `    ${notation(tokens)}`, `    (${answer})`, `${name} =`
  ]
  let prefix = 'begin'
  for (const [i, { token, start, kind, end }] of spans.entries()) {
    const eof = kind === ts.SyntaxKind.EndOfFileToken
    if (eof && proof === 'block') break
    let raw = 'grind only (with_elements)'
    let clean = 'refl'
    if (kind === ts.SyntaxKind.NumericLiteral && end === start + 1) {
      lines.push(`    let n${i} = atom.decimal ${bytes} ${start} (${token}) refl (grind with_elements) refl refl refl refl refl in`)
      raw = `grind only (n${i}, with_elements)`
    }
    if (kind >= ts.SyntaxKind.FirstKeyword && kind <= ts.SyntaxKind.LastKeyword) {
      const word = ts.tokenToString(kind)
      if (Buffer.from(source).subarray(start, end).toString() !== word) throw Error('Expected a literal keyword')
      let tail = 'words.last'
      for (let j = start + 1; j < end; j++) tail = '(words.more refl ' + tail + ')'
      lines.push(`    let w${i} = words.word ${bytes} (${token}) refl refl (grind) (grind) (grind) (grind with_elements)`,
        `        refl ${tail} (grind with_elements) (kw.hit (kw.kw-${word} (grind with_elements))) in`)
      raw = `grind only (w${i}.0, with_elements)`
      clean = `w${i}.1`
    }
    lines.push(`    let t${i} : Raw ${bytes} ${start} (${token}) = ${raw} in`)
    if (proof !== 'block') lines.push(`    let a${i} : statement.At ${bytes} ${start} (${token}) =`,
      `        (false, found empty t${i} (grind with_elements), refl, ${clean}) in`)
    if (!eof) prefix = `(next {t = ${token}} ${prefix} t${i} (grind with_elements))`
  }
  const scan = `(${notation(trail)}, ${prefix}, grind with_elements)`
  if (result.status) {
    if (!/^;*[})\]]$/.test(source)) throw Error('Expected an unmatched delimiter')
    let proof = ''
    for (const [i, t] of trail.entries()) {
      const look = `(found empty t${i} (grind with_elements))`
      const args = `{t = ${t}} {line = false} ${look}`
      proof += i + 1 === trail.length ? `(bad.invalid ${args} (grind) (grind))`
        : `(bad.semi ${args} (grind) (grind) `
    }
    lines.push('    reject (grind with_elements)', '        ' + scan, '        ' + proof + ')'.repeat(trail.length - 1))
  } else {
    const [accept, trace] = proof === 'block' ? ['accept', blockTrace(source)]
      : proof === 'jump' ? ['words.accept', jumpTrace(spans)]
        : ['single.accept', singleTrace(spans, proof)]
    lines.push(`    ${accept} ${notation(rows.slice(0, -2))} (grind with_elements)`,
      '        ' + scan, '        ' + trace + ' (grind with_elements)')
  }
  return lines
}

output('specs/CompilerExamples.antt', [
  'from RattleGenerated.Prelude use ℕ, [], ◌∷◌, Ok, Err, false, inl, inr, refl',
  'from Rattle.core.specs.Lemmas.Auto use with_elements',
  'from Rattle.seedbed_typescript.types use lexer-Token as Token, parser-Node as Node',
  'from Rattle.seedbed_typescript.specs.File use Output',
  'from Rattle.seedbed_typescript.specs.Lexeme use Raw, begin, next, found, empty',
  'from Rattle.seedbed_typescript.specs.BlockGrammar use semi, brace, empty as done',
  'from Rattle.seedbed_typescript.specs.Examples use Agrees, accept, reject',
  'use Rattle.seedbed_typescript.specs.Keywords as kw',
  'use Rattle.seedbed_typescript.specs.WordExamples as words',
  'use Rattle.seedbed_typescript.specs.SingleExample as single',
  'use Rattle.seedbed_typescript.specs.VariableExample as variable',
  'use Rattle.seedbed_typescript.specs.LiteralExample as atom',
  'use Rattle.seedbed_typescript.specs.InfixExample as arith',
  'use Rattle.seedbed_typescript.specs.StatementGrammar as statement',
  'use Rattle.seedbed_typescript.specs.InvalidFile as bad', '',
  'abbrev token : ℕ → ℕ → ℕ → Token',
  'token k i j = record { kind = k; start = i; end = j; code = 0; offset = 0 }', '',
  'abbrev node : ℕ → ℕ → ℕ → ℕ → Node',
  'node k i j f = record { kind = k; start = i; end = j; first = f }', '',
  'abbrev failure : ℕ → ℕ → Output',
  'failure c i = Err record { code = c; offset = i }',
  ...example('blank', ''),
  ...example('semicolon', ';'),
  ...example('block', '{}'),
  ...example('nested', ';{;{}}'),
  ...example('siblings', '{;}{};'),
  ...['break', 'continue', 'return', 'debugger'].flatMap(word => [
    ...example('bare-' + word, word, 'jump'),
    ...example('terminated-' + word, word + ';', 'jump')
  ]),
  ...example('successive-jumps', 'break;continue;return', 'jump'),
  ...example('successive-terminated', 'debugger;return;', 'jump'),
  ...example('bare-var', 'var', 'variable.bare'),
  ...example('terminated-var', 'var;', 'variable.bare'),
  ...[['array', '[]'], ['object', '{}']].flatMap(([name, pattern]) => [
    ...example('var-' + name, 'var' + pattern, 'variable.pattern'),
    ...example('var-' + name + '-semi', 'var' + pattern + ';', 'variable.pattern')
  ]),
  ...['true', 'false', 'this', 'null', '0', '7'].flatMap(text => [
    ...example('literal-' + text, text, 'atom.literal'),
    ...example('literal-' + text + '-semi', text + ';', 'atom.literal')
  ]),
  ...[['sum', '0+1'], ['product', '7*2'], ['left-word', 'false+1'], ['right-word', '0*true']].flatMap(([name, text]) => [
    ...example(name, text, 'arith.binary'),
    ...example(name + '-semi', text + ';', 'arith.binary')
  ]),
  ...example('closing-brace', '}'),
  ...example('closing-paren', ')'),
  ...example('closing-bracket', ']'),
  ...example('late-brace', ';}'),
  ...example('late-paren', ';;)'),
  ...example('late-bracket', ';;;]')
])

const keywords = Object.entries(ts.textToKeywordObj).sort((a, b) => a[1] - b[1])
if (keywords.length !== 84 || keywords.some(([, kind], i) => kind !== 83 + i)) {
  throw Error('Expected the 84 keyword kinds of TypeScript 5.9.3')
}

// The index selects one candidate. A matching length and every byte of the
// spelling are still required. Row zero represents all unused slots.
const slots = Array(512).fill(0)
const rows = [Array(15).fill(0).concat(ts.SyntaxKind.Identifier)]
for (const [text, kind] of keywords) {
  const b = [...Buffer.from(text)]
  const hash = (7 * b[0] + 4 * b[1] + 26 * b.at(-1) + 11 * b.length) % slots.length
  if (slots[hash]) throw Error(`Keyword hash collision at ${text}`)
  slots[hash] = rows.length
  rows.push([...b, ...Array(14 - b.length).fill(0), b.length, kind])
}
const slotLines = Array.from({ length: 16 }, (_, i) =>
  '    ' + slots.slice(32 * i, 32 * (i + 1)).join(', ')).join(',\n')
const rowLines = rows.map(row => '    [ ' + row.join(', ') + ' ]').join(',\n')
// Preselect the 16-byte candidate for every hash. The compact slots
// still define the reference lookup and its exhaustive test.
const candidates = Array.from({ length: slots.length / 8 }, (_, i) =>
  '    ' + slots.slice(8 * i, 8 * i + 8).map(slot => `ROWS[${slot}]`).join(', ')).join(',\n')
kinds.push('', 'pub(crate) const SLOTS: [u8; 512] = [', slotLines, '];', '',
  'pub(crate) const ROWS: [[u8; 16]; 85] = [', rowLines, '];', '',
  'pub(crate) const CANDIDATES: [[u8; 16]; 512] = [', candidates, '];')
save('kind', kinds)

output('specs/KeywordRows.antt', [
  'from RattleGenerated.Prelude use List, ℕ, [], ◌∷◌, length, refl, inl, inr, ◌≡◌, ◌≤◌, ◌+◌, ◌⊎◌',
  'from Prim.Native.Nat use zero, ◌*◌, ◌-◌, ◌%◌',
  'from native.List use take, get_or',
  'use Rattle.seedbed_typescript.specs.Keywords as rule', '',
  'abbrev pub slots : List ℕ', 'slots = [', slotLines, ']', '',
  'abbrev pub rows : List (List ℕ)', 'rows = [', rowLines, ']', '',
  'abbrev pub hash : List ℕ → ℕ',
  'hash w = (7 * get_or w 0 0 + 4 * get_or w 1 0 + 26 * get_or w (length w - 1) 0 + 11 * length w) % 512', '',
  'abbrev pub pick : List ℕ → List ℕ',
  'pick w = get_or rows (get_or slots (hash w) 0) []', '',
  'abbrev pub Valid : List ℕ → Type 0',
  'Valid r = length r ≡ 16 × 80 ≤ get_or r 15 0 × get_or r 15 0 ≤ 166 ×',
  '    ((get_or r 14 0 ≡ 0) ⊎ rule.Spelling (take (get_or r 14 0) r) (get_or r 15 0))', '',
  'abbrev pub All : List (List ℕ) → Type 0', 'All [] = zero ≡ zero',
  'All (r ∷ rs) = Valid r × All rs', '',
  'pub valid : All rows', 'valid = ((refl, grind, grind, inl refl),',
  ...keywords.map(([w]) =>
    `    ((refl, grind, grind, inr (rule.kw-${w} (${Array(w.length + 1).fill('refl').join(', ')}))),`),
  '    refl' + ')'.repeat(rows.length), '',
  ...Array.from({ length: 12 }, (_, n) => [
    `whole-${n} : (w : List ℕ) → length w ≡ ${n} →`,
    '    w ≡ ' + (n ? '[ ' + Array.from({length: n}, (_, i) => `get_or w ${i} 0`).join(', ') + ' ]' : '[]'),
    `whole-${n} [] h = ${n ? 'absurd (grind only (h))' : 'refl'}`,
    `whole-${n} (x ∷ xs) h = ` + (n ? `λ i. x ∷ whole-${n - 1} xs (grind only (h)) i` : 'absurd (grind only (h))'), ''
  ]).flat(),
  'pub located : {w : List ℕ} {k : ℕ} → rule.Spelling w k →',
  '    2 ≤ length w × length w ≤ 11 × get_or (pick w) 14 0 ≡ length w × take (length w) (pick w) ≡ w',
  ...keywords.flatMap(([w]) => [
    `located {w} (rule.kw-${w} h) =`,
    `    let exact : w ≡ [ ${[...Buffer.from(w)].join(', ')} ] = grind only (whole-${w.length} w h.0, h) in`,
    '    rw exact (grind, grind, refl, refl)'
  ])
])

function spellingIndex(entries, [field, ...rest] = [-1, 0, 1, 3]) {
  if (entries.length === 1) return String(entries[0][1])
  if (field === undefined) throw Error('Indistinguishable keyword spellings')
  const groups = new Map()
  for (const entry of entries) {
    const key = field === -1 ? entry[0].length : entry[0].charCodeAt(field)
    if (!Number.isInteger(key)) throw Error('Missing distinguishing byte')
    if (!groups.has(key)) groups.set(key, [])
    groups.get(key).push(entry)
  }
  const input = field === -1 ? 'length word' : `get_or word ${field} 0`
  const choices = [...groups].map(([value, group]) => [value, spellingIndex(group, rest)])
  const fallback = choices.pop()[1]
  return choices.reduceRight((tail, [value, index]) =>
    `cond (eqb (${input}) ${value}) (${index}) (\n    ${tail})`, fallback)
}

function keywordBytes(text) {
  return Array.from(text, (c, i) => `get_or word ${i} 0 ≡ ${c.charCodeAt(0)}`)
}

output('specs/Keywords.antt', [
  'from native.List use get_or',
  'from RattleGenerated.Prelude use List, ℕ, length, cond, eqb, inl, inr, ◌≡◌, ◌≤◌, ◌⊎◌', '',
  'pub data Spelling (word : List ℕ) : ℕ → Type 0 where',
  ...keywords.flatMap(([text, kind]) => {
    const bytes = keywordBytes(text)
    return [`    kw-${text} : (length word ≡ ${text.length} ×`,
      `        ${bytes.join(' × ')}) → Spelling word ${kind}`]
  }),
  '',
  'pub data Classify (word : List ℕ) : ℕ → Type 0 where',
  '    hit : {k : ℕ} → Spelling word k → Classify word k',
  '    miss : ((k : ℕ) → Spelling word k → ⊥) → Classify word 80',
  '',
  'abbrev index : List ℕ → ℕ',
  'index word =',
  '    ' + spellingIndex(keywords),
  '',
  'identified : {word : List ℕ} {k : ℕ} → Spelling word k → index word ≡ k',
  ...keywords.map(([text]) => `identified (kw-${text} h) = grind only (h)`),
  '',
  'pub unique : {word : List ℕ} {k n : ℕ} → Classify word k → Classify word n → k ≡ n',
  'unique (hit a) (hit b) = grind only (identified a, identified b)',
  'unique (hit {k} a) (miss b) = absurd (b k a)',
  'unique (miss a) (hit {k} b) = absurd (a k b)',
  'unique (miss _) (miss _) = grind',
  '',
  'abbrev Result : List ℕ → Type 0',
  'Result word = (k : ℕ) × Classify word k × 80 ≤ k × k ≤ 166',
  ...keywords.flatMap(([text, kind]) => {
    const bytes = keywordBytes(text)
    return ['', `abbrev spells-${text} : List ℕ → Type 0`,
      `spells-${text} word = length word ≡ ${text.length} ×`, `    ${bytes.join(' × ')}`, '',
      `try-${text} : (word : List ℕ) → (¬ (spells-${text} word) → Result word) → Result word`,
      `try-${text} word next =`,
      `    let cases : spells-${text} word ⊎ ¬ (spells-${text} word) = grind in`,
      '    elim cases [',
      `      | inl h ↦ (${kind}, hit (kw-${text} h), grind, grind)`,
      '      | inr h ↦ next h', '    ]']
  }),
  '',
  'pub total : (word : List ℕ) → Result word',
  'total word =',
  ...keywords.map(([text]) => `    try-${text} word (λ no-${text}.`),
  '    (80, miss (λ k h. elim h as (λ k _. ⊥) [',
  ...keywords.map(([text]) => `      | kw-${text} x ↦ no-${text} x`),
  '    ]), grind, grind)' + ')'.repeat(keywords.length)
])

const keywordProof = [
  'from RattleGenerated.Prelude use ThisTarget',
  'mod Keywords {𝓁} ⦃this_target : ThisTarget⦄ where',
  'use Rattle.seedbed_typescript.crate.needs {𝓁} as needs',
  'use Rattle.seedbed_typescript.specs.Keywords as rule',
  'from Rattle.core.specs.Lemmas.Auto use with_elements'
]
const goals = new Map()
function fresh(base) {
  const count = (goals.get(base) ?? 0) + 1
  goals.set(base, count)
  return count === 1 ? base : base + '-' + count
}

const misses = []
// The compiler numbers the successful branches in dispatch order.
const buckets = new Map()
for (const [text] of keywords) {
  const key = keywordKey(text)
  if (!buckets.has(key)) buckets.set(key, [])
  buckets.get(key).push(text)
}
for (const text of [...buckets.values()].flat()) {
  const final = text.charCodeAt(text.length - 1)
  const suffix = fresh('then-eq' + final)
  const goal = `kind-keyword-returns-${suffix}-clause-spelling`
  keywordProof.push('', `pub ${goal} :`, `    needs.${goal}-goal`,
    `${goal} known = rule.hit (rule.kw-${text} (grind with_elements))`)
  misses.push(`      | rule.kw-${text} exact ↦ grind only (known.match.branch, known.after-if-len-ge2, known.len, known.target-width, exact, with_elements)`)
}

keywordProof.push('', 'pub kind-keyword-returns-clause-spelling :',
  '    needs.kind-keyword-returns-clause-spelling-goal',
  'kind-keyword-returns-clause-spelling known =',
  '    rule.miss (λ k h. elim h as (λ k _. ⊥) [', ...misses, '    ])')
output('proofs/Keywords.antt', keywordProof)

const operators = new Map()
for (let i = ts.SyntaxKind.FirstPunctuation; i <= ts.SyntaxKind.LastPunctuation; i++) {
  const text = ts.tokenToString(i)
  if (text.startsWith('>') && text.length > 1 || text === '</') continue
  if (!operators.has(text[0])) operators.set(text[0], [])
  operators.get(text[0]).push([text, names[i]])
}
const dispatch = ['use crate::ascii::byte_at;', 'use crate::kind::*;', '',
  'ghost { from native.List use get_or };',
  'ghost { use Rattle.seedbed_typescript.specs.Lexeme as lexeme };', '',
  '#[total]', 'pub(crate) fn punctuation(s: &[u8], i: usize) -> (usize, usize)',
  '    requires { i < length s.now }',
  '    ensures choice {',
  '        result ≡ lexeme.symbol (get_or s.now i 0) (get_or s.now (i + 1) 0) (get_or s.now (i + 2) 0)',
  '    }',
  '    ensures { ¬ (result.0 ≡ 1) × 0 < result.1 × i + result.1 ≤ length s.now }',
  '{', '    match s[i] {']
for (const [first, choices] of operators) {
  for (const [word, kind] of choices.sort(([a], [b]) => b.length - a.length)) {
    const guard = [...word.slice(1)].map((c, i) => `byte_at(s, i + ${i + 1}) == b'${c}'`)
    if (word === '?.') guard.push('!byte_at(s, i + 2).is_ascii_digit()')
    const condition = guard.length ? ' if ' + guard.join(' && ') : ''
    dispatch.push(`        b'${first}'${condition} => (${kind}, ${word.length}),`)
  }
}
dispatch.push('        _ => (UNKNOWN, 1),', '    }', '}')
save('punctuation', dispatch)

function table(name, points, oracle) {
  const members = new Set(points)
  const ranges = []
  let start
  for (let i = 128; i <= 0x10ffff; i++) {
    if (members.has(i) !== oracle(i, ts.ScriptTarget.Latest)) {
      throw Error(`${name} differs from TypeScript at U+${i.toString(16)}`)
    }
    if (members.has(i)) start ??= i
    else if (start !== undefined) {
      ranges.push(`    (${start}, ${i - 1}),`)
      start = undefined
    }
  }
  return [`pub(crate) const ${name}: [(u32, u32); ${ranges.length}] = [`, ...ranges, '];']
}
save('unicode', [
  ...table('START', idStart, ts.isIdentifierStart), '',
  ...table('PART', idContinue, ts.isIdentifierPart)
])

function compilerRanges(name, accepts) {
  const rows = [`unfoldable pub ${name} : List (ℕ × ℕ)`, `${name} = [`]
  const ranges = []
  for (let i = 128; i <= 0x10ffff; i++) {
    if (!accepts(i, ts.ScriptTarget.Latest)) continue
    const start = i
    while (i < 0x10ffff && accepts(i + 1, ts.ScriptTarget.Latest)) i++
    ranges.push(`(${start}, ${i})`)
  }
  for (let i = 0; i < ranges.length; i += 6) {
    rows.push('    ' + ranges.slice(i, i + 6).join(', ') + (i + 6 < ranges.length ? ',' : ''))
  }
  return [...rows, ']']
}

output('specs/Tables.antt', [
  'from RattleGenerated.Prelude use List, ℕ, [], ◌∷◌', '',
  ...compilerRanges('starts', ts.isIdentifierStart), '',
  ...compilerRanges('parts', ts.isIdentifierPart)
])
