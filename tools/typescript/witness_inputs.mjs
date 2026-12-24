import { parse } from './oracle.mjs'

const skip = new Set(['pairs', 'assignments', 'typeStarts', 'expressionErrors', 'inferRollbacks'])

function* candidates(group, text) {
  yield text
  if (group === 'types' && !/^\s*(?:let|type|async|for)\b/.test(text)) yield `type W = ${text};`
  if (group === 'expressions' && /^\s*(?:\{|(?:async\s+)?function\b|class\b)/.test(text))
    yield `const w = (${text});`
  if (group === 'modifiers' && !/^\s*(?:type|async function|export\s+\/\*)/.test(text))
    yield `type W<out ${text} ${text.trim() === 'default' ? 'interface' : 'T'}> = T;`
  if (group === 'typeParameters' && text.trimStart().startsWith('<')) yield `type W${text} = T;`
  if (group === 'parameterLists' && text.trimStart().startsWith('(')) yield `function f${text} {}`
}

export function witnessInputs(pool) {
  const inputs = []
  const seen = new Set()
  const names = new Set()
  for (const [group, rows] of Object.entries(pool)) {
    if (skip.has(group) || !Array.isArray(rows)) continue
    for (const { name, text, rule, context, tree } of rows) {
      if (typeof text !== 'string') continue
      const suffix = name?.match(/\.(d\.[mc]?ts|[mc]?ts|tsx)$/)?.[1]
      if (!suffix) continue
      if (group === 'names') {
        const key = [suffix, context, rule].join(':')
        if (!tree || names.has(key)) continue
        names.add(key)
      }
      for (const source of candidates(group, text)) {
        for (const ext of new Set([suffix, 'ts', 'tsx'])) {
          const key = ext + ':' + source
          if (seen.has(key)) continue
          seen.add(key)
          if (!parse('witness.' + ext, source).parseDiagnostics.length) inputs.push([ext, source])
        }
      }
    }
  }
  return inputs
}
