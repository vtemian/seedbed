import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { categories, variant } from './rule_ids.mjs'

const prefix = 'seedbed_typescript.parser.recursive.'

function entries(manifest, results, ledger) {
  const known = new Set()
  const initial = new Set()
  const full = new Set()
  for (const row of manifest.trimEnd().split('\n').slice(1)) {
    const [id, , , stage] = row.split('\t')
    known.add(id)
    if (stage === 'shared' || stage === 'initial') initial.add(id.split('.')[0])
    if (stage === 'shared') {
      known.add('full/' + id)
      full.add('full/' + id)
    }
    if (stage === 'full') full.add(id)
  }
  const enabled = new Set()
  const direct = new Set()
  const [header, ...records] = ledger.trimEnd().split('\n')
  assert.equal(header, 'id\tfunction')
  for (const row of records) {
    const [key, fn, rest] = row.split('\t')
    assert.ok(fn && rest === undefined, `Malformed implementation row ${row}`)
    assert.ok(known.delete(key), `Invalid or duplicated implementation ID ${key}`)
    const recursive = fn.startsWith(prefix)
    if (!full.delete(key)) {
      assert.ok(!recursive, `Invalid or duplicated recursive ID ${key}`)
      continue
    }
    const rule = key.replace(/^full\//, '').split('.')[0]
    if (recursive) {
      assert.equal(fn, prefix + 'parse_' + rule)
      enabled.add(rule)
    } else {
      assert.ok(!key.startsWith('full/'), `Shared full label requires a separate parser for ${key}`)
      assert.ok(!initial.has(rule), `Initial and full entries must be separate for ${rule}`)
      assert.ok(fn.startsWith('seedbed_typescript.parser.') && fn.endsWith('.parse_' + rule),
        `Wrong leaf implementation for ${key}`)
      direct.add(rule)
    }
  }
  assert.equal(full.size, 0, `Missing full parser alternatives ${[...full]}`)
  assert.ok(enabled.size, 'No recursive entries')
  const rows = []
  for (const rule of [...enabled].sort()) {
    assert.ok(!direct.has(rule), `Mixed recursive and leaf implementations for ${rule}`)
    const kind = results.get(rule)
    assert.ok(categories.includes(kind), `Unknown parser result ${kind} for ${rule}`)
    rows.push({ rule, group: variant(kind), name: variant(rule) })
  }
  return rows
}

function rust(rows) {
  const imports = new Set(rows.map(({ group }) => group + 'Rule'))
  imports.add('Rule')
  const lines = [
    'use super::full::{Parser, Request, StageError, Value, probe_incremental};',
    'use crate::{' + [...imports].sort().join(', ') + '};', '',
    'type Reply = Result<Value, StageError>;', '',
  ]
  for (const { rule, group, name } of rows) {
    lines.push(
      `pub fn parse_${rule}(src: &[u8], s: &mut Parser, q: Request) -> Reply {`,
      `    probe_incremental(src, s, q, Rule::${group}(${group}Rule::${name}))`,
      '}', '',
    )
  }
  lines.push(
    '#[cfg(test)]', 'mod tests {',
    '    use super::{Parser, Reply, Request, StageError};',
    '    use crate::{Mode, ParseError, full::Context};', '',
    '    fn exercise(parse: fn(&[u8], &mut Parser, Request) -> Reply) {',
    '        for mode in [Mode::Ts, Mode::Tsx] {',
    '            let mut s = Parser::empty(mode);',
    '            let mut q = Request {',
    '                pos: 0,',
    '                depth: 0,',
    '                context: Context::root(),',
    '            };',
    '            assert!(matches!(',
    '                parse(b"", &mut s, q),',
    '                Err(StageError::Parse(ParseError::Exhausted))',
    '            ));',
    '            q.depth = 3;',
    '            assert!(!matches!(parse(b"x", &mut s, q), Err(StageError::Pending(_))));',
    '        }',
    '    }',
  )
  for (let start = 0; start < rows.length; start += 32) {
    const block = rows.slice(start, start + 32)
    lines.push('', '    #[test]', `    fn entries_from_${block[0].rule}() {`)
    for (const { rule } of block) lines.push(`        exercise(super::parse_${rule});`)
    lines.push('    }')
  }
  return execFileSync('rustfmt', ['--edition', '2024', '--emit', 'stdout'], {
    input: [...lines, '}', ''].join('\n'), encoding: 'utf8',
  })
}

function lean(rows, witness) {
  const dependency = witness ? 'DriverEntries' : 'DriverCallable'
  const lines = [
    'import Proofs.TypeScript.Parser.' + dependency,
    '', 'namespace seedbed_typescript', '',
  ]
  for (const { rule, group, name } of rows) {
    const fn = 'parser.recursive.parse_' + rule
    const proof = fn + '_spec'
    const constructor = name === 'Type' ? '«Type»' : name
    const target = witness ? 'coverage.recursive.parse_' + rule : proof
    lines.push(
      `theorem ${target} :`,
      `    parser.driver.EntrySpec .${rule} ${fn} :=`,
    )
    if (witness) lines.push('  @' + proof)
    else lines.push(
      '  fun src s q ctx hm hc h h32 =>',
      `    parser.driver.probe_complete_spec src s q (.${group} .${constructor}) ctx hm hc h h32`,
    )
    lines.push('')
  }
  return [...lines, 'end seedbed_typescript', ''].join('\n')
}

export function driverEntries(manifest, results, ledger) {
  const rows = entries(manifest, results, ledger)
  return [
    ['../src/parser/recursive.rs', rust(rows)],
    ['../../../lean/Proofs/TypeScript/Parser/DriverEntries.lean', lean(rows, false)],
    ['../../../lean/Proofs/TypeScript/RecursiveCoverage.lean', lean(rows, true)],
  ]
}
