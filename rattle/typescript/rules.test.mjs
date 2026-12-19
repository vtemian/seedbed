import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import test from 'node:test'
import { inventory } from './rules.mjs'

const table = readFileSync('rules.tsv', 'utf8')
const file = table.split('\n').find(row => row.startsWith('file\t'))

test('each grammar obligation occurs once', () => {
  assert.throws(() => inventory(table.replace(file + '\n', '')), /Unlisted rules file/)
  assert.throws(() => inventory(table + file + '\n'), /repeated rule file/)
  assert.throws(() => inventory(table.replace(file, 'stale' + file)), /Unknown/)
})

test('covered rules identify actual contracts', () => {
  assert.throws(() => inventory(table.replace('run=File.File', 'missing=File.File')), /Stale clause/)
  assert.throws(() => inventory(table.replace('run=File.File', 'run=File.Report')), /Stale clause/)
  assert.throws(() => inventory(table.replace(',jumps=Statements.Jumps', '')), /Unlisted grammar clause/)
  assert.throws(() => inventory(table.replace('pending\t-', 'composition\t-')), /Bad scope/)
})

test('partial proofs retain a description of the gap', () => {
  const absent = file.split('\t').slice(0, 3).join('\t') + '\t'
  assert.throws(() => inventory(table.replace(file, absent)), /Bad scope or gap/)
})
