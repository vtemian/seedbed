import assert from 'node:assert/strict'

export const chainHeads = new Set(['shift.operand', 'multiplicative.operand', 'left_hand_side.primary'])
export const suffixes = new Set([
  'shift.right', 'multiplicative.divide', 'left_hand_side.property', 'left_hand_side.call',
])

export function ruleInvocations(marks) {
  const index = new Map()
  for (const mark of marks) {
    const [id, pos, end] = mark
    if (!chainHeads.has(id) && !suffixes.has(id)) continue
    assert.ok(pos < end, `Nonadvancing chain part ${mark}`)
    const key = `${id.split('.')[0]}:${pos}`
    assert.ok(!index.has(key), `Duplicate chain part at ${key}`)
    index.set(key, mark)
  }
  const used = new Set()
  const calls = []
  for (const mark of marks) {
    const [id, pos, stop] = mark
    if (suffixes.has(id)) continue
    const parts = [mark]
    let end = stop
    if (chainHeads.has(id)) {
      const owner = id.split('.')[0]
      used.add(mark)
      for (;;) {
        const next = index.get(`${owner}:${end}`)
        if (!next || !suffixes.has(next[0])) break
        assert.ok(!used.has(next), `Reused chain part ${next}`)
        used.add(next)
        parts.push(next)
        end = next[2]
      }
    }
    calls.push({ id, pos, end, parts })
  }
  for (const part of index.values()) assert.ok(used.has(part), `Orphan chain part ${part}`)
  return calls
}
