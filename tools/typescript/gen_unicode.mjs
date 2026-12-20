import { writeFileSync } from 'node:fs'
import { unicodeData } from './compare_unicode.mjs'

const chunkSize = 100

function literal(cp) {
  const hex = cp.toString(16).toUpperCase()
  return hex.length > 4 ? `0x${hex.slice(0, -4)}_${hex.slice(-4)}` : `0x${hex}`
}

function table(name, ranges) {
  const chunks = []
  for (let i = 0; i < ranges.length; i += chunkSize) chunks.push(ranges.slice(i, i + chunkSize))
  const lines = [`pub(super) fn ${name.toLowerCase()}(code: u32) -> &'static [(u32, u32)] {`]
  for (let i = 0; i < chunks.length - 1; i++) {
    const next = literal(chunks[i + 1][0][0])
    lines.push(`    ${i ? '} else if' : 'if'} code < ${next} {`, `        &${name}_${i}`)
  }
  lines.push('    } else {', `        &${name}_${chunks.length - 1}`, '    }', '}')
  for (const [i, rows] of chunks.entries()) {
    lines.push('', `const ${name}_${i}: [(u32, u32); ${rows.length}] = [`)
    for (const [lo, hi] of rows) lines.push(`    (${literal(lo)}, ${literal(hi)}),`)
    lines.push('];')
  }
  return lines.join('\n') + '\n'
}

const { start, part } = unicodeData()
const target = new URL('../../crates/seedbed_typescript/src/scanner/unicode.rs', import.meta.url)
writeFileSync(target, table('ID_START', start) + '\n' + table('ID_CONTINUE', part))
