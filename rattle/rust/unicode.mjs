import { readFileSync, writeFileSync } from 'node:fs'

if (process.versions.unicode !== '17.0') throw new Error('Use Node 26.13.1 with Unicode 17.0')

function table(name, property) {
  const ranges = []
  for (let code = 128; code <= 0x10ffff; code++) {
    if (!property.test(String.fromCodePoint(code))) continue
    const last = ranges.at(-1)
    if (last && last[1] + 1 === code) last[1] = code
    else ranges.push([code, code])
  }
  return [
    `pub(crate) const ${name}: [(u32, u32); ${ranges.length}] = [`,
    ...ranges.map(([a, b]) => `    (${a}, ${b}),`),
    '];',
    '',
  ].join('\n')
}

const path = new URL('./src/unicode.rt', import.meta.url)
const data = ['#![dialect(Rust)]\n', table('START', /\p{XID_Start}/u),
  table('PART', /\p{XID_Continue}/u)].join('\n')
if (process.argv.includes('--check')) {
  if (readFileSync(path, 'utf8') !== data) throw new Error('Run node unicode.mjs')
} else {
  writeFileSync(path, data)
}
