const breaks = ['\n', '\r', '\r\n', '\u2028', '\u2029']
const scalars = [...breaks, '\0', '\u0085', '\u200B', '\uFEFF', 'π', '🍐']

export function templateEscapes() {
  const cases = new Set()
  for (let code = 0; code < 128; code++) cases.add('\\' + String.fromCharCode(code))
  for (const ch of scalars) cases.add('\\' + ch)
  for (const a of '01234567') {
    for (const b of '01234567') cases.add('\\' + a + b)
  }
  for (const digits of ['000', '077', '123', '177', '200', '377']) cases.add('\\' + digits)
  for (const digits of ['0', 'F', '00', '41', '7f', 'FF']) cases.add('\\x' + digits)
  for (const digits of ['0', 'D8', 'FFF', '0000', '0061', 'D800', 'DFFF', 'FFFF']) {
    cases.add('\\u' + digits)
  }
  for (const digits of ['', '0', '41', '7F', 'FF', 'D7FF', 'D800', 'DFFF', 'E000', 'FFFF',
    '10000', '1f350', '10FFFF', '110000', '0'.repeat(96) + '41', 'F'.repeat(96)]) {
    cases.add('\\u{' + digits + '}')
    cases.add('\\u{' + digits)
  }
  return cases
}

export function templateCases() {
  const cases = new Set()
  const escapes = templateEscapes()
  for (const open of ['`', '}']) {
    function tails(body, endings) {
      for (const end of endings) cases.add(open + body + end)
    }

    const delimiters = ['`', '${']
    const flags = ['\\u0041', '\\u{42}', '\\x43', '\\8']
    for (let mask = 0; mask < 16; mask++) {
      tails(flags.filter((_, i) => mask & (1 << i)).join(''), delimiters)
    }
    for (const escape of escapes) tails(escape, delimiters)
    for (let code = 0; code < 128; code++) tails('a' + String.fromCharCode(code) + 'b', delimiters)
    for (const ch of scalars) {
      tails('α' + ch, ['', 'z`', 'z${'])
      tails('α\\' + ch, ['', 'z`', 'z${'])
    }
    for (const digit of '0123456789') {
      for (const suffix of ['8', '9', '00', '77', '78', '012', '777', '_1']) {
        tails('\\' + digit + suffix, ['`'])
      }
    }
    for (const body of ['\\', '\\x', '\\xF', '\\u', '\\u1', '\\uD8', '\\uFFF', '\\u{',
      '\\u{0', '\\u{41', '\\u{D800', '\\u{110000', '\\u{FFFFFFFF']) {
      tails(body, ['', 'G`', '_1`', '\r\n', '🍐`', '\\u0041`', '\\9${'])
    }
    for (const body of ['', 'plain', '$', '$$', '$}', '}', '\\`', '\\${x}', '\\\\', '\\\\\\$',
      '\\uD83C\\uDF50', '\\u{D83C}\\uDF50', '\\u0061b\\u{63}', '/*x*/', '//x\r\n', '\r\r\n\n']) {
      tails(body, ['', '`;next', '${0}${1}`', '${`x${y}`}tail`', '${/* } */ {x: 1}.x}`'])
    }
    for (const bad of ['🍐\\x1', '\\u{}', '\\8', '\\377', '\\u{110000}', '\\u{61!']) {
      tails(bad, ['\\', '\\x', '\\u{', '\\08`', '\\9\\x41${', '\n'])
    }
  }
  return cases
}
