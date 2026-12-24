export function stringCases() {
  const cases = new Set()
  for (const quote of ["'", '"']) {
    const other = quote === '"' ? "'" : '"'
    function tails(head, endings) {
      for (const end of endings) cases.add(quote + head + end)
    }

    for (let code = 0; code < 128; code++) {
      const ch = String.fromCharCode(code)
      tails('\\' + ch, [quote])
      if (ch !== quote) tails('a' + ch, ['b' + quote])
    }
    for (const ch of ['\0', '\r', '\n', '\r\n', '\u2028', '\u2029', '\u0085', 'π', '🍐']) {
      tails('α' + ch, ['', 'z' + quote])
      tails('α\\' + ch, ['', quote, 'z' + quote])
    }
    for (const digit of '0123456789') {
      for (const tail of ['', '0', '1', '7', '8', '9', '00', '77', '78', '012', '777', '_1']) {
        tails('\\' + digit + tail, [quote])
      }
    }
    for (const head of ['\\', '\\x', '\\xF', '\\u', '\\u1', '\\uD8', '\\uFFF', '\\u{',
      '\\u{0', '\\u{41', '\\u{D800', '\\u{110000', '\\u{FFFFFFFF']) {
      tails(head, ['', quote, '}', 'G' + quote, '_1' + quote, '\r\n', '🍐' + quote, '\\9' + quote])
    }
    for (const digits of ['0', '00', '61', '7F', 'FF', '0100', 'D7FF', 'D800', 'DBFF',
      'Dc00', 'dfff', 'E000', 'FFFF', '10000', '1f350', '10FFFF', '110000', '0'.repeat(96) + '41']) {
      tails('\\u{' + digits + '}', [quote, '0' + quote, 'F' + quote, '\\' + quote + quote])
    }
    for (const body of ['', 'plain', other, '\\' + quote, '\\\\', '\\\\' + other,
      '\\x00', '\\x7F', '\\xFF', '\\u0000', '\\uD800', '\\uDFFF', '\\uFFFF',
      '\\x41\\uD800', '\\uDFFF\\x42', '\\u{1f350}\\x00', '\\x7F\\\r\n\\u{D800}',
      '\\uD83C\\uDF50', '\\u{D83C}\\uDF50', '\\u0061b\\u{63}', '\\x61\\u0062\\u{63}',
      'use strict', 'use\\x20strict', 'use\\u0020strict', 'use\\u{20}strict', 'use \\\nstrict']) {
      tails(body, ['', quote, '0' + quote, 'F' + quote, quote + ';' + other + 'next' + other])
    }
    for (const head of ['🦊\\x1', '\\u{}', '\\8', '\\377', '\\u{110000}', '\\u{61!']) {
      tails(head, ['\\', '\\x', '\\u{', '\\08' + quote, '\n'])
    }
  }
  return cases
}
