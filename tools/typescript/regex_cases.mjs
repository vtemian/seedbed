export function regexCases() {
  const cases = new Set(['/', '/=', '/=/'])
  function tails(head, endings) {
    for (const end of endings) cases.add(head + end)
  }

  for (let code = 0; code < 128; code++) {
    const ch = String.fromCharCode(code)
    cases.add('/a' + ch + 'b/g')
    cases.add('/\\' + ch + '/u')
    cases.add('/[' + ch + ']/v')
    cases.add('/[\\' + ch + ']/i')
    cases.add('/x/' + ch + 'g;')
  }

  for (const open of ['/', '/=']) {
    for (const body of ['a', '\\', '\\/', '\\\\', '\\[', '\\]', '[', '[\\', '[]', '[/]',
      '[\\]', '[\\]/]', '[\\/]', '[\\\\]', '[[]', '[]]', '[[a]/b]', '[[a]\\/b]',
      '[[a]--[b]]', '[[a]&&[b]]', 'a\\/b', 'a[bc]d', 'a{3,2}', '(', 'x)z',
      'a\\🍐b', '\\uD800', '\\u{DFFF}', '\\u{110000}', '🍐', 'π𐐀']) {
      tails(open + body, ['', '/', '/v', ']/g;', '\\/', '  ;\r\n'])
    }
  }

  for (const ch of ['\n', '\r', '\r\n', '\u2028', '\u2029', '\u0085', '\u200b', '\0', '🍐']) {
    for (const head of ['/x', '/x\\', '/[', '/[\\', '/=α', '/=α\\']) {
      tails(head + ch, ['', 'b/g', ']/i'])
    }
  }

  for (const head of ['/x/', '/=x/', '/🍐/', '/[/]/', '/a\\/b/']) {
    tails(head, ['g', 'gg', 'uv', 'vu', 'dgimsuy', '0$', '_', 'π', '𐐀π9_$', '\u0301',
      '\u200c\u200d', 'g🍐i', 'g\0', 'g.i', 'g/i', 'g i', 'g/*x*/', 'g\nx', 'g#x',
      '\\u0067', '\\u{67}', 'g\\u0069', '\\uD800', '\\u{110000}', '\\u{61', '\\'])
  }
  return cases
}
