import assert from 'node:assert/strict'
import { diagnostics, parse, ts } from './oracle.mjs'

function check(name, text, spelling, value, expected) {
  const file = parse(name, text)
  assert.deepEqual(file.parseDiagnostics, [], text)
  const body = file.statements[0].body ?? file
  const directive = body.statements[0]
  assert.ok(ts.isPrologueDirective(directive), text)
  assert.equal(directive.expression.getText(file), spelling, text)
  assert.equal(directive.expression.text, value, text)
  const { syntactic, later } = diagnostics(file)
  assert.deepEqual(syntactic, [], text)
  assert.deepEqual(later.map(({ code, start, length }) =>
    [code, text.slice(start, start + length)]), expected, text)
}

for (const name of ['directives.ts', 'directives.tsx']) {
  for (const quote of ['"', "'"]) {
    for (const [raw, value] of [
      ['use strict', 'use strict'],
      ['use \\x73trict', 'use strict'],
      ['use \\u0073trict', 'use strict'],
      ['use \\u{73}trict', 'use strict'],
      ['use \\\nstrict', 'use strict'],
      ['use strict ', 'use strict '],
    ]) {
      const spelling = quote + raw + quote
      check(name, spelling + '; let eval = 1;', spelling, value,
        raw === 'use strict' ? [[1100, 'eval']] : [])
      check(name, 'function f(a = 0) { ' + spelling + '; }', spelling, value,
        value === 'use strict' ? [[1346, 'a = 0'], [1347, spelling + ';']] : [])
    }
  }
}
