import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { resolve } from 'node:path'
import { scannerFixtures } from './fixtures.mjs'
import { ts } from './oracle.mjs'
import { scannerGoals, scannerOracle } from './scanner.mjs'
import { parseBytes, sourceView } from './source.mjs'

export function compareScan(files) {
  const rows = []
  for (const { path, bytes, requests } of files) {
    const file = parseBytes(path, bytes)
    const mode = file.scriptKind === ts.ScriptKind.TSX ? 'tsx' : 'ts'
    const scan = scannerOracle(file, sourceView(file))
    for (const [pos, goal, target] of requests) {
      const label = `${path} at byte ${pos} with goal ${goal}`
      const expected = scan(pos, goal)
      if (target !== undefined) {
        const [kind, start, end] = expected.split('\t')
        const actual = kind === 'error' ? `error:${start}@${end}` : `${kind}@${start}:${end}`
        assert.equal(actual, target, label)
      }
      const input = [mode, goal, pos, ...bytes].join(' ')
      rows.push({ label, expected, input })
    }
  }
  compareProbeRows('scan', rows)
  console.log(`${rows.length} scanner requests agree between Lean, Rust and TypeScript`)
}

export function compareProbeRows(action, rows) {
  assert.ok(rows.length, 'Empty scanner selection')
  const env = { ...process.env }
  for (const key of ['GIT_DIR', 'GIT_INDEX_FILE', 'GIT_WORK_TREE']) delete env[key]
  const root = resolve(import.meta.dirname, '../..')
  const suffix = process.platform === 'win32' ? '.exe' : ''
  const input = rows.map(row => row.input).join('\n') + '\n'
  function results(name, command, args, cwd) {
    const output = execFileSync(command, args, { cwd, env, encoding: 'utf8', input, timeout: 60000 })
    const lines = output.split(/\r?\n/)
    assert.equal(lines.pop(), '', `${name} scanner missing final newline`)
    assert.equal(lines.length, rows.length, `${name} scanner result count`)
    return lines
  }
  const args = ['env', 'lean', '--run', '../tools/typescript/ScanProbe.lean', action]
  const lean = results('Lean', `lake${suffix}`, args, resolve(root, 'lean'))
  const rust = results('Rust', resolve(root, `target/debug/examples/ts_scan${suffix}`), [action], root)
  for (const [i, row] of rows.entries()) {
    if (lean[i] !== row.expected || rust[i] !== row.expected) {
      assert.fail(`${row.label}\nLean ${lean[i]}\nRust ${rust[i]}\nExpected ${row.expected}`)
    }
  }
}

if (import.meta.main && process.argv[2] === '--fixtures') {
  compareScan(scannerFixtures(process.env.ONLY))
} else if (import.meta.main) {
  const files = []
  function probe(text, ...requests) {
    files.push({ path: `probe${files.length}.tsx`, bytes: Buffer.from(text), requests })
  }
  for (const token of ['_a1', '123', 'const', 'if', 'number', '(', ')', '{', '}', '<', '>',
    ',', ':', ';', '.', '=', '=>', '/', '>>', '']) {
    probe(token, [0, 'normal'])
  }
  probe('if (ok) /x/g.test(s);', [7, 'normal'], [7, 'regex'])
  probe('Box<number>>', [4, 'normal'], [10, 'typeDelimiter'], [10, 'normal'])
  probe('<a-b/>', [1, 'normal'], [1, 'jsxTag'], [4, 'jsxTag'], [5, 'jsxTag'])
  const spaces = []
  for (let cp = 0; cp <= 0x10ffff; cp++) {
    if (ts.isWhiteSpaceSingleLine(cp)) spaces.push(String.fromCodePoint(cp))
  }
  assert.equal(spaces.length, 23)
  const lines = ['\n', '\r', '\r\n', '\u2028', '\u2029']
  const comments = lines.flatMap(line => [
    [`x;//\0\u0085${line}\u0085y;`, 2],
    [`x;/*\0\u0085${line}\u0085*/\u0085y;`, 2],
    [`x;/*\0\u0085${line}\u0085`, 2, `error:unterminatedComment@${9 + Buffer.byteLength(line)}`],
  ])
  const conflicts = ['<<<<<<< a', '||||||| b', '=======x', '>>>>>>> c'].flatMap(marker => [
    [marker, 0, 'error:conflictMarker@0'],
    ...lines.map(line => [`/*🍐*/${line}${marker}`, 8,
      `error:conflictMarker@${8 + Buffer.byteLength(line)}`]),
  ])
  const keywords = []
  for (let id = ts.SyntaxKind.FirstKeyword; id <= ts.SyntaxKind.LastKeyword; id++) {
    const word = ts.tokenToString(id)
    const kind = 'kw' + word[0].toUpperCase() + word.slice(1)
    const hex = word.charCodeAt(0).toString(16)
    for (const first of [word[0], '\\u00' + hex, '\\u{' + hex + '}']) {
      const raw = first + word.slice(1)
      keywords.push([`x;/*🍐*/\n${raw};`, 2, `${kind}@11:${11 + raw.length}`])
    }
  }
  assert.equal(keywords.length, 84 * 3)
  const spellings = [
    '``;', '`\\u0041\\u{42}`', '`\\${x}\\`${y}', '`🍐\r\n${x}', '`\\8`', '`\\x1${x}', '`\\u{12',
    '}`;', '}${y}', '}/*x*/🍐`', '}\\u{41}\\u0042${x}', '}\\8`', '}\\x1${x}', '}\\u{12', '}\\',
  ]
  for (let id = ts.SyntaxKind.FirstPunctuation; id <= ts.SyntaxKind.LastPunctuation; id++) {
    if (id !== ts.SyntaxKind.HashToken) spellings.push(ts.tokenToString(id))
  }
  const jsx = [
    ['', 0], ['x\n', 0], ['π\n', 0], ['🍐\n', 0], ['@', 0], ['<A>', 3],
    ['<A> // </A>', 3], ['<A>\r\n {x}', 3], ['<A>{/*x*/} /*y*/</A>', 10],
    ['<A>{x}🍐&amp;{y}</A>', 6], ['<A>{x}</A>', 6], ['<A>/*', 3],
    ['<A>🍐>π}', 3], ['<A>🍐}', 3], ['<A>🍐\n<<<<<<< branch', 3],
    ['<A>🍐\n<<<<<<< branch', 8], ['<A p={x}/>', 5], ['<A p=<B/>/>', 5],
    ['<A p=if-x/>', 5], ['<A p=#if-x/>', 5], ['<A p="🍐\r\n&amp;"/>', 5],
    ['<A p="\\u0061\\u{62}"/>', 5], ['<A p=/*🍐\n*/"\\u0061\\u{62}"/>', 5],
    ["<A p='\\8'/>", 5], ["<A p= '\\8'/>", 5], ["<A p='🍐\n", 5],
  ]
  function literal(text, target, child) {
    return scannerGoals.map(goal => [text, 2, goal === 'jsxChild' ? child : target, goal])
  }
  for (const suffix of ['ts', 'tsx']) {
    for (const [text, pos] of jsx) {
      const requests = scannerGoals.map(goal => [pos, goal])
      files.push({ path: `probe${files.length}.${suffix}`, bytes: Buffer.from(text), requests })
    }
    for (const spelling of spellings) {
      const bytes = Buffer.from(`x; /*🍐*/\n${spelling}`)
      const requests = scannerGoals.map(goal => [2, goal])
      files.push({ path: `probe${files.length}.${suffix}`, bytes, requests })
    }
    for (const [text, pos, target, goal = 'normal'] of [
      ...keywords,
      ['x; #if-x', 2, 'privateIdentifier@3:6'],
      ['x; #if-x', 2, 'identifier@3:8', 'jsxTag'],
      ['x; if-𐐀', 2, 'identifier@3:10', 'jsxTag'],
      ['x; a--23', 2, 'identifier@3:8', 'jsxTag'],
      ['x; x-\\u{61}', 2, 'identifier@3:11', 'jsxTag'],
      ['x; #\\u0069f', 2, 'privateIdentifier@3:11', 'regex'],
      ['x; \\u0061\\u{73}', 2, 'kwAs@3:15', 'typeDelimiter'],
      ['x; 𐐀x𐐀', 2, 'identifier@3:12'],
      ['x; if\u0301\u200c\u200d', 2, 'identifier@3:13'],
      ['x; \u0301', 2, 'error:unexpectedByte@3'],
      ['\uFFFD', 0, 'error:nonTextFile@0'],
      ...literal('x;/*🍐*/\n\uFFFDx', 'error:nonTextFile@0', 'jsxText@2:15'),
      ['π\uFFFD', 0, 'identifier@0:2'],
      ['π\uFFFD', 2, 'error:nonTextFile@0'],
      ['#x\uFFFD', 0, 'privateIdentifier@0:2'],
      ['#x\uFFFD', 2, 'error:nonTextFile@0'],
      ['#\uFFFD', 0, 'error:unexpectedByte@0'],
      ['\\uFFFD', 0, 'error:unexpectedByte@0'],
      ['\\u{FFFD}', 0, 'error:unexpectedByte@0'],
      ['π;\uFFFC', 3, 'error:unexpectedByte@3'],
      ['π;\uFFFE', 3, 'error:unexpectedByte@3'],
      ['/*\uFFFD*/x', 0, 'identifier@7:8'],
      ['/\uFFFD/g', 0, 'regex@0:6', 'regex'],
      ['"\uFFFD"', 0, 'stringLiteral@0:5', 'jsxAttribute'],
      ['<A>\uFFFD</A>', 3, 'jsxText@3:6', 'jsxChild'],
      ['x; #1', 2, 'error:unexpectedByte@3'],
      ['x; \\u{30', 2, 'error:unexpectedByte@3'],
      ['x; #\\u{61', 2, 'error:unexpectedEndOfText@9'],
      ['x; a\\u{30', 2, 'error:unexpectedEndOfText@9'],
      ['x; 𐐀\\u{30x', 2, 'error:unterminatedUnicodeEscape@12'],
      ['#!', 0, 'eof@2:2'],
      ['#!\0\u0085body', 0, 'eof@9:9'],
      ['#!\0\u0085body\r\nx;', 0, 'identifier@11:12'],
      ['#!/🍐\u2028/x/g;', 0, 'regex@10:14', 'regex'],
      ['#!x\u2029<A/>;', 0, 'less@6:7', 'jsxTag'],
      ['\uFEFF\uFEFF\u0085x;', 0, 'identifier@8:9'],
      ['\uFEFF#!x', 0, 'error:misplacedHashbang@3'],
      ['#!foo\n#!bar', 0, 'error:misplacedHashbang@6'],
      ['/*🍐*/#!x', 8, 'error:misplacedHashbang@8'],
      ['/*🍐*/\uFEFF\uFEFF#!x', 8, 'error:misplacedHashbang@14', 'typeDelimiter'],
      ...conflicts,
      ['/*🍐*/\u2028<<<<<<< a\n"oops', 8, 'error:conflictMarker@11', 'jsxTag'],
      ['x;\n>>>>>>> b\n/unfinished', 2, 'error:conflictMarker@3', 'regex'],
      ['/*\n<<<<<<< a\n*/x', 0, 'identifier@15:16'],
      ['//>>>>>>> b\nx', 0, 'identifier@12:13'],
      ...comments,
      ['x;//\0\u0085x', 2, 'eof@8:8'],
      ['x;/*\0\u0085*/y;', 2, 'identifier@9:10'],
      ['x;/**//*x*///\0', 2, 'eof@14:14'],
      ['x;/*/**/x*/', 2, 'identifier@8:9'],
      ['x;/*/', 2, 'error:unterminatedComment@5'],
      ['\0', 0, 'error:unexpectedByte@0'],
      ['x;/*🐱*/\u0085\0z', 2, 'error:unexpectedByte@12'],
      ...spaces.map(space => [`x;${space}x`, 2]),
      ['x;\u0085\u00a0\u0085\u200bx', 2, 'identifier@11:12'],
      ['x;\u0085/**/\u0085\u2028\u0085\t\u2029x', 2, 'identifier@19:20'],
      ['x; \u0085\u0085', 2, 'eof@7:7'],
      ['0', 0, 'numericLiteral@0:1'],
      ['109', 0, 'numericLiteral@0:3'],
      ['.5', 0, 'numericLiteral@0:2'],
      ['1..x', 0, 'numericLiteral@0:2'],
      ['1..x', 2, 'dot@2:3'],
      ['1_2.3_4e-5_6', 0, 'numericLiteral@0:12'],
      ['0b12', 0, 'numericLiteral@0:3'],
      ['0O7_7', 0, 'numericLiteral@0:5'],
      ['1\\u006e', 0, 'numericLiteral@0:1'],
      ['1_2n', 0, 'bigIntLiteral@0:4'],
      ...literal('x;/*🍐*/\n0xAB_CDn;', 'bigIntLiteral@11:19', 'jsxText@2:20'),
      ['1π', 0, 'error:identifierAfterNumber@1'],
      ['1nfoo', 0, 'error:identifierAfterNumber@2'],
      ['1a\\u{61', 0, 'error:unexpectedEndOfText@7'],
      ['1_', 0, 'error:numericSeparator@1'],
      ['1__2', 0, 'error:consecutiveNumericSeparators@2'],
      ['1e+', 0, 'error:digitExpected@3'],
      ['0x', 0, 'error:identifierAfterNumber@1'],
      ['0x;', 0, 'error:hexDigitExpected@2'],
      ['0b2', 0, 'error:binaryDigitExpected@2'],
      ['0o8', 0, 'error:octalDigitExpected@2'],
      ['1e2n', 0, 'error:bigintExponent@0'],
      ['1.0n', 0, 'error:bigintFraction@0'],
      ['00', 0, 'error:legacyOctal@0'],
      ['017', 0, 'error:legacyOctal@0'],
      ['018', 0, 'error:leadingZero@0'],
      ['x; /*🍐*/ 09', 2, 'error:leadingZero@12'],
      ...literal('x; /*🍐*/\n"hi";', 'stringLiteral@12:16', 'jsxText@2:17'),
      ...literal('x; /*🍐*/\n"\\x41\\u0062\\u{63}";', 'stringLiteral@12:30', 'jsxText@2:25'),
      ...literal('x; /*🍐*/\n"\\u{110000', 'error:unicodeOutOfRange@16', 'jsxText@2:15'),
      ["''", 0, 'stringLiteral@0:2'],
      ["'\0\u2028🍐'", 0, 'stringLiteral@0:10'],
      ["'a\\\r\nb'", 0, 'stringLiteral@0:7'],
      ["'\\''", 0, 'stringLiteral@0:4'],
      ["'\\uD800'", 0, 'stringLiteral@0:8'],
      ['"\\u{1F350}"', 0, 'stringLiteral@0:11'],
      ['"\\x00\\n\\q"', 0, 'stringLiteral@0:10'],
      ['"x\n"', 0, 'error:unterminatedString@2'],
      ["'abc", 0, 'error:unterminatedString@4'],
      ['"x\\', 0, 'error:unexpectedEndOfText@3'],
      ['"\\x1\\8"', 0, 'error:hexDigitExpected@4'],
      ['"\\u{}"', 0, 'error:hexDigitExpected@4'],
      ["'\\u{61", 0, 'error:unexpectedEndOfText@6'],
      ["'\\u{61z'", 0, 'error:unterminatedUnicodeEscape@6'],
      ['"\\08\\9"', 0, 'error:legacyOctalEscape@1'],
      ['"\\9\\08"', 0, 'error:nonOctalDecimalEscape@1'],
    ]) {
      files.push({ path: `probe${files.length}.${suffix}`, bytes: Buffer.from(text),
        requests: [[pos, goal, target]] })
    }
  }
  for (const [text, pos, tsTarget, tsxTarget, child = tsxTarget] of [
    ['</', 0, 'less@0:1', 'lessSlash@0:2'],
    ['</ ', 0, 'less@0:1', 'lessSlash@0:2'],
    ['<//', 0, 'less@0:1', 'lessSlash@0:2'],
    ['</*', 0, 'less@0:1', 'less@0:1', 'lessSlash@0:2'],
    ['< /', 0, 'less@0:1', 'less@0:1'],
    ['a /*α*/ </a>', 1, 'less@9:10', 'lessSlash@9:11', 'jsxText@1:9'],
  ]) {
    for (const suffix of ['ts', 'mts', 'cts', 'd.ts', 'd.mts', 'd.cts', 'd.css.ts', 'tsx']) {
      const target = suffix === 'tsx' ? tsxTarget : tsTarget
      const requests = scannerGoals.map(goal => [pos, goal, goal === 'jsxChild' ? child : target])
      files.push({ path: `probe${files.length}.${suffix}`, bytes: Buffer.from(text), requests })
    }
  }
  probe('/*α*/ /x\r\n', [0, 'regex'])
  probe('x; /*missing', [2, 'normal'])
  for (const line of lines) {
    probe(`//🦊${line}/*a*/ x`, [0, 'normal'])
    probe(`/*${line}*/ /x/g`, [0, 'regex'])
    probe(` //x${line}`, [0, 'normal'])
  }
  compareScan(files)
}
