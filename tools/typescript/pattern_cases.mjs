export function patternCases() {
  const cases = new Set()
  function add(body, flags = ['', 'u', 'v']) {
    for (const flag of flags) cases.add('/' + body + '/' + flag)
  }

  for (let code = 0; code < 128; code++) {
    if (code === 10 || code === 13) continue
    const escape = '\\' + String.fromCharCode(code)
    add(escape)
    add('[' + escape + ']')
  }
  for (const body of ['\\cZ', '\\c1', '\\07', '\\08', '\\777', '\\x4Z', '\\u12x',
    '\\u{}', '\\u{61', '\\u{61G', '\\u{110000}', '\\u{10ffff}', '\\u{DFFF}',
    '\\uD800', '\\uD83C\\uDF50', '🍐+', 'π\\b+', '[/]', '[[]', '[]]', '=x']) add(body)

  for (const head of ['a', '^', '\\b', 'a+', 'a|', '(?:a|)', '(?=a)', '(?!a)', '(?<=a)', '(?<!a)']) {
    for (const tail of ['*', '+?', '?', '??', '{', '{}', '{,}', '{,3}', '{1}', '{2,}?',
      '{3,2}', '{2,3}?', '{0,0}', '{01,00}', '{1,2x', '{2,1']) add(head + tail)
  }
  for (const [low, high] of [['9007199254740993', '9007199254740992'],
    ['9007199254740995', '9007199254740994'], ['9'.repeat(310), '9'.repeat(309)],
    ['1' + '0'.repeat(309), '9'.repeat(307)]]) add('a{' + low + ',' + high + '}')

  for (const group of ['(a)', '((a))', '(?:a)', '(?=a)', '(?<x>a)', '(?<π>a)', '(?<𐐀>a)']) {
    for (const ref of ['\\1', '\\2', '\\12', '\\k', '\\k<x>', '\\k<π>', '\\k<𐐀>']) {
      add(group + ref)
      add(ref + group)
    }
  }
  for (const body of ['(', '((a)', 'a)', '(?', '(?<>a)', '(?<1>a)', '(?<a)', '\\k<>',
    '\\k<x', '(?<x>a)(?<x>b)', '(?<x>a)|(?<x>b)', '(?<x>(?:a|(?<x>b)))',
    '(?:(?<x>a)|(?<x>b))\\k<x>', '(?<a\\u0062>x)\\k<ab>', '(?<ab>x)\\k<a\\u{62}>',
    '\\3(?<y>x)\\k<z>\\2', '||a|', '(?:|b||)', '(?i:a(?-i:b)c)']) add(body)
  for (const mods of ['i', 's', 'ims', 'im-s', 'i-', '-', '-i', 'i-i', 'ss', 'v', 'g', 'z']) {
    add('(?' + mods + ':x)')
  }
  for (const body of ['x', '(a', 'a{3,2}', '\\p{Letter}', '[!!]']) {
    add(body, ['dgimsuy', 'dgimsvy', 'uv', 'vu', 'uuv', 'vvu', 'giig', 'π9_$', 'g𐐀g', 'z'])
  }

  const endpoints = ['a', 'z', '\\d', '\\x41', '\\u0062', '\\p{ASCII}']
  for (const a of endpoints) {
    for (const b of endpoints) add('[' + a + '-' + b + ']')
  }
  const operands = ['x', '[a-z]', '[^b]', '\\d', '\\p{Letter}', '\\p{RGI_Emoji}', '\\q{a|b}', '\\q{ab|cd}']
  for (const a of operands) {
    for (const b of operands) {
      for (const op of ['', '&&', '--']) {
        add('[' + a + op + b + ']', ['v'])
        add('[^' + a + op + b + ']', ['v'])
      }
    }
  }
  for (const body of ['a&&b--c', 'a--b&&c', 'ab&&c', 'ab--c', 'a&&', '--b', 'a--',
    '&&b', 'a&&&b', '[a]--[[b]&&[c]]', 'a&&[b--c]', '\\q', '\\q{}', '\\q{a||b}',
    '\\q{🍐|π}', '\\P{RGI_Emoji}', '\\p{scx=Latin}', '🍐-a', 'a-🍐']) add('[' + body + ']', ['v'])
  for (const c of '!#%*+,.:;<=>?@~') add('[' + c + c + ']', ['v'])
  return cases
}
