export const regexFlagCases = [
  ['regex_flag.unknown', 1499, '/x/zz;', [[3, 4], [4, 5]], '/x/gy;'],
  ['regex_flag.unknown', 1499, '/😀/𐐀;', [6, 10], '/😀/u;'],
  ['regex_flag.unknown', 1499, '/(?z:x)/;', 'z', '/(?s:x)/;'],
  ['regex_flag.duplicate', 1500, '/x/dgimsuyg;', [10, 11], '/x/dgimsuy;'],
  ['regex_flag.duplicate', 1500, '/(?i-i:x)/;', [5, 6], '/(?i-m:x)/;'],
  ['regex_flag.conflict', 1502, '/x/dgimsuvy;', 'v', '/x/dgimsuy;'],
  ['regex_flag.conflict', 1502, '/x/dgimsvuy;', 'u', '/x/dgimsvy;'],
  ['regex_flag.toggle', 1509, '/(?g:x)/;', 'g', '/(?i:x)/g;'],
  ['regex_flag.toggle', 1509, '/(?im-u:x)/;', 'u', '/(?im-s:x)/u;'],
  ['regex_flag.minus', 1504, '/(?-:x)/;', '-', '/(?-i:x)/;'],
  ['regex_flag.minus', 1504, '/(?-:y)/;', '-', '/(?i-:y)/;'],
]
