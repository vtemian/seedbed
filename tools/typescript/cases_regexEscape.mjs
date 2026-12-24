export const regexEscapeCases = [
  ['regex_escape.control', 1512, '/\\c1/u;', [1, 3], '/\\cA/u;'],
  ['regex_escape.identity', 1535, '/\\a/u;', [1, 3], '/\\a/;'],
  ['regex_escape.octal', 1487, '/\\077/;', [1, 5], '/\\0/;'],
  ['regex_escape.class_octal', 1536, '/[\\123]/;', [2, 6], '/[\\x53]/;'],
  ['regex_escape.class_decimal', 1537, '/[\\8]/u;', [2, 4], '/[8]/u;'],
  ['regex_escape.unicode', 1538, '/\\u{41}/;', [1, 7], '/\\u{41}/u;'],
  ['regex_escape.hex', 1125, '/\\x4Z/;', [4, 4], '/\\x41/;'],
  ['regex_escape.hex', 1125, '/\\u000X/u;', [6, 6], '/\\u000A/u;'],
  ['regex_escape.hex', 1125, '/\\u{}/v;', [4, 4], '/\\u{0}/v;'],
  ['regex_escape.end', 1126, '/\\u{41/u;', [6, 6], '/\\u{41}/u;'],
  ['regex_escape.scalar', 1198, '/\\u{110000}/u;', [4, 10], '/\\u{10FFFF}/u;'],
  ['regex_escape.brace', 1199, '/\\u{41G/u;', [6, 6], '/\\u{41}G/u;'],
]
