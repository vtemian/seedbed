export const regexPropertyCases = [
  ['regex_property.name_missing', 1523, '/\\p{=Lu}/u;', [4, 4], '/\\p{gc=Lu}/u;'],
  ['regex_property.name_invalid', 1524, '/\\P{GC=Letter}/u;', [4, 6], '/\\P{gc=Letter}/u;'],
  ['regex_property.value_missing', 1525, '/*🍐*/ /\\p{sc=}/u;', [16, 16],
    '/*🍐*/ /\\p{sc=Latin}/u;'],
  ['regex_property.value_invalid', 1526, '/\\p{scx=latin}/v;', [8, 13], '/\\p{scx=Latin}/v;'],
  ['regex_property.lone_missing', 1527, '/\\P{}/u;', [4, 4], '/\\P{ASCII}/u;'],
  ['regex_property.strings', 1528, '/\\p{RGI_Emoji}/u;', [4, 13], '/\\p{RGI_Emoji}/v;'],
  ['regex_property.lone_invalid', 1529, '/[\\p{ascii}]/u;', [5, 10], '/[\\p{ASCII}]/u;'],
  ['regex_property.mode', 1530, '/\\p{Letter}/;', [1, 11], '/\\p{Letter}/u;'],
  ['regex_property.braces', 1531, '/\\P/u;', [1, 3], '/\\P/;'],
]
