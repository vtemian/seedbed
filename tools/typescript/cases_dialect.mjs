const jsx = ['tsx']
const restricted = ['mts', 'cts']
const declared = ['d.mts', 'd.cts']

export const dialectCases = [
  ['angle_check.assertion', 7059, 'type X = { [<number>1]: T };', '<number>1',
    'type X = { [1 as number]: T };', declared],
  ['angle_check.arrow', 7060, 'type X = { [<T>(x: T) => x]: Y };', [13, 14],
    'type X = { [<T,>(x: T) => x]: Y };', declared],
  ['angle_check.arrow', 7060, 'type X = { [<T = number>(x: T) => x]: Y };', 'T = number',
    'type X = { [<T extends number = number>(x: T) => x]: Y };', declared],
  ['angle_check.assertion', 7059, 'const x = <number>1;', '<number>1',
    'const x = 1 as number;', restricted],
  ['angle_check.arrow', 7060, 'const f = <T>(x: T) => x;', [11, 12],
    'const f = <T,>(x: T) => x;', restricted],
  ['angle_check.arrow', 7060, 'const f = <T = number>(x: T) => x;', 'T = number',
    'const f = <T extends number = number>(x: T) => x;', restricted],
  ['duplicate_jsx_attribute.repeated_name', 17001, '<A><B p p/></A>', [8, 9],
    '<A p><B p/></A>', jsx],
  ['duplicate_jsx_attribute.repeated_name', 17001, '<A ns:key {...x} ns : key/>', 'ns : key',
    '<A ns:key {...x} other:key/>', jsx],
  ['duplicate_jsx_attribute.repeated_name', 17001, '<A π:δ {...x} π : δ/>', 'π : δ',
    '<A π:δ {...x} π : Δ/>', jsx],
  ['duplicate_jsx_attribute.repeated_name', 17001, '<A a a={}/>', [5, 6],
    '<A a b={1}/>', jsx],
  ['jsx_check.empty_attribute', 17000, '<A a={} a/>', '{}', '<A a={1} b/>', jsx],
  ['jsx_check.empty_attribute', 17000, '<A p={}/>', '{}', '<A>{}</A>', jsx],
  ['jsx_check.empty_attribute', 17000, '<A p={/*🍐*/}/>', '{/*🍐*/}',
    '<A p="">{/*🍐*/}</A>', jsx],
  ['jsx_check.comma_expression', 18007, '<A>{x,y}</A>', 'x,y', '<A>{(x,y)}</A>', jsx],
  ['jsx_check.comma_expression', 18007, '<A p={x, y}/>', 'x, y', '<A p={(x, y)}/>', jsx],
  ['jsx_check.comma_expression', 18007, '<A>{...x,y}</A>', 'x,y', '<A {...x,y}/>', jsx],
]
