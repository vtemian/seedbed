export const privateCases = [
  ['class_private.static_instance', 2804, 'class C { #x; static #\\u0078; }', '#\\u0078',
    'class C { #x; f() { class D { static #\\u0078; } } }'],
  ['class_private.static_instance', 2804, 'class C { static get #\\u{78}() { return 1; } set #x(v) {} }',
    '#x', 'class C { static get #x() { return 1; } static set #x(v) {} }'],
  ['class_private.duplicate', 2300, 'class C { #x; #\\u0078; }', '#\\u0078',
    'class C { #x; #\\u0079; }'],
  ['class_private.duplicate', 2300, 'class C { #\\u0066() {} #f; }', '#f',
    'class C { #f(x: number): number; #f(x: number) { return x; } }'],
]
