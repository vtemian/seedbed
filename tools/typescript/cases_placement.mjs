export const placementCases = [
  ['module_placement.import', 1232, '{ import "m"; }', 'import', 'import "m";'],
  ['module_placement.import', 1232, '{ import A = N.A; }', 'import',
    'namespace M { import A = N.A; }'],
  ['module_placement.export', 1233, '{ export {}; }', 'export', 'export {};'],
  ['module_placement.assignment', 1231, '{ export = x; }', 'export',
    'declare module "m" { const x: number; export = x; }'],
  ['module_placement.default', 1258, '{ export default 1; }', 'export', 'export default 1;'],
  ['module_placement.namespace', 1235, '{ namespace N {} }', 'namespace',
    'namespace M { namespace N {} }'],
  ['module_placement.module', 1234, '{ module "m" {} }', 'module', 'declare module "m" {}'],
  ['module_placement.keyword', 1540, 'module M {}', 'M', 'namespace M {}'],
]
