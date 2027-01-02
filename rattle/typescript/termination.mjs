import { readFileSync, writeFileSync } from 'node:fs'

const ranks = [
  'constraint_value decorator module parse_binary parse_binding parse_expr parse_jsx parse_statement type_expression',
  'function_type infer_bound initializer parse_attribute_list parse_block scan_modifiers parse_sequence parse_type required_statement',
  'alias_type parse_modifiers expression_statement grouped jsx_expression mapped_parameter parse_annotation parse_arrow parse_assertion parse_attributes parse_index_type parse_module_specifier parse_infer parse_jump parse_return_type template_value parse_template_type parse_tuple_type parse_type_arguments expression_constraint',
  'attributes children condition decorated_expression parse_alias parse_field parse_module_source parse_template parse_doc_value parse_parameter parse_property_name parse_reference parse_return_annotation parse_tuple_member parse_variable type_parameter_tail type_args',
  'binding_element enumeration parse_control parse_export parse_import parse_doc_parameter parse_parameters parse_switch parse_try parse_tuple parse_type_parameters parse_variables',
  'arrow_signature parse_for parse_index_signature parse_jsdoc_function parse_method parse_signature',
  'arrow_start class_member parse_function parse_member parse_property',
  'items parse_members try_arrow',
  'parse_mapped parse_primary parse_tail parse_type_body',
  'parse_base parse_chain',
  'parse_heritage parse_left parse_operand',
  'heritage parse_constituent parse_unary',
  'parse_class parse_intersection type_declaration',
  'parse_declaration parse_union'
]
const rank = new Map(ranks.flatMap((row, i) => row.split(' ').map(name => [name, i])))
const types = { '&mut Parser': 'MutValue Parser', Mark: 'Mark', usize: 'ℕ', bool: 'Bool' }
const loopNames = {
  parse_attribute_list: ['more'],
  parse_binary: ['op'],
  parse_chain: ['constructor'],
  heritage: ['p', 'separated']
}
const output = [
  'from RattleGenerated.Prelude use ThisTarget',
  'mod Termination ⦃this_target : ThisTarget⦄ where',
  '',
  'from RattleGenerated.Prelude use Bool, false, ◌≡◌',
  'from Prim.Native.Nat use ℕ, ◌-◌, ◌*◌, ◌+◌, ◌<◌',
  'from RattleOwnership.References use MutValue',
  'from native.List use length',
  'from RattleGenerated.Prelude use Ok',
  'use Rattle.seedbed_typescript.specs.Roots as expr',
  'use Rattle.seedbed_typescript.specs.Derivations 256 as runs',
  'use Rattle.seedbed_typescript.specs.Links as links',
  'use Rattle.seedbed_typescript.specs.AtomStart as atoms',
  'use Rattle.seedbed_typescript.specs.Types 256 as ty',
  'use Rattle.seedbed_typescript.specs.Unions 256 as joins',
  'use Rattle.seedbed_typescript.specs.Signatures 256 as sigs',
  'from Rattle.seedbed_typescript.specs.Grammar use Frame, mark',
  'from Rattle.seedbed_typescript.types use parser-Parser as Parser, parser-Mark as Mark',
  'use Rattle.seedbed_typescript.crate.given as given',
  ''
]
for (const part of ['context', 'declaration', 'expression', 'statement', 'types']) {
  const src = readFileSync('src/parser/' + part + '.rt', 'utf8')
  for (const [, fn, args, body] of src.matchAll(/\bfn (\w+)\(([^)]*)\)([\s\S]*?\n\})/g)) {
    if (!rank.has(fn)) continue
    const name = 'parser-' + part + '-' + fn
    const params = args.split(', ').map(a => types[a.split(': ')[1]])
    if (params.some(p => !p)) throw Error('Unsupported signature ' + fn)
    output.push('abbrev pub ' + name + '-size : ' + params.join(' → ') + ' → ℕ',
      name + '-size p' + ' _'.repeat(params.length - 1) +
        ' = (256 - p.old.depth) * ' + ranks.length + ' + ' + rank.get(fn), '')
    rank.delete(fn)
    const loops = [...body.matchAll(/^ +(?:while (\S+)|loop \{\n +let (\w+))/gm)]
    if (!loops.length) continue
    output.push('abbrev pub ' + name + ' {𝓁} : given.' + name + '-given {𝓁, _}', name + ' = record {')
    for (const [i, [, condition, first]] of loops.entries()) {
      const cursor = first ?? (condition === 'end' ? 'end' : 'p')
      const fallback = cursor === 'before' ? 'p' : cursor
      const loop = 'loop-' + (loopNames[fn]?.[i] ?? (fallback + (i && cursor === 'p' ? '-2' : '')))
      let invariant = 'now.p.old.depth ≡ now.args.p.old.depth'
      if (['module', 'parse_binding', 'parse_binary'].includes(fn)) {
        invariant = 'now.args.p.old.depth < 256 × ' + invariant + ' + 1'
      }
      invariant += ' × Frame now.args.p.old now.p.old'
      const form = { parse_chain: 'Left', parse_sequence: 'Expression', parse_binary: 'Binary' }[fn]
      if (form) invariant += ' × expr.Builds expr.' + form + ' now.args.p.old now.p.old'
      if (fn === 'children') invariant += ' × links.Forest now.args.p.old now.p.old'
      if (fn === 'attributes') invariant += ' × links.JsxPrefix now.args.p.old now.p.old'
      if (fn === 'items') invariant += ' × links.ListPrefix now.close now.args.p.old now.p.old'
      if (fn === 'parse_chain') invariant += ' × links.ChainPrefix now.constructor now.heritage now.decorated now.args.p.old now.p.old'
      if (fn === 'parse_binary') invariant += ' × links.InfixPrefix now.min now.args.p.old now.p.old'
      if (fn === 'parse_sequence') invariant += ' × runs.Run (links.seq false now.args.p.old now.p.old (Ok tt))'
      if (fn === 'parse_block') invariant += ' × runs.Run (links.prefix now.args.p.old now.p.old)'
      if (fn === 'module') invariant += ' × links.ModulePrefix now.args.kind now.args.p.old now.body now.p.old'
      if (fn === 'parse_attribute_list') invariant += ' × links.AttributePrefix now.args.p.old now.more now.p.old'
      if (fn === 'enumeration') invariant += ' × links.EnumPrefix now.args.p.old now.p.old'
      if (fn === 'parse_members') invariant += ' × links.MemberPrefix now.args.p.old now.p.old'
      if (fn === 'parse_class') invariant += ' × links.ClassPrefix now.args.exported now.args.p.old now.p.old'
      if (fn === 'heritage') {
        const phase = i === 0 ? 'atoms.clauses' : '(atoms.bases now.mark now.separated)'
        invariant += ' × links.Heritage ' + phase + ' now.args.p.old now.p.old (Ok tt)'
      }
      if (fn === 'parse_switch') {
        const rule = i === 0 ? 'cases now.block' : 'clause now.block now.clause now.kind'
        invariant += ' × runs.Run (links.' + rule + ' now.args.p.old now.p.old)'
      }
      if (fn === 'parse_variables') invariant += ' × links.VariablePrefix now.args.in_for now.args.p.old now.p.old'
      if (fn === 'parse_binding') invariant += ' × links.Binding sigs.items now.args.p.old now.p.old (Ok tt)'
      if (fn === 'scan_modifiers') invariant += ' × links.ModifierPrefix now.args.member now.args.p.old now.p.old now.phase now.seen (sigs.flags now.asynchronous now.exported now.defaulted now.decorated)'
      if (fn === 'parse_parameters') invariant += ' × links.ParameterPrefix now.args.bracket now.args.conditional now.args.p.old now.p.old'
      if (fn === 'parse_type_parameters') invariant += ' × links.GenericListPrefix now.args.conditional now.args.p.old now.p.old'
      if (fn === 'parse_jsdoc_function') invariant += ' × links.DocPrefix now.args.p.old now.p.old'
      if (fn === 'parse_template') invariant += ' × links.SpanPrefix now.args.tagged now.args.p.old now.p.old'
      if (fn === 'parse_template_type') invariant += ' × links.TypeSpanPrefix now.args.p.old now.p.old'
      if (fn === 'parse_tuple') invariant += ' × links.TuplePrefix now.args.p.old now.p.old'
      if (fn === 'parse_type_arguments') invariant += ' × links.TypeItems now.args.p.old now.p.old'
      if (fn === 'type_args') invariant += ' × links.Restarts now.args.p.old now.first now.p.old'
      if (fn === 'parse_operand') invariant += ' × expr.Builds ty.Operand now.args.p.old now.p.old × links.TypePrefix now.args.p.old now.p.old'
      if (fn === 'parse_union' || fn === 'parse_intersection') {
        const [active, part] = fn === 'parse_union'
          ? ['union', '52 (joins.Intersection links.BaseType now.args.conditional)']
          : ['intersection', '51 (joins.Constituent links.BaseType now.args.conditional now.args.union)']
        invariant += ' × (now.' + active + ' ≡ false → mark now.p.old ≡ mark now.args.p.old)' +
          ' × joins.Prefix ' + part + ' now.args.p.old now.' + active + ' now.p.old'
      }
      let measure = '18446744073709551616 - now.p.token.start'
      if (cursor === 'end') measure = 'length now.p.source.now - now.end'
      if (cursor === 'start') measure = '18446744073709551616 - now.p.end'
      output.push('  ' + loop + ' = λ now. ' + invariant + ';',
        '  ' + loop + '-measure = λ now. ' + measure + ';')
    }
    output.push('}', '')
  }
}
if (rank.size) throw Error('Unmatched recursive functions ' + [...rank])
const path = 'proofs/Invariants/Termination.antt'
if (!process.argv.includes('--check')) writeFileSync(path, output.join('\n'))
else if (output.join('\n') !== readFileSync(path, 'utf8')) throw Error('Stale ' + path)
