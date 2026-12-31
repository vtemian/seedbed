import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import test from 'node:test'
import ts from 'typescript'
import { reference } from './oracle.mjs'
import { atomicTypes, awaitBarrier, bindingFields, callableGuard, checkLayouts, compilerGraph, compilerRules, conditionalProduction, containerFields, declarationCases, declarationChildren, declarationLookahead, docFields, docScan, expressionFields, genericProduction, inferGuard, invalidNames, jsxFields, listCases, listItemGuards, listSites, memberFields, nonArrayCases, nonArraySyntax, optionalProductions, parameterGuard, parserFunctions, primaryCases, productionEvidence, statementActions, statementCases, statementFields, templateProduction, tupleProduction, typeArguments, typeFields, typeOperators, typeSeries, typeStarts, updateCases, variableStatement, yieldCases, tokenDecisions, nodePositions, contextReaders } from './compiler.mjs'
import { agreement, budgets, compilerInventory, entryPoints, evidenceInventory, terminalInventory, growth, declared, inventory, listInventory, missingDependencies, replay } from './rules.mjs'

const table = readFileSync('rules.tsv', 'utf8')
const file = table.split('\n').find(row => row.startsWith('file\t'))

test('in-memory compiler examples use byte offsets for tokens, trees and diagnostics', () => {
  for (const path of ['example.ts', 'example.tsx']) {
    assert.deepEqual(reference(path, 'tokens', 'π;'), {
      status: 0, rows: ['80 0 2', '27 2 3', '1 3 3']
    })
    assert.deepEqual(reference(path, 'tree', 'type π = 1;'), {
      status: 0, rows: ['80 5 7 0', '9 10 11 1', '202 10 11 1', '266 0 12 0', '1 12 12 4', '308 0 12 0']
    })
    assert.deepEqual(reference(path, 'tree', 'π;}'), { status: 1, rows: ['error 1128 3'] })
  }
})

test('await exclusions reflect the compiler child aggregation for every syntax kind', () => {
  const excluded = Array.from({ length: ts.SyntaxKind.Count }, (_, kind) => kind)
    .filter(kind => awaitBarrier({ kind }))
  assert.deepEqual(excluded, [
    116, 133, 136, 146, 150, 151, 154, 155, 163, 169, 172, 174, 177,
    ...Array.from({ length: 27 }, (_, i) => 180 + i), 219, 220, 263, 265, 266, 268
  ])
  assert.throws(() => awaitBarrier({ kind: ts.SyntaxKind.Count }), /syntax kind/)
})

test('the statement and source file await flags can differ', () => {
  const flag = ts.TransformFlags.ContainsPossibleTopLevelAwait
  for (const [source, marked, propagated] of [
    ['function f(@await() x:T) {}', true, false],
    ['function f(){await(p)}', false, false],
    ['class C { [await(p)](){} }', true, true],
    ['class C { f(){await(p)} }', false, false],
    ['const await = 1;', false, false],
    ['if(p) await(q);', true, true],
    ['obj.await;', false, false],
    ['await: x;', true, true],
    ['enum T { P=await(p) }', false, false],
    ['namespace N { await(p); }', false, false]
  ]) {
    const file = ts.createSourceFile('script.ts', source, ts.ScriptTarget.Latest, true)
    assert.deepEqual(file.parseDiagnostics, [], source)
    assert.equal(file.statements.length, 1, source)
    const stmt = file.statements[0]
    assert.equal(Boolean(stmt.transformFlags & flag), marked, source)
    assert.equal(Boolean(file.transformFlags & flag), propagated, source)
    assert.equal(propagated, marked && !awaitBarrier(stmt), source)
  }
})

test('each grammar obligation occurs once', () => {
  assert.throws(() => inventory(table.replace(file + '\n', '')), /Unlisted rules file/)
  assert.throws(() => inventory(table + file + '\n'), /repeated rule file/)
  assert.throws(() => inventory(table.replace(file, 'stale' + file)), /Unknown/)
})

test('covered rules identify actual contracts', () => {
  assert.throws(() => inventory(table.replace(',choice=FileChoice.Choice', '')), /Unlisted grammar clause preview choice/)
  assert.throws(() => inventory(table.replace(',choice=FileChoice.Response', '')), /Unlisted grammar clause probe choice/)
  assert.throws(() => inventory(table.replace(',choice=File.RouteFor', '')), /Unlisted grammar clause prepare choice/)
  assert.throws(() => inventory(table.replace(/^reparse\t.*\n/m, '')), /Unlisted rules reparse/)
  assert.throws(() => inventory(table.replace('run=File.File', 'missing=File.File')), /Stale clause/)
  assert.throws(() => inventory(table.replace('run=File.File', 'run=File.Report')), /Stale clause/)
  for (const name of ['parse_sequence', 'parse_expr']) {
    const changed = table.split('\n').map(line => line.startsWith(name + '\t')
      ? line.replace(',compiler=OperandAgreement.Meaning', '') : line).join('\n')
    assert.throws(() => inventory(changed), new RegExp('Unlisted grammar clause ' + name + ' compiler'))
  }
  assert.throws(() => inventory(table.replace('derivation=Links.Chain,compiler=ChainAgreement.Meaning', 'derivation=Links.Chain')), /Unlisted grammar clause parse_left compiler/)
  assert.throws(() => inventory(table.replace('derivation=Links.Base,compiler=ChainAgreement.Meaning', 'derivation=Links.Base')), /Unlisted grammar clause parse_heritage compiler/)
  assert.throws(() => inventory(table.replace('derivation=Links.Chain,compiler=ChainAgreement.Target', 'derivation=Links.Chain')), /Unlisted grammar clause parse_chain compiler/)
  assert.throws(() => inventory(table.replace(',compiler=TemplateAgreement.Meaning', '')), /Unlisted grammar clause parse_template compiler/)
  assert.throws(() => inventory(table.replace(',compiler=ElementAgreement.Meaning', '')), /Unlisted grammar clause items compiler/)
  assert.throws(() => inventory(table.replace(',compiler=PrimaryAgreement.Group', '')), /Unlisted grammar clause grouped compiler/)
  assert.throws(() => inventory(table.replace(',compiler=SignatureAgreement.Body', '')), /Unlisted grammar clause parse_type_body compiler/)
  assert.throws(() => inventory(table.replace(',choice=SignatureAgreement.ObjectType', '')), /Unlisted grammar clause parse_base choice/)
  assert.throws(() => inventory(table.replace(',origin=TypeAgreement.Grouping', '')), /Unlisted grammar clause parse_base origin/)
  assert.throws(() => inventory(table.replace(',compiler=TypeAgreement.Index', '')), /Unlisted grammar clause parse_index_type compiler/)
  assert.throws(() => inventory(table.replace(',compiler=TypeAgreement.Inference', '')), /Unlisted grammar clause parse_infer compiler/)
  assert.throws(() => inventory(table.replace(',compiler=TypeOperandAgreement.Meaning', '')), /Unlisted grammar clause parse_operand compiler/)
  assert.throws(() => inventory(table.replace(',compiler=UnionAgreement.Disjunction', '')), /Unlisted grammar clause parse_union compiler/)
  assert.throws(() => inventory(table.replace(',compiler=UnionAgreement.Conjunction', '')), /Unlisted grammar clause parse_intersection compiler/)
  assert.throws(() => inventory(table.replace(',compiler=TypeAgreement.Returned', '')), /Unlisted grammar clause parse_return_type compiler/)
  assert.throws(() => inventory(table.replace(',compiler=TypeAgreement.AssertionType', '')), /Unlisted grammar clause parse_assertion compiler/)
  assert.throws(() => inventory(table.replace(',compiler=TypeResult.Meaning', '')), /Unlisted grammar clause parse_type compiler/)
  assert.throws(() => inventory(table.replace(',compiler=TypeResult.Body', '')), /Unlisted grammar clause type_expression compiler/)
  assert.throws(() => inventory(table.replace(',compiler=TemplateTypeAgreement.Meaning', '')), /Unlisted grammar clause parse_template_type compiler/)
  assert.throws(() => inventory(table.replace(',literal=LiteralAgreement.Meaning', '')), /Unlisted grammar clause parse_base literal/)
  assert.throws(() => inventory(table.replace(',compiler=MappedAgreement.Parameter', '')), /Unlisted grammar clause mapped_parameter compiler/)
  assert.throws(() => inventory(table.replace(',compiler=MappedAgreement.Meaning', '')), /Unlisted grammar clause parse_mapped compiler/)
  assert.throws(() => inventory(table.replace(',compiler=SourceFields.OptionsMeaning', '')), /Unlisted grammar clause parse_attributes compiler/)
  assert.throws(() => inventory(table.replace(',compiler=EntityFields.Named', '')), /Unlisted grammar clause entity_name compiler/)
  assert.throws(() => inventory(table.replace(',compiler=ReferenceAgreement.Meaning', '')), /Unlisted grammar clause parse_reference compiler/)
  assert.throws(() => inventory(table.replace(',compiler=TupleAgreement.Element', '')), /Unlisted grammar clause parse_tuple_type compiler/)
  assert.throws(() => inventory(table.replace(',compiler=TupleAgreement.Item', '')), /Unlisted grammar clause parse_tuple_member compiler/)
  assert.throws(() => inventory(table.replace(',compiler=TupleAgreement.Meaning', '')), /Unlisted grammar clause parse_tuple compiler/)
  assert.throws(() => inventory(table.replace(',compiler=SignatureAgreement.Expression', '')), /Unlisted grammar clause parse_function compiler/)
  assert.throws(() => inventory(table.replace(',compiler=SignatureAgreement.ClassExpression', '')), /Unlisted grammar clause parse_class compiler/)
  assert.throws(() => inventory(table.replace(',compiler=SignatureAgreement.Decorated', '')), /Unlisted grammar clause decorated_expression compiler/)
  assert.throws(() => inventory(table.replace(',choice=StatementLookahead.Verdict', '')), /Unlisted grammar clause parse_statement choice/)
  assert.throws(() => inventory(table.replace(',compiler=JsxContainers.Meaning', '')), /Unlisted grammar clause jsx_expression compiler/)
  assert.throws(() => inventory(table.replace(',compiler=JsxNames.Meaning', '')), /Unlisted grammar clause tag_name compiler/)
  assert.throws(() => inventory(table.replace(',compiler=JsxTree.Attributes', '')), /Unlisted grammar clause attributes compiler/)
  assert.throws(() => inventory(table.replace(',compiler=JsxTree.Children', '')), /Unlisted grammar clause children compiler/)
  assert.throws(() => inventory(table.replace(',compiler=JsxTree.Meaning', '')), /Unlisted grammar clause parse_jsx compiler/)
  assert.throws(() => inventory(table.replace(',choice=ParameterGuard.Meaning', '')), /Unlisted grammar clause parse_parameter choice/)
  assert.throws(() => inventory(table.replace(',compiler=BindingTree.Meaning', '')), /Unlisted grammar clause parse_binding compiler/)
  assert.throws(() => inventory(table.replace(',compiler=VariableAgreement.Meaning', '')), /Unlisted grammar clause parse_variable compiler/)
  assert.throws(() => inventory(table.replace(',compiler=VariableAgreement.Declarations', '')), /Unlisted grammar clause parse_variables compiler/)
  assert.throws(() => inventory(table.replace(',compiler=ParameterAgreement.Meaning', '')), /Unlisted grammar clause parse_parameter compiler/)
  assert.throws(() => inventory(table.replace(',compiler=SignatureRows.Meaning', '')), /Unlisted grammar clause parse_parameters compiler/)
  assert.throws(() => inventory(table.replace(',compiler=ConstraintAgreement.Meaning', '')), /Unlisted grammar clause constraint_value compiler/)
  assert.throws(() => inventory(table.replace(',compiler=GenericTailAgreement.Fallback', '')), /Unlisted grammar clause expression_constraint compiler/)
  assert.throws(() => inventory(table.replace(',compiler=GenericTailAgreement.Meaning', '')), /Unlisted grammar clause type_parameter_tail compiler/)
  assert.throws(() => inventory(table.replace(',compiler=GenericAgreement.Head', '')), /Unlisted grammar clause type_parameter_head compiler/)
  assert.throws(() => inventory(table.replace(',compiler=GenericAgreement.Meaning', '')), /Unlisted grammar clause parse_type_parameters compiler/)
  assert.throws(() => inventory(table.replace(',compiler=KeyAgreement.Meaning', '')), /Unlisted grammar clause parse_property_name compiler/)
  assert.throws(() => inventory(table.replace(',compiler=BindingTree.Element', '')), /Unlisted grammar clause binding_element compiler/)
  assert.throws(() => inventory(table.replace(',compiler=DecoratorAgreement.Meaning', '')), /Unlisted grammar clause decorator compiler/)
  assert.throws(() => inventory(table.replace(',compiler=HeritageAgreement.Meaning', '')), /Unlisted grammar clause heritage compiler/)
  assert.throws(() => inventory(table.replace(',compiler=EnumAgreement.Meaning', '')), /Unlisted grammar clause enumeration compiler/)
  assert.throws(() => inventory(table.replace(',compiler=ExportFields.Group', '')), /Unlisted grammar clause export_bindings compiler/)
  assert.throws(() => inventory(table.replace(',compiler=MemberAgreement.Meaning', '')), /Unlisted grammar clause class_member compiler/)
  assert.throws(() => inventory(table.replace(',compiler=TypeSignatureAgreement.Meaning', '')), /Unlisted grammar clause parse_signature compiler/)
  assert.throws(() => inventory(table.replace(',compiler=MemberAgreement.Indexed', '')), /Unlisted grammar clause parse_index_signature compiler/)
  assert.throws(() => inventory(table.replace(',compiler=TypeMemberAgreement.Meaning', '')), /Unlisted grammar clause parse_member compiler/)
  assert.throws(() => inventory(table.replace(',compiler=ObjectAgreement.Meaning', '')), /Unlisted grammar clause parse_property compiler/)
  assert.throws(() => inventory(table.replace(',compiler=DocValueAgreement.Meaning', '')), /Unlisted grammar clause parse_doc_value compiler/)
  assert.throws(() => inventory(table.replace(',compiler=DocParameterAgreement.Path', '')), /Unlisted grammar clause parse_doc_path compiler/)
  assert.throws(() => inventory(table.replace(',compiler=DocParameterAgreement.Meaning', '')), /Unlisted grammar clause parse_doc_parameter compiler/)
  assert.throws(() => inventory(table.replace(',compiler=DocFunctionAgreement.Meaning', '')), /Unlisted grammar clause parse_jsdoc_function compiler/)
  assert.throws(() => inventory(table.replace(',compiler=InvalidNameAgreement.Meaning', '')), /Unlisted grammar clause expression_statement compiler/)
  assert.throws(() => inventory(table.replace(',compiler=InferAgreement.Meaning', '')), /Unlisted grammar clause infer_bound compiler/)
  assert.throws(() => inventory(table.replace(',choice=TypeProduction.Verified', '')), /Unlisted grammar clause parse_type choice/)
  assert.throws(() => inventory(table.replace(',choice=SeriesAgreement.Union', '')), /Unlisted grammar clause parse_union choice/)
  assert.throws(() => inventory(table.replace(',choice=SeriesAgreement.Intersection', '')), /Unlisted grammar clause parse_intersection choice/)
  assert.throws(() => inventory(table.replace(',choice=PassProduction.Result', '')), /Unlisted grammar clause file choice/)
  assert.throws(() => inventory(table.replace(',choice=ConstituentAgreement.Meaning', '')), /Unlisted grammar clause parse_constituent choice/)
  assert.throws(() => inventory(table.replace(',choice=VariableResult.Declarator', '')), /Unlisted grammar clause parse_variable choice/)
  assert.throws(() => inventory(table.replace(',choice=VariableResult.Declarations', '')), /Unlisted grammar clause parse_variables choice/)
  assert.throws(() => inventory(table.replace(',choice=VariableLoop.Meaning', '')), /Unlisted grammar clause parse_for choice/)
  assert.throws(() => inventory(table.replace(',choice=AnnotationProduction.Result', '')), /Unlisted grammar clause parse_annotation choice/)
  assert.throws(() => inventory(table.replace(',choice=InitializerProduction.Result', '')), /Unlisted grammar clause initializer choice/)
  assert.throws(() => inventory(table.replace(',choice=ModifiedResult.Whole', '')), /Unlisted grammar clause parse_declaration choice/)
  assert.throws(() => inventory(table.replace(',choice=GenericHead.Checked', '')), /Unlisted grammar clause type_parameter_head choice/)
  assert.throws(() => inventory(table.replace(',choice=GenericFallback.Meaning', '')), /Unlisted grammar clause expression_constraint choice/)
  assert.throws(() => inventory(table.replace(',choice=GenericParameter.Meaning', '')), /Unlisted grammar clause type_parameter_tail choice/)
  assert.throws(() => inventory(table.replace(',choice=GenericResult.Result', '')), /Unlisted grammar clause parse_type_parameters choice/)
  assert.throws(() => inventory(table.replace(',choice=ArgumentResult.Result', '')), /Unlisted grammar clause parse_type_arguments choice/)
  assert.throws(() => inventory(table.replace(',choice=ReferenceResult.Result', '')), /Unlisted grammar clause parse_reference choice/)
  for (const [name, relation] of [
    ['condition', 'Result'], ['parse_sequence', 'Commas'],
    ['required_statement', 'BodyResult'], ['parse_control', 'ControlResult'], ['parse_block', 'BlockResult'],
    ['expression_statement', 'ExpressionResult'], ['parse_jump', 'JumpResult'],
    ['parse_try', 'HandlerResult'], ['parse_for', 'IterationResult'], ['parse_switch', 'SelectionResult']
  ]) {
    const changed = table.replace(`,grammar=PhraseGrammar.${relation}`, '')
    assert.throws(() => inventory(changed), new RegExp('Unlisted grammar clause ' + name + ' grammar'))
  }
  assert.throws(() => inventory(table.replace(',grammar=SeriesResult.Union', '')), /Unlisted grammar clause parse_union grammar/)
  assert.throws(() => inventory(table.replace(',grammar=SeriesResult.Intersection', '')), /Unlisted grammar clause parse_intersection grammar/)
  assert.throws(() => inventory(table.replace(',grammar=SeriesResult.Constituent', '')), /Unlisted grammar clause parse_constituent grammar/)
  assert.throws(() => inventory(table.replace(',choice=IndexProduction.Result', '')), /Unlisted grammar clause parse_index_type choice/)
  assert.throws(() => inventory(table.replace(',choice=InferResult.Result', '')), /Unlisted grammar clause parse_infer choice/)
  assert.throws(() => inventory(table.replace(',choice=InferBoundResult.Result', '')), /Unlisted grammar clause infer_bound choice/)
  assert.throws(() => inventory(table.replace(',choice=OperandResult.Result', '')), /Unlisted grammar clause parse_operand choice/)
  assert.throws(() => inventory(table.replace(',choice=AssertionResult.Result', '')), /Unlisted grammar clause parse_assertion choice/)
  assert.throws(() => inventory(table.replace(',choice=TupleResult.Result', '')), /Unlisted grammar clause parse_tuple choice/)
  assert.throws(() => inventory(table.replace(',choice=TupleMemberResult.Checked', '')), /Unlisted grammar clause parse_tuple_member choice/)
  assert.throws(() => inventory(table.replace(',choice=TupleElementResult.Result', '')), /Unlisted grammar clause parse_tuple_type choice/)
  assert.throws(() => inventory(table.replace(',choice=TypeTemplateResult.Result', '')), /Unlisted grammar clause parse_template_type choice/)
  assert.throws(() => inventory(table.replace(',origin=StatementResult.Checked', '')), /Unlisted grammar clause parse_statement origin/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseGrammar.ListResult', '')), /Unlisted grammar clause parse_variables grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseGrammar.DeclaratorResult', '')), /Unlisted grammar clause parse_variable grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseGrammar.InitializerResult', '')), /Unlisted grammar clause initializer grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Annotation', '')), /Unlisted grammar clause parse_annotation grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.ReturnAnnotation', '')), /Unlisted grammar clause parse_return_annotation grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.PropertyName', '')), /Unlisted grammar clause parse_property_name grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Binding', '')), /Unlisted grammar clause parse_binding grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Element', '')), /Unlisted grammar clause binding_element grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Declaration', '')), /Unlisted grammar clause parse_declaration grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Namespace', '')), /Unlisted grammar clause module grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Decorator', '')), /Unlisted grammar clause decorator grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Summary', '')), /Unlisted grammar clause scan_modifiers grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.ModifierList', '')), /Unlisted grammar clause parse_modifiers grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.DecoratedClass', '')), /Unlisted grammar clause decorated_expression grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Function', '')), /Unlisted grammar clause parse_function grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Method', '')), /Unlisted grammar clause parse_method grammar/)
  assert.throws(() => inventory(table.replace(',grammar=HeritageResult.Base', '')), /Unlisted grammar clause parse_heritage grammar/)
  assert.throws(() => inventory(table.replace(',grammar=HeritageResult.Clauses', '')), /Unlisted grammar clause heritage grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Class', '')), /Unlisted grammar clause parse_class grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Field', '')), /Unlisted grammar clause parse_field grammar/)
  assert.throws(() => inventory(table.replace(',grammar=IndexResult.Result', '')), /Unlisted grammar clause parse_index_signature grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Member', '')), /Unlisted grammar clause class_member grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.ArrowSignature', '')), /Unlisted grammar clause arrow_signature grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.ArrowBody', '')), /Unlisted grammar clause parse_arrow grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Infix', '')), /Unlisted grammar clause parse_binary grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.ArrowProbe', '')), /Unlisted grammar clause arrow_start grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.TypeArguments', '')), /Unlisted grammar clause parse_type_arguments grammar/)
  assert.throws(() => inventory(table.replace(',grammar=ConstraintValueResult.Result', '')), /Unlisted grammar clause constraint_value grammar/)
  assert.throws(() => inventory(table.replace(',grammar=ParameterTailResult.ExpressionResult', '')), /Unlisted grammar clause expression_constraint grammar/)
  assert.throws(() => inventory(table.replace(',grammar=ParameterTailResult.Result', '')), /Unlisted grammar clause type_parameter_tail grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.TypeParameters', '')), /Unlisted grammar clause parse_type_parameters grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Parameter', '')), /Unlisted grammar clause parse_parameter grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Parameters', '')), /Unlisted grammar clause parse_parameters grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.DocValue', '')), /Unlisted grammar clause parse_doc_value grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.DocParameter', '')), /Unlisted grammar clause parse_doc_parameter grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.DocPath', '')), /Unlisted grammar clause parse_doc_path grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Substitution', '')), /Unlisted grammar clause template_value grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Template', '')), /Unlisted grammar clause parse_template grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Unary', '')), /Unlisted grammar clause parse_unary grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.ObjectProperty', '')), /Unlisted grammar clause parse_property grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Instantiation', '')), /Unlisted grammar clause type_args grammar/)
  assert.throws(() => inventory(table.replace(',grammar=ArrowTrialResult.Trial', '')), /Unlisted grammar clause try_arrow grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Assignment', '')), /Unlisted grammar clause parse_expr grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Chain', '')), /Unlisted grammar clause parse_chain grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Left', '')), /Unlisted grammar clause parse_left grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.JsxElement', '')), /Unlisted grammar clause parse_jsx grammar/)
  assert.throws(() => inventory(table.replace(',grammar=SpecifierResult.One', '')), /Unlisted grammar clause parse_specifier grammar/)
  assert.throws(() => inventory(table.replace(',grammar=SpecifierResult.List', '')), /Unlisted grammar clause parse_specifiers grammar/)
  assert.throws(() => inventory(table.replace(',grammar=QualifiedResult.Exact', '')), /Unlisted grammar clause entity_name grammar/)
  assert.throws(() => inventory(table.replace(',grammar=ImportClauseCorrespondence.Bindings', '')), /Unlisted grammar clause import_bindings grammar/)
  assert.throws(() => inventory(table.replace(',grammar=ImportClauseCorrespondence.Clause', '')), /Unlisted grammar clause import_clause grammar/)
  assert.throws(() => inventory(table.replace(',grammar=AliasResult.Result', '')), /Unlisted grammar clause parse_alias grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Import', '')), /Unlisted grammar clause parse_import grammar/)
  assert.throws(() => inventory(table.replace(',grammar=ExportBindingCorrespondence.Bindings', '')), /Unlisted grammar clause export_bindings grammar/)
  assert.throws(() => inventory(table.replace(',grammar=PhraseResult.Export', '')), /Unlisted grammar clause parse_export grammar/)
  assert.throws(() => inventory(table.replace(',grammar=FunctionLookaheadResult.Result', '')), /Unlisted grammar clause function_type grammar/)
  assert.throws(() => inventory(table.replace(',grammar=ReturnTypeResult.Result', '')), /Unlisted grammar clause parse_return_type grammar/)
  assert.throws(() => inventory(table.replace(',nested=CallableResult.Result', '')), /Unlisted grammar clause parse_type nested/)
  assert.throws(() => inventory(table.replace(',grammar=ImportOptionsResult.Result', '')), /Unlisted grammar clause parse_attributes grammar/)
  assert.throws(() => inventory(table.replace(',grammar=ReferenceGrammarResult.Result', '')), /Unlisted grammar clause parse_reference grammar/)
  assert.throws(() => inventory(table.replace(',grammar=DocFunctionResult.Result', '')), /Unlisted grammar clause parse_jsdoc_function grammar/)
  assert.throws(() => inventory(table.replace(',grammar=AssertionGrammarResult.Result', '')), /Unlisted grammar clause parse_assertion grammar/)
  assert.throws(() => inventory(table.replace(',grammar=TypeSignatureResult.Result', '')), /Unlisted grammar clause parse_signature grammar/)
  assert.throws(() => inventory(table.replace(',grammar=TypeMemberResult.Result', '')), /Unlisted grammar clause parse_member grammar/)
  assert.throws(() => inventory(table.replace(',grammar=TypeBodyResult.ListResult', '')), /Unlisted grammar clause parse_members grammar/)
  assert.throws(() => inventory(table.replace(',grammar=TypeBodyResult.Result', '')), /Unlisted grammar clause parse_type_body grammar/)
  assert.throws(() => inventory(table.replace(',grammar=MappedResult.Result', '')), /Unlisted grammar clause parse_mapped grammar/)
  assert.throws(() => inventory(table.replace(',grammar=TypeDeclarationResult.Result', '')), /Unlisted grammar clause type_declaration grammar/)
  assert.throws(() => inventory(table.replace(',grammar=EnumResult.Result', '')), /Unlisted grammar clause enumeration grammar/)
  assert.throws(() => inventory(table.replace(',grammar=TupleValueResult.Result', '')), /Unlisted grammar clause parse_tuple_type grammar/)
  assert.throws(() => inventory(table.replace(',grammar=TupleMemberGrammarResult.Result', '')), /Unlisted grammar clause parse_tuple_member grammar/)
  assert.throws(() => inventory(table.replace(',grammar=TupleGrammarResult.Result', '')), /Unlisted grammar clause parse_tuple grammar/)
  assert.throws(() => inventory(table.replace(',grammar=InferConstraintResult.Result', '')), /Unlisted grammar clause infer_bound grammar/)
  assert.throws(() => inventory(table.replace(',grammar=InferGrammarResult.Result', '')), /Unlisted grammar clause parse_infer grammar/)
  assert.throws(() => inventory(table.replace(',grammar=IndexGrammarResult.Result', '')), /Unlisted grammar clause parse_index_type grammar/)
  assert.throws(() => inventory(table.replace(',grammar=OperandGrammarResult.Result', '')), /Unlisted grammar clause parse_operand grammar/)
  assert.throws(() => inventory(table.replace(',nested=SeriesGrammarResult.Union', '')), /Unlisted grammar clause parse_union nested/)
  assert.throws(() => inventory(table.replace(',nested=SeriesGrammarResult.Intersection', '')), /Unlisted grammar clause parse_intersection nested/)
  assert.throws(() => inventory(table.replace(',nested=SeriesGrammarResult.Constituent', '')), /Unlisted grammar clause parse_constituent nested/)
  assert.throws(() => inventory(table.replace(',transition=PhraseResult.TypeEntry', '')), /Unlisted grammar clause parse_type transition/)
  assert.throws(() => inventory(table.replace(',grammar=ConditionalResult.Result', '')), /Unlisted grammar clause type_expression grammar/)
  assert.throws(() => inventory(table.replace(',compiler=UnaryAgreement.Meaning', '')), /Unlisted grammar clause parse_unary compiler/)
  assert.throws(() => inventory(table.replace(',compiler=BinaryAgreement.Meaning', '')), /Unlisted grammar clause parse_binary compiler/)
  assert.throws(() => inventory(table.replace(',jumps=Statements.Jumps', '')), /Unlisted grammar clause/)
  assert.throws(() => inventory(table.replace(',compiler=KindAgreement.Dispatch', '')), /Unlisted grammar clause/)
  assert.throws(() => inventory(table.replace(',compiler=KindAgreement.PrimaryDispatch', '')), /Unlisted grammar clause/)
  assert.throws(() => inventory(table.replace(',compiler=KindAgreement.NonArrayDispatch', '')), /Unlisted grammar clause/)
  assert.throws(() => inventory(table.replace(',origin=DeclarationKinds.CheckedOrigin', '')), /Unlisted grammar clause/)
  assert.throws(() => inventory(table.replace(',pass=FileProof.Pass', '')), /Unlisted grammar clause/)
  assert.throws(() => inventory(table.replace('run=File.File,pass=FileProof.Pass,choice=PassProduction.Result', '-')), /Bad scope/)
})

test('a budgeted rule requires a public specialization and a declaration', () => {
  const rule = 'pub from Rattle.seedbed_typescript.specs.Rules 256 use First, Second'
  const def = 'mod Rules (cap : ℕ) where\npub data Second : Type 0 where\n'
  const check = (line, body = def) => declared('View', 'Second', path => {
    if (path === 'specs/View.antt') return line
    assert.equal(path, 'specs/Rules.antt')
    return body
  })
  assert.ok(check(rule))
  assert.ok(!check(rule.replace('pub ', '')))
  assert.ok(!check(rule.replace('256', '257')))
  assert.ok(!check(rule.replace('Second', 'Seconds')))
  assert.ok(!check(rule, def.replace('ℕ', 'Bool')))
  assert.ok(!check(rule, def.replace('Rules', 'Other')))
  assert.ok(!check(rule, def.replace('Second', 'Third')))
})

test('a grammar module must forward its own depth parameter to the reexported production', () => {
  const view = 'mod View (limit : ℕ) where\npub from Rattle.seedbed_typescript.specs.Rules limit use Variable'
  const rules = 'mod Rules (cap : ℕ) where\npub data Variable : Type 0 where\n'
  const check = (source, target = rules) => declared('View', 'Variable', path => {
    if (path === 'specs/View.antt') return source
    assert.equal(path, 'specs/Rules.antt')
    return target
  })
  assert.ok(check(view))
  assert.ok(!check(view.replace(' limit use', ' cap use')))
  assert.ok(!check(view.replace(' limit use', ' 256 use')))
  assert.ok(!check(view.replace(' limit use', ' use')))
  assert.ok(!check(view.replace('View', 'Other')))
  assert.ok(!check(view.replace('ℕ', 'Bool')))
  assert.ok(!check(view.split('\n')[1]))
  assert.ok(!check(view, rules.replace('ℕ', 'Bool')))
  assert.ok(!check(view, rules.split('\n')[1]))
})

test('a budget-independent import requires a matching unparameterized declaration', () => {
  const rule = 'pub from Rattle.seedbed_typescript.specs.Terminals use Regex, Pattern'
  const def = 'pub data Regex : Type 0 where\n'
  const check = (line, body = def) => declared('View', 'Regex', path => {
    if (path === 'specs/View.antt') return line
    assert.equal(path, 'specs/Terminals.antt')
    return body
  })
  assert.ok(check(rule))
  assert.ok(!check(rule.replace('pub ', '')))
  assert.ok(!check(rule.replace('Regex', 'RegexMove')))
  assert.ok(!check(rule.replace(' use', ' 256 use')))
  assert.ok(!check(rule, def.replace('Regex', 'Pattern')))
  assert.ok(!check(rule, 'mod Terminals (cap : ℕ) where\n' + def))
  assert.ok(!check(rule, 'mod Terminals (x : Bool) where\n' + def))
})

test('construction references name registered AnTT definitions', () => {
  const absent = file.split('\t').slice(0, 3).join('\t') + '\t'
  for (const bad of ['', 'Missing.settled', 'StatementInduction.stale', 'StatementInduction.*']) {
    assert.throws(() => inventory(table.replace(file, absent + bad)), /Missing construction for file/)
  }
})

const links = `pub data Goal : Type 0 where
    seq : Bool → Parser → Parser → Step → Goal
    expression : Parser → Parser → Step → Goal
    prefix : Parser → Parser → Goal
`
const proof = `Contract (links.seq true a b r) mode = Proved mode (Fixed (links.seq true) a b r)
Contract (links.seq false a b _) mode = Proved mode (Prefix a b)
Contract (links.expression a b r) _ = Fixed links.expression a b r
Contract (links.prefix a b) _ = ⊤
step (links.seq full a b r) = sequence full a b r
step (links.expression _ _ _) = λ _ _ h. h
step (links.prefix _ _) = λ _ _ h. h
`

test('induction counts modes once and separates premises and trivial conclusions', () => {
  assert.deepEqual(agreement(links, proof), { step: ['seq'], premise: ['expression'], trivial: ['prefix'] })
  assert.throws(() => agreement(links, proof.replace(/^Contract .*false.*$/m, '')), /Missing agreement/)
  assert.throws(() => agreement(links, proof.replace('false', 'true')), /Duplicate agreement/)
  assert.throws(() => agreement(links, proof.replace('Proved mode', 'Unknown mode')), /Review agreement/)
  assert.throws(() => agreement(links, proof.replace(' _ = ⊤', ' _ = Unclassified')), /Review agreement/)
  const mixed = proof.replace('mode = Proved mode (Prefix a b)', '_ = ⊤')
  assert.throws(() => agreement(links, mixed), /Review agreement/)
})

test('the induction inventory requires every linked goal and step', () => {
  assert.throws(() => agreement(links + '    more : Parser → Goal\n', proof), /Missing agreement/)
  assert.throws(() => agreement(links, proof.replace('step (links.seq', 'step (links.extra')), /Unknown agreement/)
  assert.throws(() => agreement(links, proof.replace(/^step .*prefix.*$/m, '')), /Missing induction/)
  assert.throws(() => agreement(links, proof + 'step (links.prefix _ _) = f'), /Duplicate induction/)
})

test('budget sufficiency separates complete calls, prefix modes and missing proofs', () => {
  const names = Object.values(agreement()).flat()
  const source = readFileSync('specs/ProductionBudget.antt', 'utf8')
  const scan = (text, lib = 'pub mod ProductionBudget') =>
    budgets(names, path => path === 'specs/Lib.antt' ? lib : text)
  const { answers, prefixes } = scan(source)
  assert.ok(answers.includes('seq true') && answers.includes('destructure g.target'))
  assert.ok(prefixes.includes('seq false') && prefixes.includes('destructure g.items'))
  assert.throws(() => scan(source, ''), /Unregistered/)
  assert.throws(() => scan(source.replace(/^complete .*annotation flag true.*$/m, '')), /Missing budget/)
  assert.throws(() => scan(source.replace('Answer cap g.block a', '⊤')), /Review budget result/)
  assert.throws(() => scan(source.replace('Prefix (g.seq false', 'Prefix (g.seq true')), /Review budget prefix/)
  assert.throws(() => scan(source.replace('Sufficient (g.seq true', 'Sufficient (g.seq false')), /budget/)
  assert.throws(() => scan(source + 'complete (g.prefix a b) = f'), /Unexpected budget proof/)
})

test('budget replay counts public steps separately from fixed-budget agreement', () => {
  const source = `pub lift : {lo hi : ℕ} {full : Bool} {a b : Parser} {r : Step} → lo ≤ hi →
    Lift (seq full a b r) (Children lo) (Children hi)
lift h d ok = body h d ok
`
  const scan = (code, lib = 'pub mod ExampleReplay') =>
    replay(['seq', 'prefix'], path => path === 'specs/Lib.antt' ? lib : code)
  const report = scan(source)
  assert.deepEqual(report.pending, ['prefix'])
  assert.deepEqual(report.steps.get('seq'), { module: 'ExampleReplay', fn: 'lift' })
  assert.equal(scan(source, 'pub mod Example').steps.size, 0)
  assert.equal(scan(source.replace('pub ', '')).steps.size, 0)
  assert.throws(() => scan(source.replace('full a', 'true a')), /Restricted/)
  assert.throws(() => scan(source.replace('seq', 'other')), /Review replay/)
  assert.throws(() => scan(source.replace('lo ≤ hi', 'hi ≤ lo')), /Review replay/)
  assert.throws(() => scan(source + source), /Duplicate replay/)
})

test('raw forest growth distinguishes vacuous goals and rejects specialization', () => {
  const contracts = [
    'Growth (goal.seq _ a b r) = Append a b r',
    'Growth (goal.jump m a b r) = Enclose m a b r',
    'Growth (goal.rejected-infix _ _ _ _) = ⊤'
  ]
  const source = `pub sequence : {cap : ℕ} {full : Bool} {a b : Parser} {r : Step} →
    GoalStep cap (seq full a b r)
sequence d next = proof d next
`
  const scan = (code, rows = contracts) => growth(['seq', 'jump', 'rejected-infix'], path =>
    path === 'specs/GrowthAt.antt' ? rows.join('\n') : path === 'specs/Lib.antt' ? 'pub mod ExampleGrowth' : code)
  const result = scan(source)
  assert.equal(scan(source.replace('full : Bool', 'full : ℕ')).steps.size, 1)
  assert.deepEqual(result.trivial, ['rejected-infix'])
  assert.deepEqual(result.pending, ['jump'])
  assert.deepEqual(result.steps.get('seq'), { module: 'ExampleGrowth', fn: 'sequence' })
  assert.equal(scan(source.replace('pub ', '')).steps.size, 0)
  assert.throws(() => scan(source, contracts.slice(1)), /Missing growth/)
  assert.throws(() => scan(source + source), /Duplicate growth/)
  assert.throws(() => scan(source.replace('seq full', 'seq false')), /Restricted/)
  assert.throws(() => scan(source.replace('seq full', 'seq fixed')), /Restricted/)
  assert.throws(() => scan(source.replace(' a b r)', ' a a r)')), /Restricted/)
  assert.throws(() => scan(source.replace('GoalStep cap', 'GoalStep 256')), /Review growth step/)
  assert.throws(() => scan(source.replace('seq full', 'rejected-infix full')), /Review growth step/)
})

test('public contracts are unconditional and refer to the promised relations and arguments', () => {
  entryPoints()
  const change = (pattern, replacement) => () => entryPoints(path =>
    readFileSync(path, 'utf8').replace(pattern, replacement))
  assert.throws(change(/^ +ensures verified.*\n/m, ''), /parse_checked verified/)
  assert.throws(change('checks.Result restricted nodes.now', 'checks.Result false nodes.now'), /syntax_issue preorder/)
  assert.throws(change('syntax.Exact source.now tsx restricted', 'syntax.Exact source.now restricted tsx'), /parse_syntax exact/)
  assert.throws(change('syntax.Language source.now tsx restricted', 'syntax.Language source.now tsx false'), /parse_syntax language/)
  assert.throws(change('SyntaxFile as syntax', 'File as syntax'), /parse_syntax exact/)
  assert.throws(change('CheckedFile as checkedfile', 'Other as checkedfile'), /parse_checked verified/)
  assert.throws(change('source_depth.Capacity bytes result', 'source_depth.Capacity 0 result'), /sufficient_depth capacity/)
  assert.throws(change('computed.Raw source.now tsx', 'computed.Raw source.now false'), /parse settled/)
  assert.throws(change('file_contract.Raw 256 source.now tsx', 'file_contract.Raw 255 source.now tsx'), /parse grammar/)
  assert.throws(change('file_contract.Declaration 256 source.now false', 'file_contract.Declaration 255 source.now false'), /parse_declaration_file grammar/)
  assert.throws(change('file_contract.Checked 256 source.now tsx', 'file_contract.Checked 255 source.now tsx'), /parse_checked grammar/)
  assert.throws(change('file_contract.DeclarationChecked 256 source.now false', 'file_contract.DeclarationChecked 255 source.now false'), /parse_declaration_file_checked grammar/)
  assert.throws(change('program.JavaScript source.now jsx', 'program.Parse source.now jsx'), /parse_javascript run/)
  assert.throws(change('agreement.Exact program.JavaScriptChecked', 'agreement.Exact program.Checked'), /parse_javascript_checked exact/)
  assert.throws(change('ambient.Parse 256 source.now false', 'ambient.Parse 256 source.now true'), /parse_declaration_file run/)
  assert.throws(change('limits.Stable ambient.Checked', 'limits.Stable ambient.Parse'), /parse_declaration_file_checked stable/)
  assert.throws(change('ambient.AfterCheck source.now', 'ambient.Raw source.now'), /parse_declaration_file_checked settled/)
  assert.throws(change('language.Raw source.now tsx', 'language.Raw source.now true'), /parse language/)
  assert.throws(change('language.AfterCheck source.now tsx', 'language.Raw source.now tsx'), /parse_checked language/)
  assert.throws(change('program.Reading source.now', 'program.Verdict source.now'), /parse verdict/)
  assert.throws(change('program.Verdict source.now', 'program.Reading source.now'), /parse_checked verdict/)
  assert.throws(change(/^ +ensures stages.*\n/m, ''), /parse stages/)
  assert.throws(change('routes.Validated source.now tsx', 'routes.Validated source.now false'), /parse_checked stages/)
  assert.throws(change('actions.Raw source.now', 'actions.Checked source.now'), /parse actions/)
  assert.throws(change('recursive.Checked', 'recursive.Layout'), /check recursive/)
  assert.throws(change(/^ +ensures computed.*\n/m, ''), /tokenize computed/)
  assert.throws(change('domain.All result', 'domain.All []'), /tokenize kinds/)
  assert.throws(change('spans.source source.now result ≡ source.now', 'source.now ≡ source.now'), /tokenize rebuild/)
  assert.throws(change('    ensures verified', '    requires { tsx ≡ true }\n    ensures verified'), /Conditional/)
  assert.throws(change('#[total]\npub fn parse(', 'pub fn parse('), /Missing total/)
})

test('parser method contracts use the original receiver and cannot borrow neighboring clauses', () => {
  const change = (pattern, replacement) => () => entryPoints(path =>
    readFileSync(path, 'utf8').replace(pattern, replacement))
  assert.throws(change("impl<'a> Parser<'a>", "impl<'a> Other<'a>"), /Parser implementation/)
  assert.throws(change('fn kind(&self)', 'fn kind(&mut self)'), /Changed parser method kind/)
  assert.throws(change('fn take(&mut self, kind: usize)', 'fn take(&mut self, kind: u8)'), /Changed parser method take/)
  assert.throws(change('fn leaf(&mut self)', 'fn leaf(&mut self)\n        requires { self.old.line ≡ true }'),
    /Conditional entry point leaf/)
  assert.throws(change('    #[total]\n    fn expect(', '    fn expect('), /Missing total entry point expect/)
  assert.throws(change('token_site.Node self.old self.new', 'token_site.Node self.new self.old'), /leaf decision/)
  assert.throws(change('token_site.Optional kind', 'terminal.Optional kind'), /take decision/)
  assert.throws(change('terminal.Optional kind', 'token_site.Optional kind'), /eat decision/)
  assert.throws(change('terminal.Finish self.old self.new', 'terminal.Finish self.old self.old'), /semi decision/)
  assert.throws(change('angles.Rescan self.old self.new', 'angles.Rescan self.new self.old'), /split_less decision/)
})

test('yield lookahead checks compiler operands, import followers and the no-in guard', () => {
  const parser = parserFunctions()
  const k = ts.SyntaxKind
  const { ordinary, afterImport } = yieldCases(parser)
  assert.deepEqual(afterImport, [k.OpenParenToken, k.LessThanToken, k.DotToken])
  for (const token of [k.InKeyword, k.AsteriskToken, k.AwaitKeyword, k.YieldKeyword,
    k.DeferKeyword, k.SlashEqualsToken, k.PrivateIdentifier, k.AtToken]) assert.ok(ordinary.includes(token))
  for (const token of [k.ImportKeyword, k.QuestionToken, k.DotDotDotToken, k.WithKeyword,
    k.EqualsToken, k.CloseBraceToken]) assert.ok(!ordinary.includes(token))
  const change = (name, a, b) => () => {
    const changed = ts.createSourceFile('yield.js',
      parser.get(name).getText().replace(a, b), ts.ScriptTarget.Latest, true)
    yieldCases(new Map(parser).set(name, changed.statements[0]))
  }
  assert.throws(change('parseYieldExpression', '!scanner2', 'scanner2'), /yield operand/)
  assert.throws(change('isBinaryOperator2', '&&', '||'), /binary expression start/)
  assert.throws(change('isIdentifier2', '> 118', '>= 118'), /identifier start/)
  assert.throws(change('nextTokenIsOpenParenOrLessThanOrDot', 'return true;', 'return false;'), /expression case/)
  assert.throws(change('isStartOfExpression', 'case 135', 'case 137'), /context override/)
})

test('exponentiation starts with an update expression in the active dialect', () => {
  const fn = parserFunctions().get('isUpdateExpression')
  const k = ts.SyntaxKind
  assert.deepEqual(updateCases(fn), {
    excluded: [k.PlusToken, k.MinusToken, k.TildeToken, k.ExclamationToken, k.DeleteKeyword,
      k.TypeOfKeyword, k.VoidKeyword, k.AwaitKeyword],
    jsx: k.LessThanToken
  })
  const change = (a, b) => () => updateCases(ts.createSourceFile('update.js',
    fn.getText().replace(a, b), ts.ScriptTarget.Latest, true).statements[0])
  assert.throws(change('!==', '==='), /language variant guard/)
  assert.throws(change('return true;', 'return false;'), /update fallback/)
  assert.throws(change('return false;', 'return true;'), /language variant guard/)
})

test('non-array types follow token splits, predicates and primitive references', () => {
  const fn = parserFunctions().get('parseNonArrayType')
  const cases = nonArrayCases(fn)
  const k = ts.SyntaxKind
  assert.equal(cases.size, 33)
  assert.equal(cases.has(k.Identifier), false)
  assert.deepEqual(cases.get(k.AsteriskEqualsToken), [k.JSDocAllType])
  assert.deepEqual(cases.get(k.QuestionQuestionToken), [k.JSDocUnknownType, k.JSDocNullableType])
  assert.deepEqual(cases.get(k.VoidKeyword), [k.VoidKeyword])
  assert.deepEqual(cases.get(k.NumberKeyword), [k.NumberKeyword, k.TypeReference])
  assert.deepEqual(cases.get(k.AssertsKeyword), [k.TypePredicate, k.TypeReference])
  assert.deepEqual(cases.get(k.ThisKeyword), [k.ThisType, k.TypePredicate])
  assert.deepEqual(cases.get(k.TypeOfKeyword), [k.ImportType, k.TypeQuery])
  assert.deepEqual(cases.get(k.MinusToken), [k.LiteralType])
  const source = fn.getText().replace('reScanQuestionToken()', 'scan()')
  const changed = ts.createSourceFile('types.js', source, ts.ScriptTarget.Latest, true)
  assert.throws(() => nonArrayCases(changed.statements[0]), /type rescan/)
})

test('non-array alternatives require the compiler guards, lookahead and child arguments', () => {
  const parser = parserFunctions()
  assert.equal(nonArraySyntax(parser).size, 33)
  function change(name, from, to) {
    const source = parser.get(name).getText().replace(from, to)
    assert.notEqual(source, parser.get(name).getText())
    const file = ts.createSourceFile('change.js', source, ts.ScriptTarget.Latest, true)
    assert.equal(file.parseDiagnostics.length, 0)
    return nonArraySyntax(new Map(parser).set(name, file.statements[0]))
  }
  const main = 'parseNonArrayType'
  for (const test of ['isStartOfTypeOfImportType', 'isStartOfMappedType', 'nextTokenIsIdentifierOrKeywordOnSameLine',
    'nextTokenIsNumericOrBigIntLiteral']) {
    assert.throws(() => change(main, test, 'nextTokenIsIdentifier'), /non-array/)
  }
  assert.throws(() => change(main, '!scanner2', 'scanner2'), /non-array/)
  assert.throws(() => change(main, 'parseThisTypePredicate(thisKeyword)', 'parseThisTypePredicate()'), /non-array/)
  assert.throws(() => change('parseKeywordAndNoDot', '===', '!=='), /parseKeywordAndNoDot/)
  assert.throws(() => change('parseOptionalToken', 'return parseTokenNode()', 'return nextToken()'), /parseOptionalToken/)
  assert.throws(() => change('parseTokenNode', 'factoryCreateToken(kind)', 'factoryCreateToken(token())'),
    /parseTokenNode/)
  assert.throws(() => change('isStartOfTypeOfImportType', 'nextToken();', ''), /isStartOfTypeOfImportType/)
  assert.throws(() => change('isStartOfMappedType', 'return nextToken()', 'return token()'), /isStartOfMappedType/)
  assert.throws(() => change('nextTokenIsIdentifierOrKeywordOnSameLine', '!scanner2', 'scanner2'), /SameLine/)
  assert.throws(() => change('parseJSDocFunctionType', 'tryParse', 'lookAhead'), /parseJSDocFunctionType/)
  assert.throws(() => change('parseAssertsTypePredicate', 'parseOptional', 'parseExpected'), /parseAssertsTypePredicate/)
})

test('template type substitutions use untagged rescans and repeat only on a middle fragment', () => {
  const parser = parserFunctions()
  assert.deepEqual(templateProduction(parser), {
    head: 16, middle: 17, tail: 18, brace: 20, tagged: false, expected: 1005, root: 204, span: 205
  })
  for (const [name, before, after] of [
    ['parseTemplateType', 'false', 'true'],
    ['parseTemplateTypeSpans', '17', '18'],
    ['parseTemplateTypeSpans', 'list.push(node)', 'list.unshift(node)'],
    ['parseTemplateTypeSpan', 'parseType()', 'parseUnionTypeOrHigher()'],
    ['parseTemplateTypeSpan', 'false', 'true'],
    ['parseTemplateHead', '26656', '0'],
    ['parseLiteralOfTemplateSpan', '20', '19'],
    ['parseLiteralOfTemplateSpan', 'Diagnostics._0_expected', 'Diagnostics.Type_expected'],
    ['reScanTemplateToken', 'currentToken = ', ''],
    ['parseTemplateMiddleOrTemplateTail', '18', '16']
  ]) {
    const original = parser.get(name).getText()
    const source = original.replace(before, after)
    assert.notEqual(source, original)
    const file = ts.createSourceFile('change.js', source, ts.ScriptTarget.Latest, true)
    assert.equal(file.parseDiagnostics.length, 0)
    assert.throws(() => templateProduction(new Map(parser).set(name, file.statements[0])), new RegExp(name))
  }
})

test('tuple lists preserve labeled syntax, rest and optional element positions', () => {
  const parser = parserFunctions()
  assert.deepEqual(tupleProduction(parser), {
    open: 23, close: 24, dots: 26, colon: 59, question: 58, identifier: 80, tokens: [1, 24],
    diagnostic: 1110, root: 190, named: 203, rest: 192, nullable: 315, optional: 191
  })
  function change(name, from, to) {
    const source = parser.get(name).getText().replace(from, to)
    assert.notEqual(source, parser.get(name).getText())
    const file = ts.createSourceFile('change.js', source, ts.ScriptTarget.Latest, true)
    assert.equal(file.parseDiagnostics.length, 0)
    return tupleProduction(new Map(parser).set(name, file.statements[0]))
  }
  assert.throws(() => change('parseTupleType', '21 /* TupleElementTypes */', '20'), /parseTupleType/)
  assert.throws(() => change('isTupleElementName', 'nextToken()', 'token()'), /isTupleElementName/)
  assert.throws(() => change('isNextTokenColonOrQuestionColon', '58', '61'), /isNextTokenColonOrQuestionColon/)
  assert.throws(() => change('parseIdentifierName', 'tokenIsIdentifierOrKeyword(token())', 'isIdentifier2()'),
    /parseIdentifierName/)
  const member = 'parseTupleElementNameOrTupleElementType'
  assert.throws(() => change(member, 'questionToken, type', 'type, questionToken'), /parseTupleElementName/)
  const value = 'parseTupleElementType'
  assert.throws(() => change(value, 'createRestTypeNode', 'createArrayTypeNode'), /parseTupleElementType/)
  assert.throws(() => change(value, 'type.type.pos', 'type.end'), /parseTupleElementType/)
  assert.throws(() => change(value, 'createOptionalTypeNode(type.type)', 'createOptionalTypeNode(type)'),
    /parseTupleElementType/)
})

test('atomic types distinguish literal and prefix children and the six question stops', () => {
  const parser = parserFunctions()
  const atoms = atomicTypes(parser)
  assert.deepEqual(atoms.keyword, [133, 136, 146, 150, 151, 154, 155, 157, 159, 163])
  assert.deepEqual(atoms.literal, [9, 10, 11, 15, 97, 106, 112])
  assert.deepEqual(atoms.star, [42, 67])
  assert.deepEqual(atoms.question, [58, 61])
  assert.deepEqual(atoms.stop, [28, 20, 22, 32, 64, 52])
  assert.deepEqual(atoms.assertion, {
    subjectNode: 198, predicateNode: 183, privateError: 18016, reservedError: 1359, nameError: 1003
  })
  function change(name, from, to) {
    const source = parser.get(name).getText().replace(from, to)
    assert.notEqual(source, parser.get(name).getText())
    const file = ts.createSourceFile('change.js', source, ts.ScriptTarget.Latest, true)
    assert.equal(file.parseDiagnostics.length, 0)
    return atomicTypes(new Map(parser).set(name, file.statements[0]))
  }
  assert.throws(() => change('parseJSDocUnknownOrNullableType', '28', '23'), /parseJSDocUnknownOrNullableType/)
  assert.throws(() => change('parseJSDocNonNullableType', 'parseNonArrayType', 'parseType'), /parseJSDocNonNullableType/)
  assert.throws(() => change('parseParenthesizedType', '22', '24'), /parseParenthesizedType/)
  assert.throws(() => change('parseLiteralTypeNode', '41', '40'), /parseLiteralTypeNode/)
  assert.throws(() => change('inYieldContext', '16384', '65536'), /inYieldContext/)
  assert.throws(() => change('parseIdentifier', 'isIdentifier2()', 'isBindingIdentifier()'), /parseIdentifier/)
  assert.throws(() => change('createIdentifier', 'isReservedWord ?', '!isReservedWord ?'), /createIdentifier/)
})

test('primary tokens follow rescans, guarded branches and fallthrough', () => {
  const fn = parserFunctions().get('parsePrimaryExpression')
  const cases = primaryCases(fn)
  const k = ts.SyntaxKind
  assert.equal(cases.size, 21)
  assert.equal(cases.has(k.ImportKeyword), false)
  for (const token of [k.SlashToken, k.SlashEqualsToken]) {
    assert.deepEqual(cases.get(token), [k.RegularExpressionLiteral])
  }
  for (const token of [k.NoSubstitutionTemplateLiteral, k.BigIntLiteral, k.ThisKeyword, k.PrivateIdentifier]) {
    assert.deepEqual(cases.get(token), [token])
  }
  assert.deepEqual(cases.get(k.TemplateHead), [k.TemplateExpression])
  assert.deepEqual(cases.get(k.AtToken), [k.ClassExpression])
  assert.deepEqual(cases.get(k.AsyncKeyword), [k.Identifier, k.FunctionExpression])
  assert.deepEqual(cases.get(k.NewKeyword), [k.NewExpression, k.MetaProperty])
  const source = fn.getText().replace('reScanSlashToken()', 'scan()')
  const changed = ts.createSourceFile('primary.js', source, ts.ScriptTarget.Latest, true)
  assert.throws(() => primaryCases(changed.statements[0]), /primary guard/)
})

test('compiler list stops include EOF, fallthrough, inverted tests and lookahead', () => {
  const parser = parserFunctions()
  const cases = listCases(parser)
  const k = ts.SyntaxKind
  assert.equal(cases.size, 26)
  assert.deepEqual(cases.get('SourceElements'), { id: 0, tokens: [k.EndOfFileToken] })
  assert.deepEqual(cases.get('SwitchClauses'), {
    id: 2, tokens: [k.EndOfFileToken, k.CloseBraceToken], starts: [k.CaseKeyword, k.DefaultKeyword]
  })
  assert.deepEqual(cases.get('SwitchClauseStatements').tokens, [1, 20, 84, 90])
  assert.deepEqual(cases.get('TupleElementTypes').tokens, cases.get('ArrayBindingElements').tokens)
  assert.deepEqual(cases.get('VariableDeclarations'), {
    id: 8, tokens: [1, 20, 27, 39, 103, 165], line: true,
    binding: {
      patterns: [19, 23, 81], of: 165, close: 22,
      declaration: {
        heads: [115, 121, 87, 160, 135], await: 135, using: 160, patterns: [23, 19], bang: 54,
        private: 81, keyword: [83, 166], codes: [18029, 1389, 1134]
      }
    }
  })
  assert.deepEqual(cases.get('JsxChildren'), { id: 14, tokens: [1], pair: [30, 44] })
  assert.deepEqual(cases.get('TypeArguments'), { id: 20, tokens: [1], except: k.CommaToken })
  const replace = (key, before, after) => {
    const source = parser.get(key).getText().replace(before, after)
    assert.notEqual(source, parser.get(key).getText())
    const fn = ts.createSourceFile('changed.js', source, ts.ScriptTarget.Latest, true).statements[0]
    return new Map(parser).set(key, fn)
  }
  const changed = replace('isListTerminator', ' || token() === 90 /* DefaultKeyword */', '')
  assert.deepEqual(listCases(changed).get('SwitchClauseStatements').tokens, [1, 20, 84])
  assert.throws(() => listCases(replace('isListTerminator', '!== 28', '=== 28')), /list token comparison/)
  assert.throws(() => listCases(replace('canParseSemicolon', 'hasPrecedingLineBreak', 'unknown')), /line break/)
  assert.throws(() => listCases(replace('isListElement2', 'case 26 /* Count */', 'case 27 /* Count */')), /Incomplete parsing contexts/)
})

test('optional annotation and initializer require the exact compiler child calls', () => {
  const parser = parserFunctions()
  function change(name, from, to) {
    const source = parser.get(name).getText().replace(from, to)
    const file = ts.createSourceFile('changed.js', source, ts.ScriptTarget.Latest, true)
    assert.equal(file.parseDiagnostics.length, 0)
    return optionalProductions(new Map(parser).set(name, file.statements[0]))
  }
  const ty = 'parseTypeAnnotation'
  const init = 'parseInitializer'
  assert.deepEqual(optionalProductions(parser), { colon: 59, equals: 64 })
  assert.equal(change(ty, '59', '60').colon, 60)
  assert.equal(change(init, '64', '65').equals, 65)
  assert.throws(() => change(ty, 'parseOptional', 'parseExpected'), /optional production/)
  assert.throws(() => change(ty, 'parseType()', 'parseType(false)'), /optional production/)
  assert.throws(() => change(init, 'true', 'false'), /optional production/)
  assert.throws(() => change(init, 'void 0', 'parseType()'), /optional production/)
})

test('compiler list item guards distinguish binding, contextual and property names', () => {
  const parser = parserFunctions()
  assert.deepEqual(listItemGuards(parser), {
    identifier: 80, literal: [11, 9, 10],
    EnumMembers: [23], ObjectBindingElements: [23, 26], ObjectLiteralMembers: [23, 42, 26, 25],
    ArrayBindingElements: [28, 26], TypeParameters: [103, 87], HeritageClauses: [96, 119],
    ImportAttributes: [11], JsxAttributes: [19]
  })
  function change(name, from, to) {
    const source = parser.get(name).getText().replace(from, to)
    assert.notEqual(source, parser.get(name).getText())
    const file = ts.createSourceFile('guard.js', source, ts.ScriptTarget.Latest, true)
    return listItemGuards(new Map(parser).set(name, file.statements[0]))
  }
  assert.deepEqual(change('isLiteralPropertyName', '=== 10', '=== 15').literal, [11, 9, 15])
  assert.deepEqual(change('isHeritageClause2', '=== 119', '=== 120').HeritageClauses, [96, 120])
  const element = 'isListElement2'
  assert.deepEqual(change(element, 'case 25 /* DotToken */:', '').ObjectLiteralMembers, [23, 42, 26])
  assert.throws(() => change(element, '|| isBindingIdentifierOrPrivateIdentifierOrPattern()',
    '|| isIdentifier2()'), /ArrayBindingElements/)
  assert.throws(() => change(element, '|| isIdentifier2()', '|| isBindingIdentifier()'), /TypeParameters/)
  assert.throws(() => change(element, 'return isLiteralPropertyName();', 'return true;'), /object literal default/)
  assert.throws(() => change('isImportAttributeName2', 'tokenIsIdentifierOrKeyword', 'unknown'), /identifier test/)
})

test('type arguments distinguish rescan and line guards and share tuple item lookahead', () => {
  const parser = parserFunctions()
  assert.deepEqual(typeArguments(parser), { open: 30, close: 32, shift: 48, comma: 28,
    callers: { reference: 184, query: 187, imported: 206, typeOf: 114, fromImport: 102, dot: 25 } })
  function change(name, from, to) {
    const source = parser.get(name).getText().replace(from, to)
    assert.notEqual(source, parser.get(name).getText())
    const file = ts.createSourceFile('arguments.js', source, ts.ScriptTarget.Latest, true)
    return typeArguments(new Map(parser).set(name, file.statements[0]))
  }
  assert.throws(() => change('tryParseTypeArguments', 'token()', 'reScanLessThanToken()'), /tryParseTypeArguments/)
  assert.throws(() => change('parseTypeArgumentsOfTypeReference', '!scanner2', 'scanner2'), /TypeArgumentsOfTypeReference/)
  assert.throws(() => change('parseTypeArgumentsOfTypeReference', 'parseType,', 'parseTypeParameter,'), /TypeArgumentsOfTypeReference/)
  assert.throws(() => change('reScanLessThanToken', 'currentToken = ', ''), /reScanLessThanToken/)
  assert.throws(() => change('isListElement2', '|| isStartOfType();', '|| isStartOfType(true);'), /TypeArguments item/)
  assert.throws(() => change('parseTypeQuery', '!scanner2', 'scanner2'), /parseTypeQuery/)
  assert.throws(() => change('parseTypeQuery', 'tryParseTypeArguments()', 'parseTypeArgumentsOfTypeReference()'), /parseTypeQuery/)
  assert.throws(() => change('parseTypeReference', 'parseTypeArgumentsOfTypeReference()', 'tryParseTypeArguments()'), /parseTypeReference/)
  assert.throws(() => change('parseImportType', 'parseTypeArgumentsOfTypeReference()', 'tryParseTypeArguments()'), /parseImportType/)
  assert.throws(() => change('parseEntityName', 'break;', 'continue;'), /parseEntityName/)
  const scan = ts.createScanner.toString().replace(/(function reScanLessThanToken\(\)[^}]*tokenStart \+ )1/, (_, prefix) => prefix + '2')
  assert.throws(() => typeArguments(parser, scan), /angle rescan/)
})

test('type starts include numeric lookahead and the additional parenthesized starts', () => {
  const parser = parserFunctions()
  const { ordinary, parameter, numeric, minus, paren } = typeStarts(parser)
  assert.deepEqual(ordinary, [9, 10, 11, 15, 16, 19, 23, 26, 30, 42, 51, 52, 54, 58, 97, 100, 102,
    105, 106, 110, 112, 114, 116, 131, 133, 136, 140, 146, 148, 150, 151, 154, 155, 157, 158, 159, 163])
  assert.deepEqual(parameter, [22, 26, 60, 87, 90, 95, 103, 123, 124, 125, 126, 128, 129, 134, 138, 147, 148, 164])
  assert.deepEqual([numeric, minus, paren], [[9, 10], 41, 21])
  function change(name, from, to) {
    const source = parser.get(name).getText().replace(from, to)
    assert.notEqual(source, parser.get(name).getText())
    const file = ts.createSourceFile('starts.js', source, ts.ScriptTarget.Latest, true)
    return typeStarts(new Map(parser).set(name, file.statements[0]))
  }
  assert.ok(change('isStartOfType', 'case 19 ', 'case 18 ').ordinary.includes(18))
  assert.throws(() => change('isStartOfType', 'return !inStartOfParameter;', 'return true;'), /type start case/)
  assert.throws(() => change('isStartOfParenthesizedOrFunctionType', 'false', 'true'), /isStartOfParenthesized/)
  assert.throws(() => change('isStartOfParameter', '!isJSDocParameter', 'false'), /isStartOfParameter/)
  assert.throws(() => change('nextTokenIsNumericOrBigIntLiteral', '=== 10', '=== 11'), /nextTokenIsNumeric/)
})

test('type parameter lists pin the element callback, delimiters, defaults and expression fallback', () => {
  const parser = parserFunctions()
  assert.deepEqual(genericProduction(parser), {
    open: 30, close: 32, constraint: 96, fallback: 64, comma: 28, kind: 169, diagnostic: 1139
  })
  function change(name, from, to) {
    const source = parser.get(name).getText().replace(from, to)
    assert.notEqual(source, parser.get(name).getText())
    const file = ts.createSourceFile('generics.js', source, ts.ScriptTarget.Latest, true)
    return genericProduction(new Map(parser).set(name, file.statements[0]))
  }
  assert.throws(() => change('parseTypeParameters', 'parseTypeParameter,', 'parseType,'), /parseTypeParameters/)
  assert.throws(() => change('parseTypeParameters', '=== 30', '=== 32'), /parseTypeParameters/)
  assert.throws(() => change('parseBracketedList', 'parseExpected(close)', 'parseOptional(close)'), /parseBracketedList/)
  assert.throws(() => change('parseTypeParameter', 'isStartOfType() ||', 'isStartOfType() &&'), /parseTypeParameter/)
  assert.throws(() => change('parseTypeParameter', 'parseOptional(64', 'parseOptional(96'), /parseTypeParameter/)
  assert.throws(() => change('parseTypeParameter', 'node.expression = expression;', ''), /parseTypeParameter/)
  assert.throws(() => change('parseTypeParameter', 'name, constraint', 'constraint, name'), /parseTypeParameter/)
  assert.throws(() => change('parsingContextErrors', 'Type_parameter_declaration_expected', 'other'), /type parameter diagnostic/)
})

test('variable statements distinguish consumed, inserted and missing semicolons', () => {
  const parser = parserFunctions()
  assert.deepEqual(variableStatement(parser), {
    explicit: 27, implicit: [20, 1], kind: 244, diagnostic: 1005
  })
  function change(name, from, to) {
    const source = parser.get(name).getText().replace(from, to)
    assert.notEqual(source, parser.get(name).getText())
    const file = ts.createSourceFile('semicolon.js', source, ts.ScriptTarget.Latest, true)
    return variableStatement(new Map(parser).set(name, file.statements[0]))
  }
  assert.deepEqual(change('canParseSemicolon', '=== 20', '=== 21').implicit, [21, 1])
  assert.throws(() => change('token', 'currentToken', 'scanner2.scan()'), /token/)
  assert.throws(() => change('tryParseSemicolon', 'nextToken();', ''), /tryParseSemicolon/)
  assert.throws(() => change('parseSemicolon', 'parseExpected(27', 'parseExpected(28'), /parseSemicolon/)
  assert.throws(() => change('parseExpected', 'shouldAdvance = true', 'shouldAdvance = false'), /parameters/)
  assert.throws(() => change('parseExpected', 'Diagnostics._0_expected', 'other'), /parseExpected/)
  assert.throws(() => change('getExpectedCommaDiagnostic', '=== 6', '=== 8'), /getExpectedCommaDiagnostic/)
  assert.throws(() => change('parseVariableStatement', 'false', 'true'), /parseVariableStatement/)
  assert.throws(() => change('parseVariableStatement', 'parseSemicolon();', ''), /parseVariableStatement/)
  assert.throws(() => change('parseVariableStatement', 'node, pos', 'node, getNodePos()'), /parseVariableStatement/)
})

test('variable lists distinguish binding starts from contextual of lookahead', () => {
  const parser = parserFunctions()
  function change(name, from, to) {
    const original = parser.get(name).getText()
    const source = original.replace(from, to)
    assert.notEqual(source, original)
    const file = ts.createSourceFile('changed.js', source, ts.ScriptTarget.Latest, true)
    assert.equal(file.parseDiagnostics.length, 0)
    return listCases(new Map(parser).set(name, file.statements[0])).get('VariableDeclarations').binding
  }
  const start = 'isBindingIdentifierOrPrivateIdentifierOrPattern'
  const list = 'parseVariableDeclarationList'
  const follow = 'canFollowContextualOfKeyword'
  assert.deepEqual(change(start, '81', '82').patterns, [19, 23, 82])
  assert.equal(change(list, '165', '166').of, 166)
  assert.equal(change(follow, '22', '24').close, 24)
  assert.throws(() => change(start, 'isBindingIdentifier()', 'isIdentifier2()'), /variable binding/)
  assert.throws(() => change('isListElement2', start, 'isBindingIdentifier'), /variable list item/)
  assert.throws(() => change(follow, '&&', '||'), /contextual of follower/)
  assert.throws(() => change('nextTokenIsIdentifier', 'nextToken();', ''), /declaration lookahead/)
  assert.throws(() => change(list, 'lookAhead', 'tryParse'), /variable omission/)
  assert.throws(() => change(list, 'createMissingList', 'createNodeArray'), /variable list entry/)
  assert.throws(() => change(list, 'savedDisallowIn);', 'false);'), /variable list entry/)
  assert.throws(() => change(list, 'Debug.assert(isAwaitUsingDeclaration());', ''), /variable heads/)
  assert.throws(() => change('parseVariableDeclarationAllowExclamation', 'true', 'false'), /variable callback/)
  assert.equal(change('parseVariableDeclaration', '54', '55').declaration.bang, 55)
  assert.throws(() => change('parseVariableDeclaration', '!scanner2', 'scanner2'), /variable declaration/)
  assert.throws(() => change('parseIdentifierOrPattern', 'parseObjectBindingPattern', 'other'), /variable patterns/)
  assert.throws(() => change('parseInitializer', 'true', 'false'), /optional production parseInitializer/)
  assert.throws(() => change('parsingContextErrors', 'Variable_declaration_expected', 'other'), /variable list error/)
})

test('parser list calls preserve context, item, brackets and test order', () => {
  const parser = parserFunctions()
  const sites = listSites(parser)
  assert.equal(sites.length, 30)
  assert.equal(new Set(sites.map(s => s.context)).size, 23)
  assert.deepEqual(sites.filter(s => s.caller === 'parseTupleType'), [{
    context: 'TupleElementTypes', caller: 'parseTupleType', helper: 'parseBracketedList',
    callback: 'parseTupleElementNameOrTupleElementType', delimiters: '23/24'
  }])
  assert.deepEqual(sites.filter(s => s.delimiters === 'semicolon recovery').map(s => s.context),
    ['ObjectLiteralMembers', 'ImportAttributes'])
  assert.deepEqual(sites.filter(s => s.context === 'SwitchClauseStatements').map(s => s.caller),
    ['parseCaseClause', 'parseDefaultClause'])
  assert.deepEqual(sites.filter(s => s.context === 'ImportOrExportSpecifiers').map(s => s.callback),
    ['parseImportSpecifier', 'parseExportSpecifier'])
  const change = (key, before, after) => {
    const source = parser.get(key).getText().replace(before, after)
    assert.notEqual(source, parser.get(key).getText())
    const fn = ts.createSourceFile('changed.js', source, ts.ScriptTarget.Latest, true).statements[0]
    return new Map(parser).set(key, fn)
  }
  assert.throws(() => listSites(change('parseList', '!isListTerminator(kind)', 'true')), /stop before item/)
  assert.throws(() => listSites(change('parseDelimitedList', 'while (true)', 'while (!isListTerminator(kind))')),
    /item before stop/)
  assert.throws(() => listSites(change('parseDelimitedList', 'parseOptional(28', 'parseOptional(27')),
    /comma before stop/)
  assert.throws(() => listCases(change('parseListElement', 'parseElement();', 'parseElement(true);')), /list callback/)
  assert.throws(() => listCases(change('parseOptional', 'nextToken();', '')), /list delimiter/)
  assert.throws(() => listCases(change('parseDelimitedList', 'parseExpected(28', 'parseExpected(27')), /delimited item/)
  assert.throws(() => listCases(change('parseDelimitedList', 'list.push(result);', '')), /delimited item/)
  assert.throws(() => listSites(change('parseTupleType', '21 /* TupleElementTypes */', '99')), /Unknown list context/)
  assert.throws(() => listSites(change('parseBracketedList', 'kind, parseElement);', 'kind, other);')),
    /forwarding call/)
})

test('all list call sites link to a mapped production and to their specific stop proof', () => {
  const sites = listSites(parserFunctions())
  const rows = listInventory(sites)
  assert.equal(rows.length, 30)
  assert.equal(rows.find(row => row.context === 'SwitchClauseStatements').proof, 'statements')
  assert.deepEqual(rows.find(row => row.context === 'JSDocParameters').productions, ['parse_jsdoc_function'])
  const proofs = readFileSync('specs/ListAgreement.antt', 'utf8')
  assert.throws(() => listInventory(sites, proofs.replace('pub generics :', 'generics :')),
    /Missing stop proof for TypeParameters/)
  assert.throws(() => listInventory(sites.filter(site => site.context !== 'JsxAttributes')),
    /Unreferenced stop proofs for JsxAttributes/)
  assert.throws(() => listInventory([{ ...sites[0], caller: 'parseList' }]), /Unlinked list caller/)
  assert.throws(() => listInventory(sites, proofs.replace('ts.StopTypeMembers', 'ts.StopClassMembers')),
    /Duplicate stop proof for ClassMembers/)
})

test('statement dispatch follows compiler cases, arguments and fallthrough', () => {
  const fn = parserFunctions().get('parseStatement')
  const cases = statementCases(fn)
  const k = ts.SyntaxKind
  assert.equal(cases.size, 41)
  assert.deepEqual(cases.get(k.BreakKeyword), [k.BreakStatement])
  assert.deepEqual(cases.get(k.ContinueKeyword), [k.ContinueStatement])
  assert.deepEqual(cases.get(k.ForKeyword), [k.ForStatement, k.ForInStatement, k.ForOfStatement])
  assert.deepEqual(cases.get(k.TryKeyword), [k.TryStatement])
  for (const token of [k.CatchKeyword, k.FinallyKeyword, k.AsyncKeyword, k.ConstKeyword]) {
    assert.deepEqual(cases.get(token), [])
  }
  assert.ok(!cases.has(k.Identifier))
  const actions = statementActions(fn)
  const guarded = [...actions].filter(([, a]) => a.guard)
  assert.equal(guarded.length, 21)
  assert.deepEqual(guarded.filter(([, a]) => a.name === 'parseVariableStatement').map(([k, a]) => [k, a.guard]),
    [[121, 'isLetDeclaration'], [135, 'isAwaitUsingDeclaration'], [160, 'isUsingDeclaration']])
  assert.deepEqual(guarded.filter(([, a]) => a.guard === 'isStartOfDeclaration').map(([k]) => k),
    [134, 120, 156, 144, 145, 138, 87, 94, 95, 102, 123, 124, 125, 128, 129, 126, 148, 162])
  assert.equal(actions.get(k.VarKeyword).name, 'parseVariableStatement')
  assert.equal(actions.get(k.AtToken).guard, null)
  assert.equal(actions.get(k.AtToken).name, 'parseDeclaration')
  assert.deepEqual([...actions].filter(([, a]) => a.recovery).map(([k]) => k), [85, 98])
  function mutate(from, to) {
    const file = ts.createSourceFile('change.js', fn.getText().replace(from, to), ts.ScriptTarget.Latest, true)
    assert.equal(file.parseDiagnostics.length, 0)
    return statementActions(file.statements[0])
  }
  assert.throws(() => mutate('isLetDeclaration()', 'isStartOfDeclaration()'), /Unexpected statement guard/)
  assert.throws(() => mutate('break;', ''), /Expected statement guard and break/)
  assert.throws(() => mutate('parseExpressionOrLabeledStatement()', 'parseDeclaration()'), /Unexpected statement dispatch/)
  const truncated = fn.getText().replace(/case 85 [^:]+:/, '')
  const changed = ts.createSourceFile('truncated.js', truncated, ts.ScriptTarget.Latest, true)
  assert.throws(() => statementCases(changed.statements[0]), /Incomplete statement switch/)
})

test('invalid declaration names use the compiler diagnostic and blank-token tables', () => {
  const parser = parserFunctions()
  assert.deepEqual(invalidNames(parser), [
    { head: 120, blank: 19, invalid: 2427, missing: 1438 },
    { head: 144, blank: 19, invalid: 2819, missing: 1437 },
    { head: 145, blank: 19, invalid: 2819, missing: 1437 },
    { head: 156, blank: 64, invalid: 2457, missing: 1439 }
  ])
  function change(name, from, to) {
    const source = parser.get(name).getText().replace(from, to)
    const file = ts.createSourceFile('change.js', source, ts.ScriptTarget.Latest, true)
    assert.equal(file.parseDiagnostics.length, 0)
    return invalidNames(new Map(parser).set(name, file.statements[0]))
  }
  const caller = 'parseErrorForMissingSemicolonAfter'
  assert.throws(() => change('parseErrorForInvalidName', '===', '!=='), /invalid name diagnostic/)
  assert.throws(() => change(caller, 'case "module":', ''), /Incomplete invalid name switch/)
  assert.throws(() => change(caller, 'case "type":', 'case "interface":'), /Invalid declaration label/)
  assert.throws(() => change(caller, 'Interface_name_cannot_be_0', 'UnknownDiagnostic'), /Unknown name diagnostic/)
})

test('JSDoc scans skip at most one standalone leading star at any positive depth', () => {
  const parser = parserFunctions()
  const { token, line, skipped } = docScan(parser)
  assert.deepEqual([token, line, skipped], [42, 1, 32768])
  function scan(text, levels) {
    const s = ts.createScanner(ts.ScriptTarget.Latest, true, ts.LanguageVariant.Standard, text)
    for (const enter of levels) s.setSkipJsDocLeadingAsterisks(enter)
    const result = s.scan()
    return [result, s.getTokenFullStart(), s.getTokenStart(), s.getTokenEnd(), s.getTokenFlags() & (line | skipped)]
  }
  for (const levels of [[true], [true, true], [true, true, false]]) {
    assert.deepEqual(scan(' * T', levels), [42, 0, 1, 2, 0])
    assert.deepEqual(scan('\n * T', levels), [80, 0, 4, 5, line | skipped])
    assert.deepEqual(scan('/*\n*/ * T', levels), [80, 0, 8, 9, line | skipped])
    assert.deepEqual(scan('\n*\n* T', levels), [42, 0, 3, 4, line | skipped])
    assert.deepEqual(scan('\n*', levels), [1, 0, 2, 2, line | skipped])
    for (const [op, k] of [['*=', 67], ['**', 43], ['**=', 68]]) {
      assert.deepEqual(scan('\n' + op, levels), [k, 0, 1, 1 + op.length, line])
    }
  }
  assert.deepEqual(scan('\n* T', [true, false]), [42, 0, 1, 2, line])
  const change = (a, b) => () => docScan(parser, ts.createScanner.toString().replace(a, b))
  assert.throws(change('skip ? 1 : -1', 'skip ? 1 : 0'), /JSDoc scan depth/)
  assert.throws(change('skipJsDocLeadingAsterisks &&', 'skipJsDocLeadingAsterisks ||'), /JSDoc leading star/)
  assert.throws(change('tokenFlags |= 32768', 'tokenFlags |= 1'), /JSDoc leading star/)
  const name = 'parseJSDocType'
  const source = parser.get(name).getText().replace('setSkipJsDocLeadingAsterisks(true)', 'nextToken()')
  const file = ts.createSourceFile('case.js', source, ts.ScriptTarget.Latest, true)
  assert.throws(() => docScan(new Map(parser).set(name, file.statements[0])), /JSDoc type scan scope/)
})

test('callable constituents use the innermost active separator and the full signature start', () => {
  const parser = parserFunctions()
  const rule = callableGuard(parser)
  assert.deepEqual(rule, { angle: 30, paren: 21, abstract: 128, construct: 105,
    union: { fn: 1385, ctor: 1386 }, intersection: { fn: 1387, ctor: 1388 } })
  for (const prefix of ['|', '&', 'A |', 'A &', 'A | &']) {
    const row = prefix.endsWith('&') ? rule.intersection : rule.union
    for (const head of ['()', '<T>(t: T)', 'new ()', 'abstract new ()']) {
      const start = 'type T = ' + prefix
      const code = head.includes('new') ? row.ctor : row.fn
      for (const tail of [' => T', ' =>']) {
        const source = start + ' /*trivia*/ ' + head + tail
        const file = ts.createSourceFile('case.ts', source, ts.ScriptTarget.Latest)
        const errors = [...file.parseDiagnostics].sort((a, b) => a.start - b.start)
        assert.deepEqual([errors[0].code, errors[0].start], [code, start.length], source)
      }
    }
  }
  function change(name, from, to) {
    const source = parser.get(name).getText().replace(from, to)
    const file = ts.createSourceFile('change.js', source, ts.ScriptTarget.Latest, true)
    assert.equal(file.parseDiagnostics.length, 0)
    return callableGuard(new Map(parser).set(name, file.statements[0]))
  }
  const reject = 'parseFunctionOrConstructorTypeToError'
  assert.throws(() => change(reject, 'isInUnionType ?', '!isInUnionType ?'), /callable diagnostic/)
  assert.throws(() => change(reject, 'isFunctionTypeNode', 'isConstructorTypeNode'), /callable diagnostic/)
  assert.throws(() => change(reject, 'Function_type_notation', 'Unknown'), /Unknown callable diagnostic/)
  assert.throws(() => change('isStartOfFunctionTypeOrConstructorType', '&&', '||'), /callable start/)
  assert.throws(() => change('nextTokenIsNewKeyword', 'nextToken();', ''), /abstract constructor/)
  assert.throws(() => change('parseFunctionOrConstructorType', 'parseOptional', 'parseExpected'), /signature factory/)
  assert.throws(() => change('getNodePos', 'getTokenFullStart', 'getTokenStart'), /signature full start/)
  assert.throws(() => change('parseErrorAtRange', 'range.pos', 'range.end'), /signature range/)
})

test('type operands preserve prefix nesting, same-line postfix decisions and index field order', () => {
  const parser = parserFunctions()
  assert.deepEqual(typeOperators(parser), {
    prefix: [143, 158, 148], infer: 140, bang: 54, question: 58, open: 23, close: 24,
    operatorNode: 199, inferNode: 196, inferParam: 169, arrayNode: 189, indexNode: 200, bangNode: 316, questionNode: 315
  })
  function change(name, from, to) {
    const source = parser.get(name).getText().replace(from, to)
    assert.notEqual(source, parser.get(name).getText())
    const file = ts.createSourceFile('change.js', source, ts.ScriptTarget.Latest, true)
    assert.equal(file.parseDiagnostics.length, 0)
    return typeOperators(new Map(parser).set(name, file.statements[0]))
  }
  assert.throws(() => change('parseTypeOperatorOrHigher', '143', '140'), /parseTypeOperatorOrHigher/)
  assert.throws(() => change('parseTypeOperatorOrHigher', 'allowConditionalTypesAnd', 'disallowConditionalTypesAnd'),
    /parseTypeOperatorOrHigher/)
  assert.throws(() => change('parseTypeOperator', 'parseTypeOperatorOrHigher()', 'parseType()'), /parseTypeOperator/)
  assert.throws(() => change('parseIdentifier', 'isIdentifier2()', 'true'), /parseIdentifier/)
  assert.throws(() => change('parseInferType', 'parseTypeParameterOfInferType()', 'parseTypeParameter()'), /parseInferType/)
  assert.throws(() => change('parsePostfixTypeOrHigher', '!scanner2', 'scanner2'), /parsePostfixTypeOrHigher/)
  assert.throws(() => change('parsePostfixTypeOrHigher', 'type, indexType', 'indexType, type'), /parsePostfixTypeOrHigher/)
  assert.throws(() => change('parsePostfixTypeOrHigher', 'lookAhead(', 'tryParse('), /parsePostfixTypeOrHigher/)
  assert.throws(() => change('nextTokenIsStartOfType', 'nextToken();', ''), /nextTokenIsStartOfType/)
})

test('type operators use the compiler precedence, leading separator and ordered factory operands', () => {
  const parser = parserFunctions()
  assert.deepEqual(typeSeries(parser), { union: { op: 52, kind: 193 }, intersection: { op: 51, kind: 194 } })
  function change(from, to, name = 'parseUnionOrIntersectionType') {
    const source = parser.get(name).getText().replace(from, to)
    const file = ts.createSourceFile('change.js', source, ts.ScriptTarget.Latest, true)
    assert.equal(file.parseDiagnostics.length, 0)
    return typeSeries(new Map(parser).set(name, file.statements[0]))
  }
  const union = 'parseUnionTypeOrHigher'
  const intersection = 'parseIntersectionTypeOrHigher'
  assert.throws(() => change(intersection, 'parseTypeOperatorOrHigher', union), /operand or factory/)
  assert.throws(() => change('parseTypeOperatorOrHigher', union, intersection), /operand or factory/)
  assert.throws(() => change('52', '53', union), /type list loop/)
  assert.throws(() => change('|| hasLeadingOperator', ''), /type list loop/)
  assert.throws(() => change('hasLeadingOperator &&', ''), /type list loop/)
  assert.throws(() => change('types.push', 'types.unshift'), /type list loop/)
  assert.throws(() => change('while', 'if'), /type list loop/)
  assert.throws(() => change('nextToken();', '', 'parseOptional'), /optional operator/)
  assert.equal(change('51', '50', intersection).intersection.op, 50)
  assert.equal(change('createUnionTypeNode', 'createIntersectionTypeNode', union).union.kind, 194)
})

test('conditional types follow a same-line union and scope their three operands independently', () => {
  const parser = parserFunctions()
  const expected = { keyword: 96, question: 58, colon: 59, modes: [false, true, true] }
  assert.deepEqual(conditionalProduction(parser), expected)
  function change(from, to, name = 'parseType') {
    const source = parser.get(name).getText().replace(from, to)
    const file = ts.createSourceFile('change.js', source, ts.ScriptTarget.Latest, true)
    assert.equal(file.parseDiagnostics.length, 0)
    return conditionalProduction(new Map(parser).set(name, file.statements[0]))
  }
  assert.throws(() => change('!scanner2', 'scanner2'), /conditional type production/)
  assert.throws(() => change('!inDisallow', 'inDisallow'), /conditional type production/)
  assert.throws(() => change('parseOptional(', 'parseExpected('), /conditional type production/)
  assert.throws(() => change('trueType, falseType', 'falseType, trueType'), /conditional type production/)
  assert.throws(() => change('doOutside', 'doInside', 'allowConditionalTypesAnd'), /allowConditionalTypesAnd/)
  assert.throws(() => change('~contextFlags', 'contextFlags', 'doInsideOfContext'), /doInsideOfContext/)
  assert.throws(() => change('|=', '&=', 'setContextFlag'), /flag update/)
  assert.deepEqual(change('96', '95'), { ...expected, keyword: 95 })
  assert.deepEqual(change('58', '59'), { ...expected, question: 59 })
  assert.deepEqual(change('59', '58'), { ...expected, colon: 58 })
  assert.deepEqual(change('disallowConditional', 'allowConditional').modes, [true, true, true])
  assert.deepEqual(change('= allowConditional', '= disallowConditional').modes, [false, false, true])
  assert.deepEqual(change('falseType = allow', 'falseType = disallow').modes, [false, true, false])
})

test('infer constraint lookahead preserves its enclosing conditional mode and rolls back on no result', () => {
  const parser = parserFunctions()
  assert.deepEqual(inferGuard(parser), { keyword: 96, question: 58 })
  function change(name, from, to) {
    const source = parser.get(name).getText().replace(from, to)
    const file = ts.createSourceFile('change.js', source, ts.ScriptTarget.Latest, true)
    assert.equal(file.parseDiagnostics.length, 0)
    return inferGuard(new Map(parser).set(name, file.statements[0]))
  }
  const trial = 'tryParseConstraintOfInferType'
  assert.throws(() => change(trial, '96', '95'), /infer constraint tokens/)
  assert.throws(() => change(trial, '58', '59'), /infer constraint tokens/)
  assert.throws(() => change(trial, '!==', '==='), /infer constraint guard/)
  assert.throws(() => change(trial, '||', '&&'), /infer constraint guard/)
  assert.throws(() => change(trial, 'disallowConditional', 'allowConditional'), /infer constraint guard/)
  assert.throws(() => change('disallowConditionalTypesAnd', 'doInside', 'doOutside'), /constraint context entry/)
  assert.throws(() => change('parseTypeParameterOfInferType', 'tryParse(', 'lookAhead('), /infer parameter/)
  assert.throws(() => change('speculationHelper', '!result', 'result'), /constraint rollback/)
})

test('compiler checks speculative parameter names after rest and handles this separately', () => {
  const parser = parserFunctions()
  assert.deepEqual(parameterGuard(parser), {
    identifier: 80, reserved: 118, patterns: [23, 19], receiver: 110, rest: 26, optional: 58
  })
  function change(name, from, to) {
    const source = parser.get(name).getText().replace(from, to)
    const file = ts.createSourceFile('change.js', source, ts.ScriptTarget.Latest, true)
    assert.equal(file.parseDiagnostics.length, 0)
    return parameterGuard(new Map(parser).set(name, file.statements[0]))
  }
  assert.throws(() => change('isParameterNameStart', '=== 23', '=== 24'), /parameter name start/)
  assert.throws(() => change('parsePossibleParenthesizedArrowFunctionExpression', 'false,', 'true,'),
    /speculative arrow/)
  assert.throws(() => change('parseParenthesizedArrowFunctionExpression', '!maybeParameters', 'maybeParameters'),
    /arrow parameter mode/)
  assert.throws(() => change('parseParametersWorker', 'allowAmbiguity ?', '!allowAmbiguity ?'), /parameter list mode/)
  assert.throws(() => change('parseParameterWorker', '= true', '= false'), /parameter mode default/)
  assert.throws(() => change('parseParameterWorker', '!allowAmbiguity', 'allowAmbiguity'), /parameter guard/)
  assert.throws(() => change('parseParameterWorker', 'parseOptionalToken(26', 'parseOptionalToken(23'), /parameter guard/)
  assert.throws(() => change('parseParameterForSpeculation', 'false', 'true'), /speculative parameter/)
})

test('declaration prediction follows the compiler loop, including continuations and line breaks', () => {
  const parser = parserFunctions()
  const { groups, tests } = declarationLookahead(parser)
  assert.deepEqual(Object.fromEntries(groups), {
    direct: [115, 121, 87, 100, 86, 94], using: [160], awaitUsing: [135], typed: [120, 156, 166],
    ambient: [144, 145], modifier: [128, 129, 134, 138, 123, 124, 125, 148],
    globals: [162], imports: [102], exports: [95], advance: [126]
  })
  assert.deepEqual(tests, {
    identifier: 80, reserved: 118, of: [64, 27, 59], declare: 138, type: 156,
    globals: [19, 80, 95], imports: [166, 11, 42, 19], skipType: 156, exports: [64, 42, 19, 90, 130, 60]
  })
  function change(name, from, to) {
    const source = parser.get(name).getText().replace(from, to)
    const file = ts.createSourceFile('change.js', source, ts.ScriptTarget.Latest, true)
    assert.equal(file.parseDiagnostics.length, 0)
    return declarationLookahead(new Map(parser).set(name, file.statements[0]))
  }
  assert.throws(() => change('isDeclaration2', 'continue;', 'return true;'), /Unknown declaration/)
  assert.throws(() => change('isDeclaration2', 'hasPrecedingLineBreak', 'sawBreak'), /Unknown declaration/)
  assert.throws(() => change('isUsingDeclaration', 'lookAhead', 'tryParse'), /Unexpected declaration/)
  assert.throws(() => change('isIdentifier2', 'inAwaitContext', 'inYieldContext'), /Unexpected declaration/)
  assert.equal(change('isDeclaration2', 'currentToken2 === 156', 'currentToken2 === 155').tests.skipType, 155)
})

test('the compiler declaration switch resolves fallthrough, imports and nested exports', () => {
  const fn = parserFunctions().get('parseDeclarationWorker')
  const cases = declarationCases(fn)
  const k = ts.SyntaxKind
  assert.equal(cases.size, 15)
  assert.equal([...cases.values()].flat().length, 18)
  for (const token of [k.VarKeyword, k.LetKeyword, k.ConstKeyword, k.UsingKeyword, k.AwaitKeyword]) {
    assert.deepEqual(cases.get(token), [k.VariableStatement])
  }
  assert.deepEqual(cases.get(k.ImportKeyword), [k.ImportDeclaration, k.ImportEqualsDeclaration])
  assert.deepEqual(cases.get(k.ExportKeyword), [k.ExportAssignment, k.NamespaceExportDeclaration, k.ExportDeclaration])
  const mutate = (before, after) => () => {
    const source = fn.getText().replace(before, after)
    const changed = ts.createSourceFile('worker.js', source, ts.ScriptTarget.Latest, true)
    assert.equal(changed.parseDiagnostics.length, 0)
    return declarationCases(changed.statements[0])
  }
  assert.throws(mutate(/case 115 [^:]+:/, ''), /Incomplete declaration dispatch/)
  assert.throws(mutate('case 115 ', 'case 121 '), /Duplicate or invalid/)
  assert.throws(mutate('parseExportAssignment', 'parseExportDeclaration'), /Unexpected export dispatch/)
  assert.throws(mutate('283 ', '284 '), /Expected missing declaration/)
})

test('statement children follow compiler visits and inherited declaration types', () => {
  const layouts = statementFields()
  assert.equal(layouts.size, 30)
  const fields = kind => layouts.get(ts.SyntaxKind[kind]).fields
  assert.deepEqual(fields('IfStatement'), [
    { key: 'expression', array: false, type: 'Expression', optional: false },
    { key: 'thenStatement', array: false, type: 'Statement', optional: false },
    { key: 'elseStatement', array: false, type: 'Statement', optional: true }
  ])
  const body = { key: 'statement', array: false, type: 'Statement', optional: false }
  assert.deepEqual(fields('DoStatement'), [body, fields('IfStatement')[0]])
  assert.deepEqual(fields('WhileStatement'), [fields('IfStatement')[0], body])
  assert.deepEqual(fields('Block'), [{ key: 'statements', array: true, type: 'Statement', optional: false }])
  assert.deepEqual(fields('EmptyStatement'), [])
  assert.deepEqual(fields('NamespaceExportDeclaration')[0],
    { key: 'modifiers', array: true, type: null, optional: null })
  assert.throws(() => statementFields((node, one) => ts.forEachChild(node, one, one)),
    /Unexpected cardinality/)
  assert.throws(() => statementFields(() => {}), /Missing visits/)
  assert.throws(() => statementFields((node, one) => one('absent')), /Unknown child/)
  assert.throws(() => statementFields((node, one, many) => {
    ts.forEachChild(node, one, many)
    ts.forEachChild(node, one, many)
  }), /Invalid child visit/)
})

test('JSDoc type layouts follow the visited children, including a leaf namepath', () => {
  const layouts = docFields()
  assert.deepEqual([...layouts.keys()], [313, 314, 315, 316, 317, 318, 319, 320])
  for (const k of [313, 314, 320]) assert.deepEqual(layouts.get(k).fields, [])
  for (const k of [315, 316, 317, 319]) {
    assert.deepEqual(layouts.get(k).fields, [{ key: 'type', array: false, optional: false, type: 'TypeNode' }])
  }
  assert.deepEqual(layouts.get(318).fields, [
    { key: 'parameters', array: true, optional: false, type: 'ParameterDeclaration' },
    { key: 'type', array: false, optional: true, type: 'TypeNode' }
  ])
  const file = ts.createSourceFile('doc.ts', 'type T = function(module:a, number)', ts.ScriptTarget.Latest, true)
  assert.deepEqual(file.parseDiagnostics, [])
  const fn = file.statements[0].type
  assert.equal(fn.kind, 318)
  assert.deepEqual(Array.from(fn.parameters, p => p.name), [undefined, undefined])
  const path = fn.parameters[0].type
  assert.equal(path.kind, 320)
  assert.equal(path.type, undefined)
  assert.equal(ts.isTypeNode(path), false)
  assert.equal(ts.forEachChild(path, () => true), undefined)
})

test('layout inventory covers ordinary nodes, JSX text and JSDoc types exactly once', () => {
  const kinds = [12]
  for (let kind = 167; kind <= 308; kind++) {
    if (![238, 283, 303].includes(kind)) kinds.push(kind)
  }
  for (let kind = 313; kind <= 320; kind++) kinds.push(kind)
  assert.equal(kinds.length, 148)
  checkLayouts(kinds)
  assert.throws(() => checkLayouts(kinds.slice(0, -1)), /Missing syntax layouts 320/)
  assert.throws(() => checkLayouts([12, ...kinds]), /duplicate syntax layout 12/)
  assert.throws(() => checkLayouts([...kinds, 283]), /Unexpected or duplicate syntax layout 283/)
})

test('members preserve the visitor order for signatures, classes and object properties', () => {
  const layouts = memberFields()
  assert.deepEqual([...layouts.keys()], [172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 241, 304, 305, 306])
  const keys = kind => layouts.get(kind).fields.map(f => f.key)
  const signature = ['typeParameters', 'parameters', 'type']
  const method = ['modifiers', 'name', ...signature, 'body']
  const property = ['modifiers', 'name', 'questionToken', 'exclamationToken']
  assert.deepEqual(keys(172), ['modifiers', 'name', 'questionToken', 'type', 'initializer'])
  assert.deepEqual(keys(173), [...property, 'type', 'initializer'])
  assert.deepEqual(keys(174), ['modifiers', 'name', 'questionToken', ...signature])
  assert.deepEqual(keys(175), ['modifiers', 'asteriskToken', ...property.slice(1), ...signature, 'body'])
  assert.deepEqual(keys(176), ['modifiers', 'body'])
  for (const kind of [177, 178, 179]) assert.deepEqual(keys(kind), method)
  for (const kind of [180, 181]) assert.deepEqual(keys(kind), signature)
  assert.deepEqual(keys(182), ['modifiers', ...signature])
  assert.deepEqual(keys(241), [])
  assert.deepEqual(keys(304), [...property, 'initializer'])
  assert.deepEqual(keys(305), [...property, 'equalsToken', 'objectAssignmentInitializer'])
  assert.deepEqual(keys(306), ['expression'])
  assert.throws(() => memberFields((node, one, many) => {
    if (ts.isMethodSignature(node)) one(node.modifiers)
    ts.forEachChild(node, one, many)
  }), /Unexpected cardinality of MethodSignature.modifiers/)
})

test('syntax trees justify field exceptions to the public declaration interfaces', () => {
  const layouts = memberFields()
  const check = (text, kind, key, present) => {
    const file = ts.createSourceFile('fields.ts', text, ts.ScriptTarget.Latest, true)
    assert.deepEqual(file.parseDiagnostics, [])
    const matches = []
    function visit(node) {
      if (node.kind === kind) matches.push(node)
      ts.forEachChild(node, visit)
    }
    visit(file)
    assert.equal(matches.length, 1)
    const field = layouts.get(kind).fields.find(f => f.key === key)
    assert.ok(field.optional || field.array)
    const value = matches[0][key]
    assert.equal(value !== undefined, present)
    if (present) {
      const children = []
      ts.forEachChild(matches[0], child => { children.push(child) })
      assert.ok(children.includes(field.array ? value[0] : value))
    }
  }
  check('interface T { [key: string] }', 182, 'type', false)
  check('class C { [key: string]: number }', 182, 'type', true)
  check('type T = { x: number = 1 }', 172, 'initializer', true)
  check('class C { public static {} }', 176, 'modifiers', true)
  for (const [kind, suffix] of [[304, ':1'], [305, '']]) {
    check('let o = { public x' + suffix + ' }', kind, 'modifiers', true)
    check('let o = { x?' + suffix + ' }', kind, 'questionToken', true)
    check('let o = { x!' + suffix + ' }', kind, 'exclamationToken', true)
  }
})

test('declaration children distinguish exported names from local import bindings', () => {
  const layouts = declarationChildren()
  assert.deepEqual([...layouts.keys()], [167, 233, 274, 275, 276, 277, 280, 281, 282, 284, 299, 301, 302, 307])
  const fields = kind => layouts.get(kind).fields.map(({ key, optional, type, array }) =>
    key + (optional ? '?' : '') + ' ' + type + (array ? '[]' : ''))
  assert.deepEqual(fields(167), ['left EntityName', 'right Identifier'])
  assert.deepEqual(fields(233), [])
  assert.deepEqual(fields(274), ['name? Identifier', 'namedBindings? NamedImportBindings'])
  assert.deepEqual(fields(275), ['name Identifier'])
  assert.deepEqual(fields(276), ['elements ImportSpecifier[]'])
  assert.deepEqual(fields(277), ['propertyName? ModuleExportName', 'name Identifier'])
  assert.deepEqual(fields(280), ['elements ExportSpecifier[]'])
  assert.deepEqual(fields(281), ['name ModuleExportName'])
  assert.deepEqual(fields(282), ['propertyName? ModuleExportName', 'name ModuleExportName'])
  assert.deepEqual(fields(284), ['expression Expression'])
  assert.deepEqual(fields(299), ['types ExpressionWithTypeArguments[]'])
  assert.deepEqual(fields(301), ['elements ImportAttribute[]'])
  assert.deepEqual(fields(302), ['name ImportAttributeName', 'value Expression'])
  assert.deepEqual(fields(307), ['name ' + bindingFields().get(209).fields[1].type, 'initializer? Expression'])
  assert.throws(() => declarationChildren((node, one, many) => {
    if (ts.isImportSpecifier(node)) one(node.name)
    ts.forEachChild(node, one, many)
  }), /Invalid child visit/)
})

test('file and control containers preserve compiler child order and cardinality', () => {
  const layouts = containerFields()
  assert.deepEqual([...layouts.keys()], [269, 270, 297, 298, 300, 308])
  const fields = kind => layouts.get(kind).fields.map(({ key, optional, type, array }) =>
    key + (optional ? '?' : '') + ' ' + type + (array ? '[]' : ''))
  assert.deepEqual(fields(269), ['statements Statement[]'])
  assert.deepEqual(fields(270), ['clauses CaseOrDefaultClause[]'])
  assert.deepEqual(fields(297), ['expression Expression', 'statements Statement[]'])
  assert.deepEqual(fields(298), ['statements Statement[]'])
  assert.deepEqual(fields(300), ['variableDeclaration? VariableDeclaration', 'block Block'])
  assert.deepEqual(fields(308), ['statements Statement[]', 'endOfFileToken Token<SyntaxKind.EndOfFileToken>'])
  assert.throws(() => containerFields((node, one, many) => {
    if (ts.isSourceFile(node)) return many(node.endOfFileToken)
    ts.forEachChild(node, one, many)
  }), /Unexpected cardinality of SourceFile.endOfFileToken/)
  assert.throws(() => containerFields((node, one, many) => {
    if (!ts.isCaseClause(node)) ts.forEachChild(node, one, many)
  }), /Missing visits for CaseClause/)
})

test('binding layouts use visitor order including rest before the renamed property', () => {
  const layouts = bindingFields()
  assert.deepEqual([...layouts.keys()], [168, 169, 170, 171, 207, 208, 209, 261, 262])
  const fields = kind => layouts.get(kind).fields.map(f => f.key + (f.optional ? '?' : '') + (f.array ? '[]' : ''))
  assert.deepEqual(fields(168), ['expression'])
  assert.deepEqual(fields(169), ['modifiers?[]', 'name', 'constraint?', 'default?', 'expression?'])
  assert.deepEqual(fields(170), ['modifiers?[]', 'dotDotDotToken?', 'name', 'questionToken?', 'type?', 'initializer?'])
  assert.deepEqual(fields(171), ['expression'])
  assert.deepEqual(fields(207), ['elements[]'])
  assert.deepEqual(fields(208), ['elements[]'])
  assert.equal(layouts.get(207).fields[0].type, 'BindingElement')
  assert.equal(layouts.get(208).fields[0].type, 'ArrayBindingElement')
  assert.deepEqual(fields(209), ['dotDotDotToken?', 'propertyName?', 'name', 'initializer?'])
  assert.equal(layouts.get(209).fields[1].type,
    'Identifier | StringLiteral | NoSubstitutionTemplateLiteral | NumericLiteral | ComputedPropertyName | PrivateIdentifier | BigIntLiteral')
  assert.deepEqual(fields(261), ['name', 'exclamationToken?', 'type?', 'initializer?'])
  assert.deepEqual(fields(262), ['declarations[]'])
  assert.throws(() => bindingFields(() => {}), /Missing visits/)
  assert.throws(() => bindingFields((node, one) => ts.forEachChild(node, one, one)), /Unexpected cardinality/)
})

test('JSX children and attribute values follow compiler traversal and declaration types', () => {
  const layouts = jsxFields()
  assert.deepEqual([...layouts.keys()], [12, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296])
  const fields = kind => layouts.get(kind).fields.map(f => f.key + (f.optional ? '?' : '') + (f.array ? '[]' : ''))
  for (const k of [12, 290, 291]) assert.deepEqual(fields(k), [])
  assert.deepEqual(fields(285), ['openingElement', 'children[]', 'closingElement'])
  for (const k of [286, 287]) assert.deepEqual(fields(k), ['tagName', 'typeArguments?[]', 'attributes'])
  assert.deepEqual(fields(288), ['tagName'])
  assert.deepEqual(fields(289), ['openingFragment', 'children[]', 'closingFragment'])
  assert.deepEqual(fields(292), ['name', 'initializer?'])
  assert.equal(layouts.get(292).fields[1].type,
    'StringLiteral | JsxExpression | JsxElement | JsxSelfClosingElement | JsxFragment')
  assert.deepEqual(fields(293), ['properties[]'])
  assert.deepEqual(fields(294), ['expression'])
  assert.deepEqual(fields(295), ['dotDotDotToken?', 'expression?'])
  assert.deepEqual(fields(296), ['namespace', 'name'])
  assert.throws(() => jsxFields(() => {}), /Missing visits/)
  assert.throws(() => jsxFields((node, one) => ts.forEachChild(node, one, one)), /Unexpected cardinality/)
})

test('type children follow every compiler type node from predicates to imports', () => {
  const layouts = typeFields()
  assert.deepEqual([...layouts.keys()], Array.from({ length: 24 }, (_, i) => 183 + i))
  assert.deepEqual(layouts.get(188), { name: 'TypeLiteral', fields: [
    { key: 'members', array: true, type: 'TypeElement', optional: false }
  ] })
  assert.deepEqual(layouts.get(198), { name: 'ThisType', fields: [] })
  assert.equal(layouts.get(185).fields[0].type, 'never')
  assert.equal(layouts.get(186).fields[0].type, 'Modifier')
  assert.equal(ts.isTypeNode({ kind: ts.SyntaxKind.NamedTupleMember }), true)
  const fields = kind => layouts.get(kind).fields.map(f => f.key + (f.optional ? '?' : '') + (f.array ? '[]' : ''))
  assert.deepEqual(fields(195), ['checkType', 'extendsType', 'trueType', 'falseType'])
  assert.deepEqual(fields(201), ['readonlyToken?', 'typeParameter', 'nameType?', 'questionToken?', 'type?', 'members?[]'])
  assert.deepEqual(fields(206), ['argument', 'attributes?', 'qualifier?', 'typeArguments?[]'])
  assert.throws(() => typeFields(() => {}), /Missing visits/)
  assert.throws(() => typeFields((node, one) => ts.forEachChild(node, one, one)), /Unexpected cardinality/)
})

test('expression children retain compiler order, type and optionality', () => {
  const layouts = expressionFields()
  assert.equal(layouts.size, 29)
  const fields = name => layouts.get(ts.SyntaxKind[name]).fields
    .map(({ key, type, optional, array }) => key + (optional ? '?' : '') + ':' + type + (array ? '[]' : ''))
  assert.deepEqual(fields('MetaProperty'), ['name:Identifier'])
  assert.deepEqual(fields('ParenthesizedExpression'), ['expression:Expression'])
  assert.deepEqual(fields('ArrayLiteralExpression'), ['elements:Expression[]'])
  assert.deepEqual(fields('ObjectLiteralExpression'), ['properties:ObjectLiteralElementLike[]'])
  assert.deepEqual(fields('SpreadElement'), ['expression:Expression'])
  assert.deepEqual(fields('TemplateExpression'), ['head:TemplateHead', 'templateSpans:TemplateSpan[]'])
  assert.deepEqual(fields('TemplateSpan'), ['expression:Expression', 'literal:TemplateMiddle | TemplateTail'])
  const left = 'expression:LeftHandSideExpression'
  const dot = 'questionDotToken?:QuestionDotToken'
  const types = 'typeArguments?:TypeNode[]'
  assert.deepEqual(fields('PropertyAccessExpression'), [left, dot, 'name:MemberName'])
  assert.deepEqual(fields('ElementAccessExpression'), [left, dot, 'argumentExpression:Expression'])
  assert.deepEqual(fields('NonNullExpression'), ['expression:Expression'])
  assert.deepEqual(fields('CallExpression'), [left, dot, types, 'arguments:Expression[]'])
  assert.deepEqual(fields('NewExpression'), [left, 'questionDotToken:never', types, 'arguments?:Expression[]'])
  assert.deepEqual(fields('TaggedTemplateExpression'), ['tag:LeftHandSideExpression', dot, types, 'template:TemplateLiteral'])
  assert.deepEqual(fields('ExpressionWithTypeArguments'), [left, types])
  for (const kind of ['DeleteExpression', 'TypeOfExpression', 'VoidExpression', 'AwaitExpression']) {
    assert.deepEqual(fields(kind), ['expression:UnaryExpression'])
  }
  assert.deepEqual(fields('PrefixUnaryExpression'), ['operand:UnaryExpression'])
  assert.deepEqual(fields('PostfixUnaryExpression'), ['operand:LeftHandSideExpression'])
  assert.deepEqual(fields('TypeAssertionExpression'), ['type:TypeNode', 'expression:UnaryExpression'])
  assert.deepEqual(fields('FunctionExpression'), [
    'modifiers?:Modifier[]', 'asteriskToken?:AsteriskToken', 'name?:Identifier',
    'typeParameters?:TypeParameterDeclaration[]', 'parameters:ParameterDeclaration[]',
    'type?:TypeNode', 'body:FunctionBody'
  ])
  assert.deepEqual(fields('ClassExpression'), [
    'modifiers?:ModifierLike[]', 'name?:Identifier', 'typeParameters?:TypeParameterDeclaration[]',
    'heritageClauses?:HeritageClause[]', 'members:ClassElement[]'
  ])
  assert.deepEqual(fields('ArrowFunction'), [
    'modifiers?:Modifier[]', 'typeParameters?:TypeParameterDeclaration[]', 'parameters:ParameterDeclaration[]',
    'type?:TypeNode', 'equalsGreaterThanToken:EqualsGreaterThanToken', 'body:ConciseBody'
  ])
  assert.deepEqual(fields('BinaryExpression'), ['left:Expression', 'operatorToken:BinaryOperatorToken', 'right:Expression'])
  for (const kind of ['AsExpression', 'SatisfiesExpression']) {
    assert.deepEqual(fields(kind), ['expression:Expression', 'type:TypeNode'])
  }
  assert.deepEqual(fields('ConditionalExpression'), [
    'condition:Expression', 'questionToken:QuestionToken', 'whenTrue:Expression', 'colonToken:ColonToken',
    'whenFalse:Expression'
  ])
  assert.deepEqual(fields('YieldExpression'), ['asteriskToken?:AsteriskToken', 'expression?:Expression'])
  assert.throws(() => expressionFields(() => {}), /Missing visits/)
  assert.throws(() => expressionFields((node, one) => one('absent')), /Unknown child/)
})

test('internal question dot visits distinguish constructors and tagged templates', () => {
  const root = ts.createSourceFile('dot.ts', 'new X<T>(); f?.<T>`text`; f`text`', ts.ScriptTarget.Latest)
  assert.deepEqual(root.parseDiagnostics, [])
  const [ctor, tagged, plain] = root.statements.map(stmt => stmt.expression)
  assert.equal(ctor.kind, ts.SyntaxKind.NewExpression)
  assert.equal(ctor.questionDotToken, undefined)
  assert.equal(tagged.kind, ts.SyntaxKind.TaggedTemplateExpression)
  assert.equal(tagged.questionDotToken.kind, ts.SyntaxKind.QuestionDotToken)
  assert.equal(plain.kind, ts.SyntaxKind.TaggedTemplateExpression)
  assert.equal(plain.questionDotToken, undefined)
})

test('the compiler graph keeps resolved calls, callbacks and recursive sites', () => {
  const graph = compilerGraph()
  const functions = parserFunctions()
  assert.equal(graph.size, 405)
  assert.equal(compilerRules(graph).length, 245)
  let count = 0
  let pairs = 0
  for (const [caller, sites] of graph) {
    const body = functions.get(caller).getText()
    let last = -1
    for (const { target, offset } of sites) {
      assert.ok(graph.has(target), target)
      assert.ok(offset > last && body.startsWith(target, offset), caller)
      last = offset
    }
    count += sites.length
    pairs += new Set(sites.map(s => s.target)).size
  }
  assert.equal(count, 2384)
  assert.equal(pairs, 1781)
  const variable = graph.get('parseVariableDeclarationList')
  assert.deepEqual(variable.filter(s => !s.direct).map(s => s.target), [
    'canFollowContextualOfKeyword', 'parseVariableDeclaration', 'parseVariableDeclarationAllowExclamation'
  ])
  assert.ok(variable.some(s => s.direct && s.target === 'parseDelimitedList'))
  const recursive = graph.get('parseType').filter(s => s.target === 'parseType')
  assert.deepEqual(recursive.map(s => s.direct), [false, false, false, false])
  assert.ok(!graph.has('parseJsonText2'))
})

test('the compiler inventory follows callbacks and source file reparsing', () => {
  const rules = compilerRules()
  assert.equal(rules.length, 245)
  assert.deepEqual(rules, [...new Set(rules)].sort())
  for (const name of ['parseStatement', 'parseTypeOperatorOrHigher', 'parseJSDocFunctionType',
    'tryReparseOptionalChain', 'reparseTopLevelAwait']) {
    assert.ok(rules.includes(name), name)
  }
  for (const name of ['parseIsolatedEntityName2', 'parseJsonText2', 'parseTokenNodeJSDoc']) {
    assert.ok(!rules.includes(name), name)
  }
})

test('terminal projections require the matching methods, compiler helpers and lookahead clauses', () => {
  const graph = compilerGraph()
  const helpers = terminalInventory(graph)
  assert.equal(helpers.size, 55)
  assert.equal(helpers.get('parseOptionalToken')[0], 'Parser.take')
  const change = (pattern, replacement) => () => terminalInventory(graph, path =>
    readFileSync(path, 'utf8').replace(pattern, replacement))
  assert.throws(change('pub mod TerminalEvidence', ''), /Missing terminal evidence/)
  assert.throws(change('pub reScanLessThanToken :', ''), /Missing terminal proof reScanLessThanToken/)
  assert.throws(change('Parser.take', 'Parser.eat'), /Changed terminal mapping parseOptionalToken/)
  assert.throws(change('fn mapped_key(', 'fn other('), /Missing total entry point mapped_key/)
  assert.throws(change('atom_test.Context p.now k result', 'atom_test.Context p.now 80 result'), /context_name decision/)
  assert.throws(change('atom_test.Peek p.now result', 'atom_test.Peek p.now 80'), /peek_same_line decision/)
  assert.throws(change('pub mod TokenEvidence', ''), /Missing token evidence/)
  assert.throws(change('(BaseEnd k ↔ ((k ≡ 1) ⊎ (k ≡ 19) ⊎ ts.IsHeritageClause2 k))', 'BaseEnd k'),
    /Missing terminal proof isHeritageClause2/)
  assert.throws(change('abbrev pub IsBinaryOperator2 :', ''), /Missing token decision isBinaryOperator2/)
  assert.throws(change('module_start.TypeOnly p.now', 'module_start.Phase p.now'),
    /Changed decision contract type_specifier/)
  assert.throws(change('module_start.Phase p.now', 'module_start.TypeOnly p.now'),
    /Changed decision contract import_phase/)
  assert.throws(change('token_evidence.Decision p.now result', 'token_evidence.Decision p.now false'),
    /Changed decision contract follows_instantiation/)
  assert.throws(change('predict.Instantiation p.now result', 'predict.Instantiation p.now true'),
    /Changed decision contract follows_instantiation/)
  assert.throws(change('pub mod SiteEvidence', ''), /Missing site evidence/)
  assert.throws(change('pub finishNode :', ''), /Missing site proof finishNode/)
  assert.throws(change('→ (b ≡ close m k a ↔ Finished m k a b)', '→ ℕ'), /Changed site proof finishNode/)
  assert.throws(change('ItemStart 22 p answer →', 'ItemStart 23 p answer →'), /Changed site proof inDisallowInContext/)
  assert.throws(change('FullStart p i = i ≤ p.token.start ×', 'FullStart p i ='), /Changed site definition/)
  assert.throws(change('self.new ≡ grammar.close mark kind self.old', 'self.new ≡ self.old'), /finish transition/)
  graph.delete('token')
  assert.throws(() => terminalInventory(graph), /Unreachable terminal token/)
})

test('token decisions follow lookahead, line breaks and shared helpers', () => {
  function decide(name, sources) {
    const parser = parserFunctions()
    for (const [fn, text] of Object.entries(sources)) {
      const file = ts.createSourceFile('test.js', text, ts.ScriptTarget.Latest, true, ts.ScriptKind.JS)
      parser.set(fn, file.statements[0])
    }
    return tokenDecisions(parser, [name]).get(name)
  }
  const one = text => decide('probe', { probe: `function probe() { ${text} }` })
  assert.equal(one('return token() === 23 && !isIdentifier2();').formula, '(k0 ≡ 23) × (¬ (Name gen async k0))')
  assert.deepEqual(one('return token() === 23 && !isIdentifier2();').bools, ['gen', 'async'])
  assert.equal(one('nextToken(); return scanner2.hasPrecedingLineBreak() || nextToken() === 21;').formula,
    '(l1 ≡ true) ⊎ (k2 ≡ 21)')
  assert.equal(one('if (token() === 58) { nextToken(); } return token() === 59;').formula,
    '((k0 ≡ 58) × (k1 ≡ 59)) ⊎ (¬ (k0 ≡ 58) × (k0 ≡ 59))')
  assert.equal(one('return lookAhead(isHeritageClause2) && token() === 96;').formula,
    '(IsHeritageClause2 k0) × (k0 ≡ 96)')
  assert.equal(one('const next = nextToken(); return nextToken() === 28 || next === 19;').formula,
    '(k2 ≡ 28) ⊎ (k1 ≡ 19)')
  assert.equal(one('switch (nextToken()) { case 21: case 30: return true; } return false;').formula,
    '(k1 ≡ 21) ⊎ (k1 ≡ 30)')
  assert.throws(() => one('switch (token()) { case 21: nextToken(); default: return true; }'), /falls through/)
  assert.throws(() => one('return probe();'), /Unsupported token test probe/)
  assert.throws(() => one('while (token() === 21) nextToken(); return true;'), /Unsupported token statement/)
  assert.throws(() => one('return sourceFlags > 0;'), /Unsupported token test/)
  assert.throws(() => decide('isHeritageClause2', { token: 'function token() { return 0; }' }), /parser token/)
})

test('typed production evidence requires the exact linked implementation clauses', () => {
  const graph = compilerGraph()
  const evidence = productionEvidence(parserFunctions())
  const { local, missing, closed } = evidenceInventory(graph, evidence)
  assert.deepEqual([...local], [
    'parseType', 'parseTypeAnnotation', 'parseInitializer', 'parseVariableDeclaration', 'parseVariableDeclarationList',
    'parseVariableStatement', 'parseTypeParameter', 'parseTypeParameters',
    'parseTypeArgumentsOfTypeReference', 'parseTypeReference', 'parseTypeQuery', 'parseImportType',
    'parseUnionTypeOrHigher', 'parseIntersectionTypeOrHigher', 'parseUnionOrIntersectionType',
    'parseTypeOperatorOrHigher', 'parseTypeOperator', 'parsePostfixTypeOrHigher', 'parseInferType',
    'parseTypeParameterOfInferType', 'parseNonArrayType', 'parseLiteralTypeNode', 'parseParenthesizedType',
    'parseJSDocAllType', 'parseJSDocUnknownOrNullableType', 'parseJSDocNonNullableType',
    'parseAssertsTypePredicate', 'parseThisTypeNode', 'parseThisTypePredicate', 'parseKeywordAndNoDot',
    'parseTupleType', 'parseTupleElementNameOrTupleElementType', 'parseTupleElementType',
    'parseTemplateType'
  ])
  assert.equal(closed.size, 0)
  assert.equal(missing.size, graph.size)
  const change = (pattern, replacement) => () => evidenceInventory(graph, evidence, path =>
    readFileSync(path, 'utf8').replace(pattern, replacement))
  assert.throws(change('pub mod CompilerEvidence', ''), /Missing evidence module/)
  assert.throws(change('pub parseType :', ''), /Missing typed evidence parseType/)
  assert.throws(change('pub parseVariableStatement :', ''), /Missing typed evidence parseVariableStatement/)
  assert.throws(change('pub parseTypeParameter :', ''), /Missing typed evidence parseTypeParameter/)
  assert.throws(change('fn type_parameter_head(', 'pub(super) fn type_parameter_head('), /Missing total entry point/)
  assert.throws(change('generic_head.Checked 256 p.old', 'generic_head.Checked 256 p.new'), /type_parameter_head choice/)
  assert.throws(change('links.GenericTail conditional', 'links.GenericTail true'), /type_parameter_tail derivation/)
  assert.throws(change('generic_fallback.Meaning 256 conditional', ''), /expression_constraint choice/)
  assert.throws(change('reference_result.Result 256 mark p.old', 'reference_result.Result 256 mark p.new'),
    /parse_reference choice/)
  assert.throws(change('argument_result.Result 256 p.old', 'argument_result.Result 257 p.old'),
    /parse_type_arguments choice/)
  assert.throws(change('parse_reference,parse_type_arguments', 'parse_type_arguments'),
    /Unmapped evidence parseTypeArgumentsOfTypeReference/)
  assert.throws(change('links.Options p.old p.new result', ''), /parse_attributes derivation/)
  assert.throws(change('links.AttributeList list p.old', 'links.AttributeList list p.new'), /parse_attribute_list derivation/)
  assert.throws(change('abbrev pub ref_imported :', ''), /Missing compiler predicate for parseImportType/)
  assert.throws(change('series_result.Union 256 conditional', 'series_result.Union 256 true'), /parse_union grammar/)
  assert.throws(change('series_result.Intersection 256 conditional union', 'series_result.Intersection 256 conditional false'),
    /parse_intersection grammar/)
  assert.throws(change('constituent_test.Meaning 256 conditional union intersection',
    'constituent_test.Meaning 256 conditional intersection union'), /parse_constituent choice/)
  assert.throws(change('parse_intersection,parse_constituent', 'parse_intersection'),
    /Unmapped evidence parseUnionOrIntersectionType/)
  assert.throws(change('abbrev pub issue :', ''), /Missing compiler predicate for parseUnionOrIntersectionType/)
  assert.throws(change('operand_result.Result 256 conditional', 'operand_result.Result 256 true'), /parse_operand choice/)
  assert.throws(change('index_test.Result 256 mark p.old', 'index_test.Result 256 mark p.new'), /parse_index_type choice/)
  assert.throws(change('requires { p.old.token.kind ≡ 140 }', ''), /Conditional entry point parse_infer/)
  assert.throws(change('modules.EntityHead strict missing', 'modules.EntityHead false missing'), /entity_head transition/)
  assert.throws(change('infer_bound_result.Result 256 conditional', ''), /infer_bound choice/)
  assert.throws(change('parse_infer,entity_head,infer_bound', 'parse_infer,entity_head'),
    /Unmapped evidence parseTypeParameterOfInferType/)
  assert.throws(change('abbrev pub type_operatorNode :', ''), /Missing compiler predicate for parseTypeOperator/)
  assert.throws(change('ty.InvalidBase p.old p.new result', ''), /parse_base failure/)
  assert.throws(change('ty.Lead p.old.token.kind (forms.last p.new).kind', ''), /parse_base form/)
  assert.throws(change('abbrev pub Primitive :', ''), /Missing compiler predicate for parseNonArrayType/)
  assert.throws(change('parse_base,parse_assertion', 'parse_base'), /Unmapped evidence parseThisTypeNode/)
  assert.throws(change('parse_base,parse_assertion', 'parse_assertion'), /Unmapped evidence parseThisTypeNode/)
  assert.throws(change('assertion_result.Result 256 mark p.old', 'assertion_result.Result 256 mark p.new'),
    /parse_assertion choice/)
  assert.throws(change('abbrev pub reservedError :', ''), /Missing compiler predicate for parseAssertsTypePredicate/)
  assert.throws(change('pub parseKeywordAndNoDot :', ''), /Missing typed evidence parseKeywordAndNoDot/)
  assert.throws(change('tuple_result.Result 256 mark p.old', 'tuple_result.Result 256 mark p.new'), /parse_tuple choice/)
  assert.throws(change('tuple_member.Checked 256 p.old', 'tuple_member.Checked 256 p.new'), /parse_tuple_member choice/)
  assert.throws(change('tuple_element.Result 256 p.old', 'tuple_element.Result 256 p.new'), /parse_tuple_type choice/)
  assert.throws(change('abbrev pub TupleOptional :', ''), /Missing compiler predicate for parseTupleElementType/)
  assert.throws(change('template_result.Result 256 mark p.old p.new', 'template_result.Result 256 mark p.old p.old'),
    /parse_template_type choice/)
  assert.throws(change('abbrev pub TemplateMore :', ''), /Missing compiler predicate for parseTemplateType/)
  assert.throws(change('pub parseTemplateType :', ''), /Missing typed evidence parseTemplateType/)
  assert.throws(change('pub parseLiteralTypeNode :', ''), /Missing typed evidence parseLiteralTypeNode/)
  assert.throws(change('parseJSDocUnknownOrNullableType\tmapped\tparse_base',
    'parseJSDocUnknownOrNullableType\tmapped\tparse_operand'), /Unmapped evidence parseJSDocUnknownOrNullableType/)
  assert.throws(change('parser-types-parse_base-ensures-as-written', ''), /Missing contract proof base-selection/)
  assert.throws(change('base-result.Result 256 p.old', 'base-result.Result 257 p.old'),
    /Missing contract proof base-selection/)
  assert.throws(change('generic_result.Result 256 conditional', ''), /parse_type_parameters choice/)
  assert.throws(change('expression_constraint,parse_type_parameters', 'expression_constraint'),
    /Unmapped evidence parseTypeParameter/)
  assert.throws(change('parseVariableStatement\tmapped\tparse_statement,parse_declaration,',
    'parseVariableStatement\tmapped\tparse_statement,'), /Unmapped evidence parseVariableStatement/)
  assert.throws(change('modified.Whole 256 p.old p.new result', ''), /parse_declaration choice/)
  assert.throws(change('dispatch_test.Verdict 256 file p.old', 'dispatch_test.Verdict 256 false p.old'),
    /parse_statement choice/)
  assert.throws(change('abbrev pub DefiniteAssignment :', ''), /Missing compiler predicate/)
  assert.throws(change('parseVariableDeclaration\tmapped', 'parseVariableDeclaration\tpartial'),
    /Unmapped evidence/)
  assert.throws(change('Verified 256 conditional p.old', 'Verified 256 false p.old'), /parse_type choice/)
  assert.throws(change('Declarations 256 in_for p.old', 'Declarations 256 in_for p.new'), /parse_variables choice/)
  assert.throws(change('links.binding-variable allow p.old', 'links.binding-variable false p.old'), /parse_variable run/)
  assert.throws(change('requires { decl.Head p.old }', 'requires { decl.Head p.new }'), /Conditional entry point/)
  assert.throws(change('links.annotation conditional false p.old', 'links.annotation conditional true p.old'),
    /parse_annotation run/)
  assert.throws(change('links.initialize p.old p.new result', 'links.initialize p.new p.old result'), /initializer run/)
})

test('dependency coverage propagates through cycles and reports a shortest gap', () => {
  const graph = new Map([
    ['root', [{ target: 'loop' }, { target: 'binding' }]],
    ['loop', [{ target: 'loop' }, { target: 'nested' }]],
    ['nested', [{ target: 'loop' }, { target: 'binding' }]],
    ['binding', [{ target: 'annotation' }]],
    ['annotation', []],
    ['independent', [{ target: 'independent' }]]
  ])
  const local = new Set(graph.keys())
  assert.equal(missingDependencies(graph, local).size, 0)
  local.delete('annotation')
  const gaps = missingDependencies(graph, local)
  assert.deepEqual(gaps.get('root'), ['root', 'binding', 'annotation'])
  assert.deepEqual(gaps.get('loop'), ['loop', 'nested', 'binding', 'annotation'])
  assert.equal(gaps.has('independent'), false)
  assert.equal(gaps.size, 5)
  local.add('annotation')
  local.delete('loop')
  assert.deepEqual(missingDependencies(graph, local).get('nested'), ['nested', 'loop'])
  assert.throws(() => missingDependencies(graph, new Set(['other'])), /Unreachable evidence/)
  graph.delete('loop')
  assert.throws(() => missingDependencies(graph, local), /Unknown dependency/)
})

test('variable declaration list depends transitively on the annotation via its callback', () => {
  const graph = compilerGraph()
  const local = new Set(graph.keys())
  local.delete('parseTypeAnnotation')
  const gaps = missingDependencies(graph, local)
  assert.deepEqual(gaps.get('parseVariableDeclarationList'), [
    'parseVariableDeclarationList', 'parseVariableDeclaration', 'parseTypeAnnotation'
  ])
  assert.ok(gaps.has('parseSourceFileWorker'))
})

test('all upstream rules link to known contracts or explain their status', () => {
  const names = compilerRules()
  const txt = readFileSync('compiler-rules.tsv', 'utf8')
  const row = txt.split('\n').find(line => line.startsWith('parseStatement\t'))
  assert.deepEqual(compilerInventory(names, txt), { mapped: 213, partial: 15, support: 17, pending: 0 })
  assert.ok(txt.split('\n').includes('parseErrorForInvalidName\tmapped\texpression_statement\t-'))
  assert.match(txt, /^parseErrorForMissingSemicolonAfter\tpartial\t/m)
  const check = value => () => compilerInventory(names, value)
  assert.throws(check(txt.replace(row + '\n', '')), /Missing compiler rules parseStatement/)
  assert.throws(check(txt + row), /Unexpected compiler rule/)
  assert.throws(check(txt.replace(row, row.replace('parse_statement', 'unknown'))), /Bad production/)
  assert.throws(check(txt.replace(row, row.replace('mapped', 'pending'))), /Bad compiler rule/)
  assert.throws(check(txt.replace(/reparseTopLevelAwait.+/, 'reparseTopLevelAwait\tpending\t-\t-')), /Bad compiler rule/)
})

test('node positions and context readers pin the compiler code', () => {
  function changed(name, from, to) {
    const parser = parserFunctions()
    const text = parser.get(name).getText()
    assert.ok(text.includes(from))
    const file = ts.createSourceFile('test.js', text.replace(from, to), ts.ScriptTarget.Latest, true, ts.ScriptKind.JS)
    return parser.set(name, file.statements[0])
  }
  nodePositions(parserFunctions())
  contextReaders(parserFunctions())
  assert.throws(() => nodePositions(changed('getNodePos', 'getTokenFullStart', 'getTokenStart')), /node position/)
  assert.throws(() => nodePositions(changed('finishNode', 'getTokenFullStart', 'getTokenEnd')), /finished node/)
  assert.throws(() => contextReaders(changed('inAwaitContext', '65536', '16384')), /inAwaitContext/)
})
