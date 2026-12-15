use super::{
    Parser, RuleValue, Step, argument, compound, comprehension, definition, display, expression,
    from_arguments, from_comparison, from_lookahead, from_node, from_nodes, from_operator,
    from_pair, from_pairs, from_parameter, from_slash_defaults, from_star_parameters, import,
    lambda, parameter, pattern, statement, string, target, type_param,
};

#[derive(Clone, Copy)]
pub enum Rule {
    Argument(ArgumentRule),
    Compound(CompoundRule),
    Comprehension(ComprehensionRule),
    Definition(DefinitionRule),
    Display(DisplayRule),
    Expression1(ExpressionRule1),
    Expression2(ExpressionRule2),
    Import(ImportRule),
    Lambda(LambdaRule),
    Parameter(ParameterRule),
    Pattern1(PatternRule1),
    Pattern2(PatternRule2),
    Statement(StatementRule),
    String(StringRule),
    Target(TargetRule),
    TypeParam(TypeParamRule),
}

#[derive(Clone, Copy)]
pub enum ArgumentRule {
    Args,
    Kwargs,
    StarredExpression,
    KwargOrStarred,
    KwargOrDoubleStarred,
}

impl ArgumentRule {
    pub(super) fn parse(
        self,
        source: &[u8],
        state: &mut Parser,
        pos: usize,
        budget: usize,
    ) -> Step<RuleValue> {
        match self {
            Self::Args => from_arguments(argument::parse_args(source, state, pos, budget)),
            Self::Kwargs => from_arguments(argument::parse_kwargs(source, state, pos, budget)),
            Self::StarredExpression => from_node(argument::parse_starred_expression(
                source, state, pos, budget,
            )),
            Self::KwargOrStarred => {
                from_node(argument::parse_kwarg_or_starred(source, state, pos, budget))
            }
            Self::KwargOrDoubleStarred => from_node(argument::parse_kwarg_or_double_starred(
                source, state, pos, budget,
            )),
        }
    }
}

#[derive(Clone, Copy)]
pub enum CompoundRule {
    Block,
    Decorators,
    IfStmt,
    ElifStmt,
    ElseBlock,
    WhileStmt,
    ForStmt,
    WithStmt,
    WithItem,
    TryStmt,
    ExceptBlock,
    ExceptStarBlock,
    FinallyBlock,
}

impl CompoundRule {
    pub(super) fn parse(
        self,
        source: &[u8],
        state: &mut Parser,
        pos: usize,
        budget: usize,
    ) -> Step<RuleValue> {
        match self {
            Self::Block => from_nodes(compound::parse_block(source, state, pos, budget)),
            Self::Decorators => from_nodes(compound::parse_decorators(source, state, pos, budget)),
            Self::IfStmt => from_node(compound::parse_if_stmt(source, state, pos, budget)),
            Self::ElifStmt => from_node(compound::parse_elif_stmt(source, state, pos, budget)),
            Self::ElseBlock => from_nodes(compound::parse_else_block(source, state, pos, budget)),
            Self::WhileStmt => from_node(compound::parse_while_stmt(source, state, pos, budget)),
            Self::ForStmt => from_node(compound::parse_for_stmt(source, state, pos, budget)),
            Self::WithStmt => from_node(compound::parse_with_stmt(source, state, pos, budget)),
            Self::WithItem => from_node(compound::parse_with_item(source, state, pos, budget)),
            Self::TryStmt => from_node(compound::parse_try_stmt(source, state, pos, budget)),
            Self::ExceptBlock => {
                from_node(compound::parse_except_block(source, state, pos, budget))
            }
            Self::ExceptStarBlock => from_node(compound::parse_except_star_block(
                source, state, pos, budget,
            )),
            Self::FinallyBlock => {
                from_nodes(compound::parse_finally_block(source, state, pos, budget))
            }
        }
    }
}

#[derive(Clone, Copy)]
pub enum ComprehensionRule {
    ForIfClauses,
    ForIfClause,
}

impl ComprehensionRule {
    pub(super) fn parse(
        self,
        source: &[u8],
        state: &mut Parser,
        pos: usize,
        budget: usize,
    ) -> Step<RuleValue> {
        match self {
            Self::ForIfClauses => from_nodes(comprehension::parse_for_if_clauses(
                source, state, pos, budget,
            )),
            Self::ForIfClause => from_node(comprehension::parse_for_if_clause(
                source, state, pos, budget,
            )),
        }
    }
}

#[derive(Clone, Copy)]
pub enum DefinitionRule {
    ClassDef,
    ClassDefRaw,
    FunctionDef,
    FunctionDefRaw,
    FuncTypeComment,
}

impl DefinitionRule {
    pub(super) fn parse(
        self,
        source: &[u8],
        state: &mut Parser,
        pos: usize,
        budget: usize,
    ) -> Step<RuleValue> {
        match self {
            Self::ClassDef => from_node(definition::parse_class_def(source, state, pos, budget)),
            Self::ClassDefRaw => {
                from_node(definition::parse_class_def_raw(source, state, pos, budget))
            }
            Self::FunctionDef => {
                from_node(definition::parse_function_def(source, state, pos, budget))
            }
            Self::FunctionDefRaw => from_node(definition::parse_function_def_raw(
                source, state, pos, budget,
            )),
            Self::FuncTypeComment => from_node(definition::parse_func_type_comment(
                source, state, pos, budget,
            )),
        }
    }
}

#[derive(Clone, Copy)]
pub enum DisplayRule {
    SliceRule,
    DoubleStarredKvpairs,
    DoubleStarredKvpair,
    Kvpair,
}

impl DisplayRule {
    pub(super) fn parse(
        self,
        source: &[u8],
        state: &mut Parser,
        pos: usize,
        budget: usize,
    ) -> Step<RuleValue> {
        match self {
            Self::SliceRule => from_node(display::parse_slice(source, state, pos, budget)),
            Self::DoubleStarredKvpairs => from_pairs(display::parse_double_starred_kvpairs(
                source, state, pos, budget,
            )),
            Self::DoubleStarredKvpair => from_pair(display::parse_double_starred_kvpair(
                source, state, pos, budget,
            )),
            Self::Kvpair => from_pair(display::parse_kvpair(source, state, pos, budget)),
        }
    }
}

#[derive(Clone, Copy)]
pub enum ExpressionRule1 {
    Expressions,
    Expression,
    YieldExpr,
    StarExpressions,
    StarExpression,
    StarNamedExpressions,
    StarNamedExpression,
    AssignmentExpression,
    NamedExpression,
    Disjunction,
    Conjunction,
    Inversion,
    Comparison,
    CompareOpBitwiseOrPair,
    EqBitwiseOr,
    NoteqBitwiseOr,
    LteBitwiseOr,
    LtBitwiseOr,
    GteBitwiseOr,
    GtBitwiseOr,
    NotinBitwiseOr,
    InBitwiseOr,
    IsnotBitwiseOr,
    IsBitwiseOr,
}

impl ExpressionRule1 {
    pub(super) fn parse(
        self,
        source: &[u8],
        state: &mut Parser,
        pos: usize,
        budget: usize,
    ) -> Step<RuleValue> {
        match self {
            Self::Expressions => {
                from_node(expression::parse_expressions(source, state, pos, budget))
            }
            Self::Expression => from_node(expression::parse_expression(source, state, pos, budget)),
            Self::YieldExpr => from_node(expression::parse_yield_expr(source, state, pos, budget)),
            Self::StarExpressions => from_node(expression::parse_star_expressions(
                source, state, pos, budget,
            )),
            Self::StarExpression => from_node(expression::parse_star_expression(
                source, state, pos, budget,
            )),
            Self::StarNamedExpressions => from_nodes(expression::parse_star_named_expressions(
                source, state, pos, budget,
            )),
            Self::StarNamedExpression => from_node(expression::parse_star_named_expression(
                source, state, pos, budget,
            )),
            Self::AssignmentExpression => from_node(expression::parse_assignment_expression(
                source, state, pos, budget,
            )),
            Self::NamedExpression => from_node(expression::parse_named_expression(
                source, state, pos, budget,
            )),
            Self::Disjunction => {
                from_node(expression::parse_disjunction(source, state, pos, budget))
            }
            Self::Conjunction => {
                from_node(expression::parse_conjunction(source, state, pos, budget))
            }
            Self::Inversion => from_node(expression::parse_inversion(source, state, pos, budget)),
            Self::Comparison => from_node(expression::parse_comparison(source, state, pos, budget)),
            Self::CompareOpBitwiseOrPair => from_comparison(
                expression::parse_compare_op_bitwise_or_pair(source, state, pos, budget),
            ),
            Self::EqBitwiseOr => {
                from_comparison(expression::parse_eq_bitwise_or(source, state, pos, budget))
            }
            Self::NoteqBitwiseOr => from_comparison(expression::parse_noteq_bitwise_or(
                source, state, pos, budget,
            )),
            Self::LteBitwiseOr => {
                from_comparison(expression::parse_lte_bitwise_or(source, state, pos, budget))
            }
            Self::LtBitwiseOr => {
                from_comparison(expression::parse_lt_bitwise_or(source, state, pos, budget))
            }
            Self::GteBitwiseOr => {
                from_comparison(expression::parse_gte_bitwise_or(source, state, pos, budget))
            }
            Self::GtBitwiseOr => {
                from_comparison(expression::parse_gt_bitwise_or(source, state, pos, budget))
            }
            Self::NotinBitwiseOr => from_comparison(expression::parse_notin_bitwise_or(
                source, state, pos, budget,
            )),
            Self::InBitwiseOr => {
                from_comparison(expression::parse_in_bitwise_or(source, state, pos, budget))
            }
            Self::IsnotBitwiseOr => from_comparison(expression::parse_isnot_bitwise_or(
                source, state, pos, budget,
            )),
            Self::IsBitwiseOr => {
                from_comparison(expression::parse_is_bitwise_or(source, state, pos, budget))
            }
        }
    }
}

#[derive(Clone, Copy)]
pub enum ExpressionRule2 {
    BitwiseOr,
    BitwiseXor,
    BitwiseAnd,
    ShiftExpr,
    Sum,
    Term,
    Factor,
    Power,
    AwaitPrimary,
    Primary,
    Slices,
    Atom,
    Group,
    Lambdef,
    List,
    Tuple,
    Set,
    Dict,
    Listcomp,
    Setcomp,
    Genexp,
    Dictcomp,
    Arguments,
}

impl ExpressionRule2 {
    pub(super) fn parse(
        self,
        source: &[u8],
        state: &mut Parser,
        pos: usize,
        budget: usize,
    ) -> Step<RuleValue> {
        match self {
            Self::BitwiseOr => from_node(expression::parse_bitwise_or(source, state, pos, budget)),
            Self::BitwiseXor => {
                from_node(expression::parse_bitwise_xor(source, state, pos, budget))
            }
            Self::BitwiseAnd => {
                from_node(expression::parse_bitwise_and(source, state, pos, budget))
            }
            Self::ShiftExpr => from_node(expression::parse_shift_expr(source, state, pos, budget)),
            Self::Sum => from_node(expression::parse_sum(source, state, pos, budget)),
            Self::Term => from_node(expression::parse_term(source, state, pos, budget)),
            Self::Factor => from_node(expression::parse_factor(source, state, pos, budget)),
            Self::Power => from_node(expression::parse_power(source, state, pos, budget)),
            Self::AwaitPrimary => {
                from_node(expression::parse_await_primary(source, state, pos, budget))
            }
            Self::Primary => from_node(expression::parse_primary(source, state, pos, budget)),
            Self::Slices => from_node(expression::parse_slices(source, state, pos, budget)),
            Self::Atom => from_node(expression::parse_atom(source, state, pos, budget)),
            Self::Group => from_node(expression::parse_group(source, state, pos, budget)),
            Self::Lambdef => from_node(expression::parse_lambdef(source, state, pos, budget)),
            Self::List => from_node(expression::parse_list(source, state, pos, budget)),
            Self::Tuple => from_node(expression::parse_tuple(source, state, pos, budget)),
            Self::Set => from_node(expression::parse_set(source, state, pos, budget)),
            Self::Dict => from_node(expression::parse_dict(source, state, pos, budget)),
            Self::Listcomp => from_node(expression::parse_listcomp(source, state, pos, budget)),
            Self::Setcomp => from_node(expression::parse_setcomp(source, state, pos, budget)),
            Self::Genexp => from_node(expression::parse_genexp(source, state, pos, budget)),
            Self::Dictcomp => from_node(expression::parse_dictcomp(source, state, pos, budget)),
            Self::Arguments => {
                from_arguments(expression::parse_arguments(source, state, pos, budget))
            }
        }
    }
}

#[derive(Clone, Copy)]
pub enum ImportRule {
    ImportName,
    ImportFrom,
    ImportFromTargets,
    ImportFromAsNames,
    ImportFromAsName,
    DottedAsNames,
    DottedAsName,
    DottedName,
}

impl ImportRule {
    pub(super) fn parse(
        self,
        source: &[u8],
        state: &mut Parser,
        pos: usize,
        budget: usize,
    ) -> Step<RuleValue> {
        match self {
            Self::ImportName => from_node(import::parse_import_name(source, state, pos, budget)),
            Self::ImportFrom => from_node(import::parse_import_from(source, state, pos, budget)),
            Self::ImportFromTargets => from_nodes(import::parse_import_from_targets(
                source, state, pos, budget,
            )),
            Self::ImportFromAsNames => from_nodes(import::parse_import_from_as_names(
                source, state, pos, budget,
            )),
            Self::ImportFromAsName => from_node(import::parse_import_from_as_name(
                source, state, pos, budget,
            )),
            Self::DottedAsNames => {
                from_nodes(import::parse_dotted_as_names(source, state, pos, budget))
            }
            Self::DottedAsName => {
                from_node(import::parse_dotted_as_name(source, state, pos, budget))
            }
            Self::DottedName => from_node(import::parse_dotted_name(source, state, pos, budget)),
        }
    }
}

#[derive(Clone, Copy)]
pub enum LambdaRule {
    LambdaParams,
    LambdaParameters,
    LambdaSlashNoDefault,
    LambdaSlashWithDefault,
    LambdaStarEtc,
    LambdaKwds,
    LambdaParamNoDefault,
    LambdaParamWithDefault,
    LambdaParamMaybeDefault,
    LambdaParam,
}

impl LambdaRule {
    pub(super) fn parse(
        self,
        source: &[u8],
        state: &mut Parser,
        pos: usize,
        budget: usize,
    ) -> Step<RuleValue> {
        match self {
            Self::LambdaParams => {
                from_node(lambda::parse_lambda_params(source, state, pos, budget))
            }
            Self::LambdaParameters => {
                from_node(lambda::parse_lambda_parameters(source, state, pos, budget))
            }
            Self::LambdaSlashNoDefault => from_nodes(lambda::parse_lambda_slash_no_default(
                source, state, pos, budget,
            )),
            Self::LambdaSlashWithDefault => from_slash_defaults(
                lambda::parse_lambda_slash_with_default(source, state, pos, budget),
            ),
            Self::LambdaStarEtc => {
                from_star_parameters(lambda::parse_lambda_star_etc(source, state, pos, budget))
            }
            Self::LambdaKwds => from_node(lambda::parse_lambda_kwds(source, state, pos, budget)),
            Self::LambdaParamNoDefault => from_node(lambda::parse_lambda_param_no_default(
                source, state, pos, budget,
            )),
            Self::LambdaParamWithDefault => from_parameter(
                lambda::parse_lambda_param_with_default(source, state, pos, budget),
            ),
            Self::LambdaParamMaybeDefault => from_parameter(
                lambda::parse_lambda_param_maybe_default(source, state, pos, budget),
            ),
            Self::LambdaParam => from_node(lambda::parse_lambda_param(source, state, pos, budget)),
        }
    }
}

#[derive(Clone, Copy)]
pub enum ParameterRule {
    Params,
    Parameters,
    SlashNoDefault,
    SlashWithDefault,
    StarEtc,
    Kwds,
    ParamNoDefault,
    ParamNoDefaultStarAnnotation,
    ParamWithDefault,
    ParamMaybeDefault,
    Param,
    ParamStarAnnotation,
    Annotation,
    StarAnnotation,
    Default,
}

impl ParameterRule {
    pub(super) fn parse(
        self,
        source: &[u8],
        state: &mut Parser,
        pos: usize,
        budget: usize,
    ) -> Step<RuleValue> {
        match self {
            Self::Params => from_node(parameter::parse_params(source, state, pos, budget)),
            Self::Parameters => from_node(parameter::parse_parameters(source, state, pos, budget)),
            Self::SlashNoDefault => from_nodes(parameter::parse_slash_no_default(
                source, state, pos, budget,
            )),
            Self::SlashWithDefault => from_slash_defaults(parameter::parse_slash_with_default(
                source, state, pos, budget,
            )),
            Self::StarEtc => {
                from_star_parameters(parameter::parse_star_etc(source, state, pos, budget))
            }
            Self::Kwds => from_node(parameter::parse_kwds(source, state, pos, budget)),
            Self::ParamNoDefault => from_node(parameter::parse_param_no_default(
                source, state, pos, budget,
            )),
            Self::ParamNoDefaultStarAnnotation => from_node(
                parameter::parse_param_no_default_star_annotation(source, state, pos, budget),
            ),
            Self::ParamWithDefault => from_parameter(parameter::parse_param_with_default(
                source, state, pos, budget,
            )),
            Self::ParamMaybeDefault => from_parameter(parameter::parse_param_maybe_default(
                source, state, pos, budget,
            )),
            Self::Param => from_node(parameter::parse_param(source, state, pos, budget)),
            Self::ParamStarAnnotation => from_node(parameter::parse_param_star_annotation(
                source, state, pos, budget,
            )),
            Self::Annotation => from_node(parameter::parse_annotation(source, state, pos, budget)),
            Self::StarAnnotation => {
                from_node(parameter::parse_star_annotation(source, state, pos, budget))
            }
            Self::Default => from_node(parameter::parse_default(source, state, pos, budget)),
        }
    }
}

#[derive(Clone, Copy)]
pub enum PatternRule1 {
    MatchStmt,
    SubjectExpr,
    CaseBlock,
    Guard,
    Patterns,
    Pattern,
    AsPattern,
    OrPattern,
    ClosedPattern,
    LiteralPattern,
    LiteralExpr,
    ComplexNumber,
    SignedNumber,
    SignedRealNumber,
    RealNumber,
    ImaginaryNumber,
    CapturePattern,
    PatternCaptureTarget,
}

impl PatternRule1 {
    pub(super) fn parse(
        self,
        source: &[u8],
        state: &mut Parser,
        pos: usize,
        budget: usize,
    ) -> Step<RuleValue> {
        match self {
            Self::MatchStmt => from_node(pattern::parse_match_stmt(source, state, pos, budget)),
            Self::SubjectExpr => from_node(pattern::parse_subject_expr(source, state, pos, budget)),
            Self::CaseBlock => from_node(pattern::parse_case_block(source, state, pos, budget)),
            Self::Guard => from_node(pattern::parse_guard(source, state, pos, budget)),
            Self::Patterns => from_node(pattern::parse_patterns(source, state, pos, budget)),
            Self::Pattern => from_node(pattern::parse_pattern(source, state, pos, budget)),
            Self::AsPattern => from_node(pattern::parse_as_pattern(source, state, pos, budget)),
            Self::OrPattern => from_node(pattern::parse_or_pattern(source, state, pos, budget)),
            Self::ClosedPattern => {
                from_node(pattern::parse_closed_pattern(source, state, pos, budget))
            }
            Self::LiteralPattern => {
                from_node(pattern::parse_literal_pattern(source, state, pos, budget))
            }
            Self::LiteralExpr => from_node(pattern::parse_literal_expr(source, state, pos, budget)),
            Self::ComplexNumber => {
                from_node(pattern::parse_complex_number(source, state, pos, budget))
            }
            Self::SignedNumber => {
                from_node(pattern::parse_signed_number(source, state, pos, budget))
            }
            Self::SignedRealNumber => from_node(pattern::parse_signed_real_number(
                source, state, pos, budget,
            )),
            Self::RealNumber => from_node(pattern::parse_real_number(source, state, pos, budget)),
            Self::ImaginaryNumber => {
                from_node(pattern::parse_imaginary_number(source, state, pos, budget))
            }
            Self::CapturePattern => {
                from_node(pattern::parse_capture_pattern(source, state, pos, budget))
            }
            Self::PatternCaptureTarget => from_node(pattern::parse_pattern_capture_target(
                source, state, pos, budget,
            )),
        }
    }
}

#[derive(Clone, Copy)]
pub enum PatternRule2 {
    WildcardPattern,
    ValuePattern,
    Attr,
    NameOrAttr,
    GroupPattern,
    SequencePattern,
    OpenSequencePattern,
    MaybeSequencePattern,
    MaybeStarPattern,
    StarPattern,
    MappingPattern,
    ItemsPattern,
    KeyValuePattern,
    DoubleStarPattern,
    ClassPattern,
    PositionalPatterns,
    KeywordPatterns,
    KeywordPattern,
}

impl PatternRule2 {
    pub(super) fn parse(
        self,
        source: &[u8],
        state: &mut Parser,
        pos: usize,
        budget: usize,
    ) -> Step<RuleValue> {
        match self {
            Self::WildcardPattern => {
                from_node(pattern::parse_wildcard_pattern(source, state, pos, budget))
            }
            Self::ValuePattern => {
                from_node(pattern::parse_value_pattern(source, state, pos, budget))
            }
            Self::Attr => from_node(pattern::parse_attr(source, state, pos, budget)),
            Self::NameOrAttr => from_node(pattern::parse_name_or_attr(source, state, pos, budget)),
            Self::GroupPattern => {
                from_node(pattern::parse_group_pattern(source, state, pos, budget))
            }
            Self::SequencePattern => {
                from_node(pattern::parse_sequence_pattern(source, state, pos, budget))
            }
            Self::OpenSequencePattern => from_nodes(pattern::parse_open_sequence_pattern(
                source, state, pos, budget,
            )),
            Self::MaybeSequencePattern => from_nodes(pattern::parse_maybe_sequence_pattern(
                source, state, pos, budget,
            )),
            Self::MaybeStarPattern => from_node(pattern::parse_maybe_star_pattern(
                source, state, pos, budget,
            )),
            Self::StarPattern => from_node(pattern::parse_star_pattern(source, state, pos, budget)),
            Self::MappingPattern => {
                from_node(pattern::parse_mapping_pattern(source, state, pos, budget))
            }
            Self::ItemsPattern => {
                from_pairs(pattern::parse_items_pattern(source, state, pos, budget))
            }
            Self::KeyValuePattern => {
                from_pair(pattern::parse_key_value_pattern(source, state, pos, budget))
            }
            Self::DoubleStarPattern => from_node(pattern::parse_double_star_pattern(
                source, state, pos, budget,
            )),
            Self::ClassPattern => {
                from_node(pattern::parse_class_pattern(source, state, pos, budget))
            }
            Self::PositionalPatterns => from_nodes(pattern::parse_positional_patterns(
                source, state, pos, budget,
            )),
            Self::KeywordPatterns => {
                from_pairs(pattern::parse_keyword_patterns(source, state, pos, budget))
            }
            Self::KeywordPattern => {
                from_pair(pattern::parse_keyword_pattern(source, state, pos, budget))
            }
        }
    }
}

#[derive(Clone, Copy)]
pub enum StatementRule {
    File,
    Statements,
    Statement,
    SimpleStmts,
    SimpleStmt,
    CompoundStmt,
    Assignment,
    AnnotatedRhs,
    Augassign,
    ReturnStmt,
    RaiseStmt,
    PassStmt,
    BreakStmt,
    ContinueStmt,
    GlobalStmt,
    NonlocalStmt,
    DelStmt,
    YieldStmt,
    AssertStmt,
    ImportStmt,
    TypeAlias,
}

impl StatementRule {
    pub(super) fn parse(
        self,
        source: &[u8],
        state: &mut Parser,
        pos: usize,
        budget: usize,
    ) -> Step<RuleValue> {
        match self {
            Self::File => from_node(statement::parse_file(source, state, pos, budget)),
            Self::Statements => from_nodes(statement::parse_statements(source, state, pos, budget)),
            Self::Statement => from_nodes(statement::parse_statement(source, state, pos, budget)),
            Self::SimpleStmts => {
                from_nodes(statement::parse_simple_stmts(source, state, pos, budget))
            }
            Self::SimpleStmt => from_node(statement::parse_simple_stmt(source, state, pos, budget)),
            Self::CompoundStmt => {
                from_node(statement::parse_compound_stmt(source, state, pos, budget))
            }
            Self::Assignment => from_node(statement::parse_assignment(source, state, pos, budget)),
            Self::AnnotatedRhs => {
                from_node(statement::parse_annotated_rhs(source, state, pos, budget))
            }
            Self::Augassign => {
                from_operator(statement::parse_augassign(source, state, pos, budget))
            }
            Self::ReturnStmt => from_node(statement::parse_return_stmt(source, state, pos, budget)),
            Self::RaiseStmt => from_node(statement::parse_raise_stmt(source, state, pos, budget)),
            Self::PassStmt => from_node(statement::parse_pass_stmt(source, state, pos, budget)),
            Self::BreakStmt => from_node(statement::parse_break_stmt(source, state, pos, budget)),
            Self::ContinueStmt => {
                from_node(statement::parse_continue_stmt(source, state, pos, budget))
            }
            Self::GlobalStmt => from_node(statement::parse_global_stmt(source, state, pos, budget)),
            Self::NonlocalStmt => {
                from_node(statement::parse_nonlocal_stmt(source, state, pos, budget))
            }
            Self::DelStmt => from_node(statement::parse_del_stmt(source, state, pos, budget)),
            Self::YieldStmt => from_node(statement::parse_yield_stmt(source, state, pos, budget)),
            Self::AssertStmt => from_node(statement::parse_assert_stmt(source, state, pos, budget)),
            Self::ImportStmt => from_node(statement::parse_import_stmt(source, state, pos, budget)),
            Self::TypeAlias => from_node(statement::parse_type_alias(source, state, pos, budget)),
        }
    }
}

#[derive(Clone, Copy)]
pub enum StringRule {
    FstringMiddle,
    FstringReplacementField,
    FstringConversion,
    FstringFullFormatSpec,
    FstringFormatSpec,
    Fstring,
    TstringFormatSpecReplacementField,
    TstringFormatSpec,
    TstringFullFormatSpec,
    TstringReplacementField,
    TstringMiddle,
    Tstring,
    String,
    Strings,
}

impl StringRule {
    pub(super) fn parse(
        self,
        source: &[u8],
        state: &mut Parser,
        pos: usize,
        budget: usize,
    ) -> Step<RuleValue> {
        match self {
            Self::FstringMiddle => {
                from_node(string::parse_fstring_middle(source, state, pos, budget))
            }
            Self::FstringReplacementField => from_node(string::parse_fstring_replacement_field(
                source, state, pos, budget,
            )),
            Self::FstringConversion => {
                from_node(string::parse_fstring_conversion(source, state, pos, budget))
            }
            Self::FstringFullFormatSpec => from_node(string::parse_fstring_full_format_spec(
                source, state, pos, budget,
            )),
            Self::FstringFormatSpec => from_node(string::parse_fstring_format_spec(
                source, state, pos, budget,
            )),
            Self::Fstring => from_node(string::parse_fstring(source, state, pos, budget)),
            Self::TstringFormatSpecReplacementField => from_node(
                string::parse_tstring_format_spec_replacement_field(source, state, pos, budget),
            ),
            Self::TstringFormatSpec => from_node(string::parse_tstring_format_spec(
                source, state, pos, budget,
            )),
            Self::TstringFullFormatSpec => from_node(string::parse_tstring_full_format_spec(
                source, state, pos, budget,
            )),
            Self::TstringReplacementField => from_node(string::parse_tstring_replacement_field(
                source, state, pos, budget,
            )),
            Self::TstringMiddle => {
                from_node(string::parse_tstring_middle(source, state, pos, budget))
            }
            Self::Tstring => from_node(string::parse_tstring(source, state, pos, budget)),
            Self::String => from_node(string::parse_string(source, state, pos, budget)),
            Self::Strings => from_node(string::parse_strings(source, state, pos, budget)),
        }
    }
}

#[derive(Clone, Copy)]
pub enum TargetRule {
    StarTargets,
    StarTargetsListSeq,
    StarTargetsTupleSeq,
    StarTarget,
    TargetWithStarAtom,
    StarAtom,
    SingleTarget,
    SingleSubscriptAttributeTarget,
    TPrimary,
    TLookahead,
    DelTargets,
    DelTarget,
    DelTAtom,
}

impl TargetRule {
    pub(super) fn parse(
        self,
        source: &[u8],
        state: &mut Parser,
        pos: usize,
        budget: usize,
    ) -> Step<RuleValue> {
        match self {
            Self::StarTargets => from_node(target::parse_star_targets(source, state, pos, budget)),
            Self::StarTargetsListSeq => from_nodes(target::parse_star_targets_list_seq(
                source, state, pos, budget,
            )),
            Self::StarTargetsTupleSeq => from_nodes(target::parse_star_targets_tuple_seq(
                source, state, pos, budget,
            )),
            Self::StarTarget => from_node(target::parse_star_target(source, state, pos, budget)),
            Self::TargetWithStarAtom => from_node(target::parse_target_with_star_atom(
                source, state, pos, budget,
            )),
            Self::StarAtom => from_node(target::parse_star_atom(source, state, pos, budget)),
            Self::SingleTarget => {
                from_node(target::parse_single_target(source, state, pos, budget))
            }
            Self::SingleSubscriptAttributeTarget => from_node(
                target::parse_single_subscript_attribute_target(source, state, pos, budget),
            ),
            Self::TPrimary => from_node(target::parse_t_primary(source, state, pos, budget)),
            Self::TLookahead => {
                from_lookahead(target::parse_t_lookahead(source, state, pos, budget))
            }
            Self::DelTargets => from_nodes(target::parse_del_targets(source, state, pos, budget)),
            Self::DelTarget => from_node(target::parse_del_target(source, state, pos, budget)),
            Self::DelTAtom => from_node(target::parse_del_t_atom(source, state, pos, budget)),
        }
    }
}

#[derive(Clone, Copy)]
pub enum TypeParamRule {
    TypeParams,
    TypeParamSeq,
    TypeParam,
    TypeParamBound,
    TypeParamDefault,
    TypeParamStarredDefault,
}

impl TypeParamRule {
    pub(super) fn parse(
        self,
        source: &[u8],
        state: &mut Parser,
        pos: usize,
        budget: usize,
    ) -> Step<RuleValue> {
        match self {
            Self::TypeParams => {
                from_nodes(type_param::parse_type_params(source, state, pos, budget))
            }
            Self::TypeParamSeq => {
                from_nodes(type_param::parse_type_param_seq(source, state, pos, budget))
            }
            Self::TypeParam => from_node(type_param::parse_type_param(source, state, pos, budget)),
            Self::TypeParamBound => from_node(type_param::parse_type_param_bound(
                source, state, pos, budget,
            )),
            Self::TypeParamDefault => from_node(type_param::parse_type_param_default(
                source, state, pos, budget,
            )),
            Self::TypeParamStarredDefault => from_node(
                type_param::parse_type_param_starred_default(source, state, pos, budget),
            ),
        }
    }
}

impl Rule {
    pub(super) fn parse(
        self,
        source: &[u8],
        state: &mut Parser,
        pos: usize,
        budget: usize,
    ) -> Step<RuleValue> {
        match self {
            Self::Argument(rule) => rule.parse(source, state, pos, budget),
            Self::Compound(rule) => rule.parse(source, state, pos, budget),
            Self::Comprehension(rule) => rule.parse(source, state, pos, budget),
            Self::Definition(rule) => rule.parse(source, state, pos, budget),
            Self::Display(rule) => rule.parse(source, state, pos, budget),
            Self::Expression1(rule) => rule.parse(source, state, pos, budget),
            Self::Expression2(rule) => rule.parse(source, state, pos, budget),
            Self::Import(rule) => rule.parse(source, state, pos, budget),
            Self::Lambda(rule) => rule.parse(source, state, pos, budget),
            Self::Parameter(rule) => rule.parse(source, state, pos, budget),
            Self::Pattern1(rule) => rule.parse(source, state, pos, budget),
            Self::Pattern2(rule) => rule.parse(source, state, pos, budget),
            Self::Statement(rule) => rule.parse(source, state, pos, budget),
            Self::String(rule) => rule.parse(source, state, pos, budget),
            Self::Target(rule) => rule.parse(source, state, pos, budget),
            Self::TypeParam(rule) => rule.parse(source, state, pos, budget),
        }
    }
}
