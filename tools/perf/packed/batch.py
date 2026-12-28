"""Feed significant tokens straight from the lexer to the owned parser."""

from packed.access import HERE, edit
from packed.scanner import pack_scanner
from packed.screen import screen_tokens

LEX = """    run_batch(source, None, false).map(|(tokens, _, _)| tokens)
}

pub(crate) fn run_batch(
    source: &[u8],
    spare: Option<Vec<Token>>,
    significant_only: bool,
) -> Result<(Vec<Token>, usize, bool), LexError> {
    let mut state = start_state(source, spare, significant_only)?;
"""

PARSE = """    parse_stream(source, tokens, buffers, false, true)
}

// Keep lexical failures separate from parse failures for the tree driver.
pub fn parse_batch(
    source: &[u8],
    buffers: &mut ParseBuffers,
) -> Result<Result<(Tree, usize), ParseError>, crate::error::LexError> {
    let (tokens, count, needs_checks) = crate::lexer::run_batch(source, buffers.tokens.take(), true)?;
    Ok(parse_stream(source, tokens, buffers, true, needs_checks).map(|tree| (tree, count)))
}

fn parse_stream(
    source: &[u8],
    tokens: Vec<Token>,
    buffers: &mut ParseBuffers,
    significant_only: bool,
    needs_checks: bool,
) -> Result<Tree, ParseError> {
    let checked = if needs_checks { check_tokens(source, &tokens) } else { Ok(()) };"""


def batch_lexer(src):
    lexer = src / "lexer.rt"
    init = "    let mut state = start_state(source)?;\n"
    edit(lexer,
         ("    tokens: Vec<Token>,", "    tokens: Vec<Token>,\n    discarded: usize,\n    significant_only: bool,"),
         ("fn start_state(source: &[u8])",
          "fn start_state(source: &[u8], spare: Option<Vec<Token>>, significant_only: bool)"),
         ("tokens: Vec::with_capacity(token_capacity(source.len())),", """discarded: 0,
        significant_only,
        tokens: match spare {
            Some(mut tokens) => {
                tokens.clear();
                tokens
            }
            None => Vec::with_capacity(token_capacity(source.len())),
        },"""),
         ("65_536", "262_144", 4),
         ("assert_eq!(token_capacity(262_144), 262_144);",
          "assert_eq!(token_capacity(262_144), 65_536);\n        assert_eq!(token_capacity(1_048_576), 262_144);"),
         ("    state.tokens.push(Token::new", """    if state.significant_only && !crate::parser::is_significant(kind) {
        state.discarded += 1;
        return;
    }
    state.tokens.push(Token::new"""),
         ("fn finish(source: &[u8], mut state: Lexer) -> Result<Vec<Token>, LexError>",
          "fn finish(source: &[u8], mut state: Lexer) -> Result<(Vec<Token>, usize), LexError>"),
         ("Ok(state.tokens)", "let total = state.tokens.len() + state.discarded;\n    Ok((state.tokens, total))"),
         # Only emit marks a line as having code. Trivia goes through push.
         ("""    push(state, kind, start, end);
    state.pos = end;
    state.line_has_token = true;""", """    state.tokens.push(Token::new(kind, TextRange { start, end }).unwrap());
    state.pos = end;
    state.line_has_token = true;"""),
         (init + "    while state.pos < source.len() {\n        batch_step(",
          LEX + "    while state.pos < source.len() {\n        batch_step("),
         (init, "    let mut state = start_state(source, None, false)?;\n"),
         ("lex_step(source, &mut state)?;\n    }\n    finish(source, state)",
          "lex_step(source, &mut state)?;\n    }\n    finish(source, state).map(|(tokens, _)| tokens)"))


def batch_parser(src):
    edit(src / "lib.rt", ("pub use check::{check,", "pub use check::{check, parse_batch,"))
    edit(src / "parser.rt",
         ("impl ParseBuffers {", """impl ParseBuffers {
    // Large, empty vectors get separate mappings. Only the prefixes used
    // by the parser need physical pages. These are hints, not limits.
    pub fn for_batch() -> ParseBuffers {
        let slots = 262_144;
        ParseBuffers {
            tree: Some(owned_arena(slots, None)),
            tokens: Some(Vec::with_capacity(slots)),
            memo: Some(MemoTable {
                rows: Vec::with_capacity(slots),
                extra: Vec::with_capacity(slots / 32),
            }),
        }
    }
"""),
         ("    pub tree: Option<Tree>,", "    pub tree: Option<Tree>,\n    pub(crate) tokens: Option<Vec<Token>>,"),
         ("ParseBuffers { tree: None, memo: None }", "ParseBuffers { tree: None, memo: None, tokens: None }"),
         ("    let significant = compact_tokens(tokens);", """    start_significant(compact_tokens(tokens), buffers)
}

fn start_significant(significant: Vec<Token>, buffers: &mut ParseBuffers) -> Result<Parser, ParseError>
{"""),
         ("    buffers: &mut ParseBuffers,\n) -> Result<(Tree, bool), ParseError>",
          "    buffers: &mut ParseBuffers,\n    significant_only: bool,\n) -> Result<(Tree, bool), ParseError>"),
         ("    let mut state = start_owned(tokens, buffers)?;",
          """    let mut state = if significant_only {
        start_significant(tokens, buffers)?
    } else {
        start_owned(tokens, buffers)?
    };"""),
         ("    fn filtering_preserves_tokens_in_order_and_checks_the_last_kept_kind() {",
          """    fn owned_and_borrowed_initializers_remove_the_same_trivia() {
        let Ok(tokens) = tokenize(b"# before\\nx # after\\n") else { panic!("lexer"); };
        let Ok(borrowed) = start_parser(&tokens) else { panic!("borrowed"); };
        let mut buffers = super::ParseBuffers::new();
        let Ok(owned) = super::start_owned(tokens, &mut buffers) else { panic!("owned"); };
        assert_eq!(owned.tokens.len(), borrowed.tokens.len());
        assert_eq!(owned.tokens[0].range().start, borrowed.tokens[0].range().start);
    }

    #[test]
    fn filtering_preserves_tokens_in_order_and_checks_the_last_kept_kind() {"""),
         ("            buffers.memo = Some(state.memo);",
          "            buffers.tokens = Some(state.tokens);\n            buffers.memo = Some(state.memo);"))
    check = src / "check.rt"
    start = "    let checked = check_tokens(source, &tokens);"
    edit(check, (start, PARSE),
         ("crate::parser::parse_owned(source, tokens, buffers)?",
          "crate::parser::parse_owned(source, tokens, buffers, significant_only)?"))
    check.write_text(check.read_text() + "\n" + (HERE / "batch_tests.rt").read_text())


def batch(package):
    batch_lexer(package / "src")
    pack_scanner(package / "src")
    batch_parser(package / "src")
    screen_tokens(package / "src")
    edit(package / "examples/projects/driver.rt",
         ("use std::io::{self, BufRead};", "use std::io::{self, BufRead, Read};"),
         ("pub(super) fn run(", "pub(super) const SOURCE_CAPACITY: usize = 2 * 1024 * 1024;\n\npub(super) fn run("),
         ("    for path in io::stdin()", """    let mut source = Vec::with_capacity(SOURCE_CAPACITY);
    for path in io::stdin()"""),
         ("        let source = fs::read(&path)?;", """        if source.len() > SOURCE_CAPACITY {
            source = Vec::with_capacity(SOURCE_CAPACITY);
            std::alloc::release_kept();
        }
        source.clear();
        fs::File::open(&path)?.read_to_end(&mut source)?;"""))
    edit(package / "examples/projects/main.rt",
         ("        return driver::run(move |bytes| seedbed::parse(bytes, &mut buffers));\n",
          (HERE / "reuse.rt").read_text()))
    edit(package / "examples/projects/seedbed.rt",
         ("ParseBuffers, parse_checked_reusing, tokenize_batched", "ParseBuffers, parse_batch"),
         ("""    let tokens = tokenize_batched(bytes).ok()?;
    let count = tokens.len();
    let tree = parse_checked_reusing(bytes, tokens, buffers).ok()?;""",
          "    let (tree, count) = parse_batch(bytes, buffers).ok()?.ok()?;"))
    edit(package / "examples/tree/main.rt",
         ("parse_checked, parse_checked_owned,\n    tokenize, tokenize_batched,",
          "parse_checked, parse_batch,\n    tokenize, ParseBuffers,"),
         ("""    let tokens = if owned {
        tokenize_batched(source)
    } else {
        tokenize(source)
    }
    .map_err(|error| format!("error {}", lex_offset(error)))?;
    let tree = if owned {
        parse_checked_owned(source, tokens)
    } else {""", """    let tree = if owned {
        let mut buffers = ParseBuffers::new();
        parse_batch(source, &mut buffers)
            .map_err(|error| format!("error {}", lex_offset(error)))?
            .map(|(tree, _)| tree)
    } else {
        let tokens = tokenize(source).map_err(|error| format!("error {}", lex_offset(error)))?;"""))
