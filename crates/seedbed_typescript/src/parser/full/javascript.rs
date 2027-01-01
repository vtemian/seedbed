use super::file_name::{basename, suffix};
use super::file_text::{Glyph, units};
use super::{Parser, Request, StageError, Value};
use crate::parser::driver;
use crate::parser::reader::Input;
use crate::parser::rule::Rule;
use crate::scanner::utf8::validate_utf8;
use crate::text::Span;
use crate::token::Mode;

pub mod checked;
pub mod module_syntax;
mod source;

pub use source::{SourceFile, parse_source_file};

#[derive(Clone, Copy)]
pub enum SourceType {
    Script,
    Module,
}

#[derive(Clone, Copy)]
pub enum FileKind {
    Js,
    Mjs,
    Cjs,
    Jsx,
}

impl FileKind {
    #[must_use]
    pub fn source_type(self, default_type: SourceType) -> SourceType {
        match self {
            Self::Js | Self::Jsx => default_type,
            Self::Mjs => SourceType::Module,
            Self::Cjs => SourceType::Script,
        }
    }

    #[must_use]
    pub fn scanner_mode(self) -> Mode {
        match self {
            Self::Jsx => Mode::Tsx,
            Self::Js | Self::Mjs | Self::Cjs => Mode::Ts,
        }
    }
}

fn classify(path: &[Glyph]) -> Option<FileKind> {
    let base = basename(path);
    if suffix(base, b".js") {
        Some(FileKind::Js)
    } else if suffix(base, b".mjs") {
        Some(FileKind::Mjs)
    } else if suffix(base, b".cjs") {
        Some(FileKind::Cjs)
    } else if suffix(base, b".jsx") {
        Some(FileKind::Jsx)
    } else {
        None
    }
}

#[must_use]
pub fn of_name(path: &[u8]) -> Option<FileKind> {
    let Ok(()) = validate_utf8(path, 0) else {
        return None;
    };
    let range = Span {
        start: 0,
        stop: path.len(),
    };
    classify(&units(path, range, true))
}

pub fn probe_incremental(
    src: &[u8],
    state: &mut Parser,
    request: Request,
    rule: Rule,
    source_type: SourceType,
) -> Result<Value, StageError> {
    driver::probe_incremental_input(
        Input {
            src,
            entry: None,
            ahead: None,
            javascript: Some(source_type),
        },
        state,
        request,
        rule,
    )
}

#[cfg(test)]
mod tests {
    use super::SourceType::{Module, Script};
    use super::{FileKind, Mode, SourceType, of_name, probe_incremental};
    use crate::full::{self, Context, Kind, Parser, Request, StageError, Value, file_name};
    use crate::{DelimitedRule, Goal, ItemsRule, NodeRule, ParseError, Rule, TokenKind};

    fn request() -> Request {
        Request {
            pos: 0,
            depth: 96,
            context: Context::root(),
        }
    }

    fn assert_comparisons(mode: Mode, goal: SourceType) {
        let src = b"f<T>(x)";
        let rule = Rule::Node(NodeRule::Expression);
        let mut s = Parser::empty(mode);
        let Ok(Value::Node(n)) = probe_incremental(src, &mut s, request(), rule, goal) else {
            panic!("expected comparisons")
        };
        assert_eq!((n.span.start, n.span.stop), (0, 7));
        let Kind::BinaryExpression(lhs, gt, rhs) = s.node(n.id).unwrap().kind else {
            panic!("expected greater than")
        };
        let left = s.node(lhs).unwrap();
        assert_eq!((left.span.start, left.span.stop), (0, 3));
        let Kind::BinaryExpression(_, lt, _) = left.kind else {
            panic!("expected less than")
        };
        for (id, kind) in [(lt, TokenKind::Less), (gt, TokenKind::Greater)] {
            assert!(matches!(s.node(id).unwrap().kind, Kind::Operator(k) if k == kind));
        }
        assert!(matches!(
            s.node(rhs).unwrap().kind,
            Kind::ParenthesizedExpression(_)
        ));
        assert_eq!(s.log.checkpoint(), 7);
        for i in 0..7 {
            let t = s.log.token(i).unwrap();
            assert_eq!((t.span.start, t.span.stop), (i, i + 1));
            assert!(matches!(t.goal, Goal::Normal));
        }
    }

    #[test]
    fn javascript_compares_where_typescript_calls() {
        let src = b"f<T>(x)";
        let rule = Rule::Node(NodeRule::Expression);
        for mode in [Mode::Ts, Mode::Tsx] {
            assert_comparisons(mode, Script);
            assert_comparisons(mode, Module);
            let mut s = Parser::empty(mode);
            let Ok(Value::Node(n)) = full::probe_incremental(src, &mut s, request(), rule) else {
                panic!("expected a generic call")
            };
            assert!(matches!(
                s.node(n.id).unwrap().kind,
                Kind::CallExpression(..)
            ));
            assert!(matches!(s.log.token(1).unwrap().goal, Goal::TypeDelimiter));
        }
    }

    #[test]
    fn disabled_angles_ignore_lookahead_errors_but_obey_depth_checks() {
        for rule in [
            Rule::Delimited(DelimitedRule::TypeArgumentsInExpression),
            Rule::Delimited(DelimitedRule::TypeArguments),
            Rule::Delimited(DelimitedRule::TypeParameters),
            Rule::Node(NodeRule::TypeAssertion),
        ] {
            let mut s = Parser::empty(Mode::Ts);
            let mut q = request();
            assert!(matches!(
                probe_incremental(b"\xff", &mut s, q, rule, Script),
                Err(StageError::Parse(ParseError::Miss))
            ));
            q.depth = 0;
            assert!(matches!(
                probe_incremental(b"<T>", &mut s, q, rule, Script),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            assert_eq!(s.log.checkpoint(), 0);
        }
    }

    fn assert_no_type_delimiters(s: &Parser) {
        for i in 0..s.log.checkpoint() {
            assert!(!matches!(s.log.token(i).unwrap().goal, Goal::TypeDelimiter));
        }
    }

    fn check_annotation(src: &str, mode: Mode, offset: usize) {
        let bytes = src.as_bytes();
        let rule = Rule::Items(ItemsRule::File);
        let q = Request {
            depth: 128,
            ..request()
        };
        for goal in [Script, Module] {
            let mut s = Parser::empty(mode);
            let result = probe_incremental(bytes, &mut s, q, rule, goal);
            assert!(
                matches!(result, Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset),
                "{src}"
            );
        }
        let mut s = Parser::empty(mode);
        let result = full::probe_incremental(bytes, &mut s, q, rule);
        assert!(matches!(result, Ok(Value::Items(items)) if items.span.stop == bytes.len()));
    }

    #[test]
    fn typed_operands_fail_at_the_required_type_in_javascript() {
        for (src, offset) in [
            ("const 𐐀: T = 1", 11),
            ("let x: T", 6),
            ("function f(x: T){}", 13),
            ("function f(this: T){}", 16),
            ("function f(): T{}", 13),
            ("(x: T)=>x", 3),
            ("(): T => 0", 3),
            ("class C {x:T}", 11),
            ("try{}catch(e:T){}", 13),
            ("x as T", 4),
            ("x satisfies T", 11),
            ("type X = T", 8),
        ] {
            check_annotation(src, Mode::Ts, offset);
            check_annotation(src, Mode::Tsx, offset);
        }
    }

    #[test]
    fn javascript_colons_keep_their_expression_and_binding_roles() {
        let file = Rule::Items(ItemsRule::File);
        for src in [
            "x: y",
            "const {x:y}=o",
            "({x:y})",
            "<A x={c ? (x) : y=>y}/>",
        ] {
            let mut s = Parser::empty(Mode::Tsx);
            let result = probe_incremental(src.as_bytes(), &mut s, request(), file, Module);
            assert!(matches!(result, Ok(Value::Items(items)) if items.span.stop == src.len()));
        }
        let src = b"a ? b ? (x) : y => z : c";
        let mut s = Parser::empty(Mode::Ts);
        let rule = Rule::Node(NodeRule::Expression);
        let Ok(Value::Node(n)) = probe_incremental(src, &mut s, request(), rule, Script) else {
            panic!("expected a nested conditional")
        };
        assert_eq!(n.span.stop, src.len());
        let Kind::ConditionalExpression(_, _, inner, _, _) = s.node(n.id).unwrap().kind else {
            panic!("expected an outer conditional")
        };
        let Kind::ConditionalExpression(_, _, yes, _, no) = s.node(inner).unwrap().kind else {
            panic!("expected an inner conditional")
        };
        assert!(matches!(
            s.node(yes).unwrap().kind,
            Kind::ParenthesizedExpression(_)
        ));
        let arrow = s.node(no).unwrap();
        assert!(matches!(arrow.kind, Kind::SimpleArrow { .. }));
        assert_eq!(arrow.span.start, 14);
    }

    #[test]
    fn jsx_and_optional_calls_exclude_type_arguments() {
        let rule = Rule::Node(NodeRule::Expression);
        for (src, mode, offset) in [
            ("<T>x", Mode::Ts, None),
            ("<T>(x)=>x", Mode::Ts, None),
            ("<A />", Mode::Ts, None),
            ("<T,>(x)=>x", Mode::Tsx, Some(2)),
            ("async <T,>(x)=>x", Mode::Tsx, Some(9)),
            ("<A<T> />", Mode::Tsx, Some(2)),
            ("f?.<T>(x)", Mode::Ts, Some(3)),
        ] {
            let mut s = Parser::empty(mode);
            let result = probe_incremental(src.as_bytes(), &mut s, request(), rule, Script);
            match result {
                Err(StageError::Parse(ParseError::SyntaxError { offset: at })) => {
                    assert_eq!(Some(at), offset);
                    assert_no_type_delimiters(&s);
                }
                Err(StageError::Parse(ParseError::Miss)) => {
                    assert!(offset.is_none());
                    assert_eq!(s.log.checkpoint(), 0);
                }
                _ => panic!("unexpected result for {src}"),
            }
        }
        for src in ["<A />", "f?.(x)", "a<<b>>c", "(x)=>x", "async(x)=>x"] {
            let mut s = Parser::empty(Mode::Tsx);
            let result = probe_incremental(src.as_bytes(), &mut s, request(), rule, Module);
            assert!(matches!(result, Ok(Value::Node(n)) if n.span.stop == src.len()));
        }
    }

    fn assert_private_chain(mode: Mode, goal: SourceType) {
        let rule = Rule::Node(NodeRule::Expression);
        let mut state = Parser::empty(mode);
        let result = probe_incremental(b"o?.#x.#y", &mut state, request(), rule, goal);
        let Ok(Value::Node(parsed)) = result else {
            panic!("expected an optional chain")
        };
        assert_eq!((parsed.span.start, parsed.span.stop), (0, 8));
        let outer = state.node(parsed.id).unwrap();
        let Kind::Optional(head, None, full::Access::Property(y)) = outer.kind else {
            panic!("expected a property continuation")
        };
        let first = state.node(head).unwrap();
        assert_eq!((first.span.start, first.span.stop), (0, 5));
        let Kind::Optional(base, Some(dot), full::Access::Property(x)) = first.kind else {
            panic!("expected a question dot")
        };
        assert!(matches!(state.node(base).unwrap().kind, Kind::Identifier));
        assert!(matches!(
            state.node(dot).unwrap().kind,
            Kind::QuestionDotToken
        ));
        assert_eq!(state.log.checkpoint(), 5);
        for (index, id, start, stop) in [(2, x, 3, 5), (4, y, 6, 8)] {
            let key = state.node(id).unwrap();
            assert!(matches!(key.kind, Kind::PrivateIdentifier));
            assert_eq!((key.span.start, key.span.stop), (start, stop));
            let token = state.log.token(index).unwrap();
            assert!(matches!(token.kind, TokenKind::PrivateIdentifier));
            assert!(matches!(token.goal, Goal::Normal));
            assert_eq!((token.span.start, token.span.stop), (start, stop));
        }
    }

    #[test]
    fn optional_private_names_depend_on_language() {
        let rule = Rule::Node(NodeRule::Expression);
        for mode in [Mode::Ts, Mode::Tsx] {
            assert_private_chain(mode, Script);
            assert_private_chain(mode, Module);
            for (src, at) in [("obj?. /*x*/ #x", 5), ("obj?.a. /*x*/ #x", 7)] {
                let mut s = Parser::empty(mode);
                let result = full::probe_incremental(src.as_bytes(), &mut s, request(), rule);
                assert!(matches!(
                    result,
                    Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == at
                ));
            }
            for (src, at) in [("obj?.  +", 7), ("obj?.a.  +", 9)] {
                let mut s = Parser::empty(mode);
                let result = probe_incremental(src.as_bytes(), &mut s, request(), rule, Script);
                assert!(matches!(
                    result,
                    Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == at
                ));
            }
        }
    }

    fn assert_async_comparison(src: &str, mode: Mode) {
        let rule = Rule::Node(NodeRule::Expression);
        let mut s = Parser::empty(mode);
        let result = probe_incremental(src.as_bytes(), &mut s, request(), rule, Script);
        let Ok(Value::Node(n)) = result else {
            panic!("expected an array")
        };
        assert_eq!(n.span.stop, src.len());
        let Kind::ArrayLiteralExpression(ref items, _) = s.node(n.id).unwrap().kind else {
            panic!("expected an array literal")
        };
        assert_eq!(items.values.len(), 2);
        let first = s.node(items.values[0]).unwrap();
        assert!(matches!(first.kind, Kind::BinaryExpression(..)));
        assert_eq!((first.span.start, first.span.stop), (1, 10));
        assert!(matches!(s.log.token(2).unwrap().kind, TokenKind::Less));
        assert_no_type_delimiters(&s);
    }

    #[test]
    fn async_comparisons_leave_the_comma_for_the_array() {
        for src in ["[async < x, y]", "[async < x, y > (z)]"] {
            assert_async_comparison(src, Mode::Ts);
            assert_async_comparison(src, Mode::Tsx);
        }
    }

    #[test]
    fn jsx_allows_extends_and_a_following_attribute() {
        let rule = Rule::Node(NodeRule::Expression);
        let src = b"<A extends B/>";
        let mut s = Parser::empty(Mode::Tsx);
        let Ok(Value::Node(n)) = probe_incremental(src, &mut s, request(), rule, Module) else {
            panic!("expected JSX")
        };
        assert_eq!(n.span.stop, src.len());
        let Kind::JsxSelfClosingElement(_, None, attrs) = s.node(n.id).unwrap().kind else {
            panic!("expected a self-closing tag")
        };
        let Kind::JsxAttributes(ref list) = s.node(attrs).unwrap().kind else {
            panic!("expected attributes")
        };
        assert_eq!(list.values.len(), 2);
        assert_no_type_delimiters(&s);
        for (text, expected) in [("<A extends B/>", 12), ("[async < x, y]", 13)] {
            let mut tsx = Parser::empty(Mode::Tsx);
            let result = full::probe_incremental(text.as_bytes(), &mut tsx, request(), rule);
            assert!(matches!(
                result,
                Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == expected
            ));
        }
    }

    #[test]
    fn javascript_and_typescript_paths_are_disjoint() {
        assert!(matches!(of_name("lib/π.js".as_bytes()), Some(FileKind::Js)));
        assert!(matches!(of_name(b"dir.ts\\main.mjs"), Some(FileKind::Mjs)));
        assert!(matches!(of_name(b".cjs"), Some(FileKind::Cjs)));
        assert!(matches!(of_name("𐐀.jsx".as_bytes()), Some(FileKind::Jsx)));
        for path in ["a.js", "a.mjs", "a.cjs", "a.jsx"] {
            assert!(file_name::of_name(path.as_bytes()).is_none());
        }
        for path in [
            "a.ts", "a.mts", "a.cts", "a.tsx", "a.d.ts", "a.d.mts", "a.d.cts",
        ] {
            assert!(of_name(path.as_bytes()).is_none());
            assert!(file_name::of_name(path.as_bytes()).is_some());
        }
        for path in ["", "js", "a.JS", "a.js/", "a.jsx\\", "a.js?x", "a.js.bak"] {
            assert!(of_name(path.as_bytes()).is_none());
        }
        assert!(of_name(b"\xff.js").is_none());
        assert!(of_name(b"file.js\xc0\x80").is_none());
    }

    #[test]
    fn module_selection_and_jsx_are_independent() {
        for default in [Script, Module] {
            assert!(matches!(FileKind::Mjs.source_type(default), Module));
            assert!(matches!(FileKind::Cjs.source_type(default), Script));
        }
        for kind in [FileKind::Js, FileKind::Jsx] {
            assert!(matches!(kind.source_type(Script), Script));
            assert!(matches!(kind.source_type(Module), Module));
        }
        for kind in [FileKind::Js, FileKind::Mjs, FileKind::Cjs] {
            assert!(matches!(kind.scanner_mode(), Mode::Ts));
        }
        assert!(matches!(FileKind::Jsx.scanner_mode(), Mode::Tsx));
    }
}
