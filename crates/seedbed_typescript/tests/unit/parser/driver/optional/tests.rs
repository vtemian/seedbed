use super::super::{probe_incremental, suspend_declaration};
use crate::full::{Access, Context, Kind, Parser, Request, StageError, Value};
use crate::{AccessRule, ChainRule, Mode, NodeRule, ParseError, Rule};

const LEFT: Rule = Rule::Node(NodeRule::LeftHandSide);
const CHAIN: Rule = Rule::Chain(ChainRule::OptionalChain);
const SUFFIX: Rule = Rule::Access(AccessRule::OptionalSuffix);

fn request() -> Request {
    Request {
        pos: 0,
        depth: 64,
        context: Context::root(),
    }
}

#[test]
fn the_first_suffix_keeps_arguments_and_bracket_cursors() {
    for mode in [Mode::Ts, Mode::Tsx] {
        for text in ["name", "[i]", "(x)", "`a`", "<number>(x)", "<number>`a`"] {
            let mut s = Parser::empty(mode);
            let Ok(Value::Access(item)) =
                probe_incremental(text.as_bytes(), &mut s, request(), SUFFIX)
            else {
                panic!("expected suffix {text}")
            };
            assert_eq!(item.stop, text.len());
            match item.action {
                Access::Property(_) => assert_eq!(text, "name"),
                Access::Element(i) => assert_eq!(s.node(i).unwrap().span.stop, 2),
                Access::Call(types, args) => {
                    assert_eq!(args.values.len(), 1);
                    assert_eq!(types.is_some(), text.starts_with('<'));
                }
                Access::Tagged(types, _) => assert_eq!(types.is_some(), text.starts_with('<')),
                Access::NonNull => panic!("unexpected initial bang"),
            }
        }
    }
}

#[test]
fn a_trailing_bang_group_rolls_back_until_a_real_member_commits_it() {
    for text in ["?.b!!", "?.b!!<number>", "?.b!!<number>`tag`", "?.b!!?.x"] {
        let mut s = Parser::empty(Mode::Tsx);
        let Ok(Value::Chain(c)) = probe_incremental(text.as_bytes(), &mut s, request(), CHAIN)
        else {
            panic!("expected a chain")
        };
        assert_eq!((c.first.stop, c.stop, c.rest.len()), (3, 3, 0));
        assert_eq!(s.log.checkpoint(), 2);
    }
    let text = "?.b!!<number>(x)";
    let mut s = Parser::empty(Mode::Tsx);
    let Ok(Value::Chain(c)) = probe_incremental(text.as_bytes(), &mut s, request(), CHAIN) else {
        panic!("expected a generic member")
    };
    assert_eq!((c.stop, c.rest.len()), (text.len(), 3));
    assert!(matches!(c.rest[0].action, Access::NonNull));
    assert!(matches!(c.rest[1].action, Access::NonNull));
    assert!(matches!(c.rest[2].action, Access::Call(Some(_), _)));
    assert_eq!(s.log.checkpoint(), 10);
}

#[test]
fn only_the_first_link_has_a_question_token() {
    let text = "a?.b!.x(y)[i]`t`";
    let mut s = Parser::empty(Mode::Ts);
    let Ok(Value::Node(n)) = probe_incremental(text.as_bytes(), &mut s, request(), LEFT) else {
        panic!("expected a folded chain")
    };
    let mut id = n.id;
    for stop in [16, 13, 10, 7, 5, 4] {
        let node = s.node(id).unwrap();
        assert_eq!((node.span.start, node.span.stop), (0, stop));
        let Kind::Optional(left, question, _) = node.kind else {
            panic!("expected an optional link")
        };
        assert_eq!(question.is_some(), stop == 4);
        if let Some(q) = question {
            let token = s.node(q).unwrap();
            assert!(matches!(token.kind, Kind::QuestionDotToken));
            assert_eq!((token.span.start, token.span.stop), (1, 3));
        }
        id = left;
    }
    assert!(matches!(s.node(id).unwrap().kind, Kind::Identifier));
}

#[test]
fn chain_syntax_errors_have_grammar_offsets() {
    for (text, offset) in [
        ("a?. /*x*/ #p[ ]", 3),
        ("a?.b. /*x*/ #p[ ]", 5),
        ("f?.<number> ;", 12),
        ("f?.<number>[x]", 3),
        ("x?.", 3),
    ] {
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(text.as_bytes(), &mut s, request(), LEFT),
            Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset
        ));
    }
}

#[test]
fn decorators_accept_only_initial_optional_brackets() {
    let mut q = request();
    q.context.decorator = true;
    let mut s = Parser::empty(Mode::Ts);
    let Ok(Value::Node(n)) = probe_incremental(b"a?.[k][i]", &mut s, q, LEFT) else {
        panic!("expected an optional element")
    };
    assert_eq!(n.span.stop, 6);
    assert!(matches!(
        s.node(n.id).unwrap().kind,
        Kind::Optional(_, Some(_), Access::Element(_))
    ));
}

#[test]
fn pending_after_committed_links_rewinds_the_entire_prefix() {
    let mut s = Parser::empty(Mode::Ts);
    let src = b"p a?.x!!(t=>{class C{}})";
    let mut q = request();
    let id = Rule::Node(NodeRule::IdentifierReference);
    assert!(probe_incremental(src, &mut s, q, id).is_ok());
    q.pos = 1;
    assert!(matches!(
        suspend_declaration(src, &mut s, q, LEFT),
        Err(StageError::Pending(Rule::Node(
            NodeRule::ExportedDeclaration
        )))
    ));
    assert_eq!(s.log.checkpoint(), 1);
}
