use super::{Frame, Next, Reply, Step, TypeFrame, failed};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::Request;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::token::{Goal, Mode, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) enum Alternative {
    Tuple,
    Mapped,
    Object,
    Literal,
    Template,
    Keyword,
    Asserts,
    This,
    Query,
    Import,
    All,
    Question,
    Bang,
    Function,
}

fn candidate(q: Request, target: NodeRule, next: Alternative) -> Step {
    Step::Call(
        Rule::Node(target),
        q,
        Frame::Retry(q, Next::TypePrimary(next)),
    )
}

pub(super) fn start(q: Request) -> Step {
    candidate(q, NodeRule::ParenthesizedType, Alternative::Tuple)
}

pub(super) fn retry(q: Request, alt: Alternative) -> Step {
    match alt {
        Alternative::Tuple => candidate(q, NodeRule::TupleType, Alternative::Mapped),
        Alternative::Mapped => candidate(q, NodeRule::MappedType, Alternative::Object),
        Alternative::Object => candidate(q, NodeRule::TypeLiteral, Alternative::Literal),
        Alternative::Literal => candidate(q, NodeRule::LiteralType, Alternative::Template),
        Alternative::Template => candidate(q, NodeRule::TemplateLiteralType, Alternative::Keyword),
        Alternative::Keyword => Step::Call(
            Rule::Node(NodeRule::KeywordType),
            q,
            Frame::Types(Box::new(TypeFrame::Keyword(q))),
        ),
        Alternative::Asserts => candidate(q, NodeRule::AssertsPredicate, Alternative::This),
        Alternative::This => candidate(q, NodeRule::ThisType, Alternative::Query),
        Alternative::Query => candidate(q, NodeRule::TypeQuery, Alternative::Import),
        Alternative::Import => candidate(q, NodeRule::ImportType, Alternative::All),
        Alternative::All => candidate(q, NodeRule::JsdocAllType, Alternative::Question),
        Alternative::Question => candidate(q, NodeRule::JsdocQuestionType, Alternative::Bang),
        Alternative::Bang => candidate(q, NodeRule::JsdocNonNullableType, Alternative::Function),
        Alternative::Function => Step::Call(
            Rule::Node(NodeRule::JsdocFunctionType),
            q,
            Frame::Types(Box::new(TypeFrame::PrimaryReference(q))),
        ),
    }
}

fn predicate(src: Input<'_, '_>, mode: Mode, q: Request) -> Step {
    let item = match scan(src, q.pos, Goal::Normal, mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if item.kind == TokenKind::KwThis {
        candidate(q, NodeRule::TypePredicate, Alternative::Asserts)
    } else {
        retry(q, Alternative::Asserts)
    }
}

pub(super) fn after_keyword(src: Input<'_, '_>, mode: Mode, q: Request, reply: Reply) -> Step {
    match reply {
        Err(StageError::Parse(ParseError::Miss)) => predicate(src, mode, q),
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Step, enter_plain as enter, probe_incremental, resume_plain as resume};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule, TokenKind};
    use core::mem::discriminant;

    const PRIMARY: Rule = Rule::Node(NodeRule::PrimaryType);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                type_probe: true,
                allow_conditional_type: false,
                ..Context::root()
            },
        }
    }

    #[test]
    fn child_exhaustion_precedes_scanning_and_errors_stop_retry() {
        let mut s = Parser::empty(Mode::Tsx);
        assert!(matches!(
            probe_incremental(b"/*", &mut s, request(1), PRIMARY),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert!(matches!(
            probe_incremental(b"/*", &mut s, request(2), PRIMARY),
            Err(StageError::Parse(ParseError::Lexical(_)))
        ));
        let Ok(Value::Node(n)) = probe_incremental(b"(T)", &mut s, request(64), PRIMARY) else {
            panic!("expected a grouped reference")
        };
        assert_eq!((n.span.stop, s.log.checkpoint()), (3, 3));
    }

    fn check_primary_types(mode: Mode) {
        for text in [" number", " boolean", " false", " -1"] {
            let src = text.as_bytes();
            let mut s = Parser::empty(mode);
            let Ok(Value::Node(n)) = probe_incremental(src, &mut s, request(2), PRIMARY) else {
                panic!("expected a primary type")
            };
            assert_eq!((n.span.start, n.span.stop), (1, src.len()));
            let node = s.node(n.id).unwrap();
            assert!(node.context.type_probe && !node.context.allow_conditional_type);
            match text {
                " number" => {
                    assert!(matches!(node.kind, Kind::KeywordType(TokenKind::KwNumber)));
                }
                " boolean" => {
                    assert!(matches!(node.kind, Kind::KeywordType(TokenKind::KwBoolean)));
                }
                _ => assert!(matches!(node.kind, Kind::LiteralType(_))),
            }
            assert_eq!(s.log.checkpoint(), if text == " -1" { 2 } else { 1 });
        }
        for text in ["this", "this\nis number", "this is number", "asserts x"] {
            let mut s = Parser::empty(mode);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, request(2), PRIMARY),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            let mut s = Parser::empty(mode);
            let Ok(Value::Node(n)) =
                probe_incremental(text.as_bytes(), &mut s, request(64), PRIMARY)
            else {
                panic!("expected a this type or predicate")
            };
            if text == "this" || text.contains('\n') {
                assert!(matches!(s.node(n.id).unwrap().kind, Kind::ThisType));
                assert_eq!((n.span.stop, s.log.checkpoint()), (4, 1));
            } else {
                assert!(matches!(
                    s.node(n.id).unwrap().kind,
                    Kind::TypePredicate { .. }
                ));
                assert_eq!(n.span.stop, text.len());
            }
        }
        let mut s = Parser::empty(mode);
        let Ok(Value::Node(n)) =
            probe_incremental(b"typeof f<number>", &mut s, request(64), PRIMARY)
        else {
            panic!("expected a type query")
        };
        assert!(matches!(
            s.node(n.id).unwrap().kind,
            Kind::TypeQuery(_, Some(_))
        ));
        assert_eq!((n.span.stop, s.log.checkpoint()), (16, 5));
        for text in ["import('m').X", "typeof import('m').X", "*"] {
            let mut s = Parser::empty(mode);
            let Ok(Value::Node(n)) =
                probe_incremental(text.as_bytes(), &mut s, request(64), PRIMARY)
            else {
                panic!("expected {text}")
            };
            let node = s.node(n.id).unwrap();
            assert_eq!(n.span.stop, text.len());
            match text {
                "*" => assert!(matches!(node.kind, Kind::JsDocAllType)),
                "import('m').X" => assert!(matches!(node.kind, Kind::ImportType { .. })),
                _ => assert!(matches!(node.kind, Kind::TypeOfImport(_))),
            }
        }
        for text in ["number.member", "T"] {
            let mut s = Parser::empty(mode);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, request(2), PRIMARY),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            let mut s = Parser::empty(mode);
            let Ok(Value::Node(n)) =
                probe_incremental(text.as_bytes(), &mut s, request(64), PRIMARY)
            else {
                panic!("expected a type reference")
            };
            assert!(matches!(
                s.node(n.id).unwrap().kind,
                Kind::TypeReference(..)
            ));
            assert_eq!(n.span.stop, text.len());
        }
    }

    #[test]
    fn keyword_and_literal_types_follow_the_compound_misses() {
        check_primary_types(Mode::Ts);
        check_primary_types(Mode::Tsx);
    }

    fn check_predicate_path(text: &str, this: bool) {
        let mut s = Parser::empty(Mode::Ts);
        let mut q = request(3);
        q.pos = 1;
        let src = text.as_bytes();
        let mut next = enter(src, &mut s, q, PRIMARY);
        for expected in [
            NodeRule::ParenthesizedType,
            NodeRule::TupleType,
            NodeRule::MappedType,
            NodeRule::TypeLiteral,
            NodeRule::LiteralType,
            NodeRule::TemplateLiteralType,
            NodeRule::KeywordType,
            NodeRule::TypePredicate,
            NodeRule::AssertsPredicate,
            NodeRule::ThisType,
            NodeRule::TypeQuery,
            NodeRule::ImportType,
            NodeRule::JsdocAllType,
            NodeRule::JsdocQuestionType,
            NodeRule::JsdocNonNullableType,
            NodeRule::JsdocFunctionType,
        ] {
            if !this && matches!(expected, NodeRule::TypePredicate) {
                continue;
            }
            let Step::Call(Rule::Node(k), child, frame) = next else {
                panic!("expected another primary type alternative")
            };
            assert_eq!(discriminant(&k), discriminant(&expected));
            assert_eq!((child.pos, child.depth), (1, 2));
            assert!(child.context.type_probe && !child.context.allow_conditional_type);
            next = resume(src, &mut s, frame, Err(StageError::Parse(ParseError::Miss)));
        }
        if this {
            assert!(matches!(
                next,
                Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                    offset: 2
                })))
            ));
        } else {
            assert!(matches!(
                next,
                Step::Call(Rule::Node(NodeRule::TypeReference), _, _)
            ));
        }
        assert_eq!(s.log.checkpoint(), 0);
    }

    #[test]
    fn guarded_predicate_and_suffix_reuse_the_original_request() {
        check_predicate_path("p this is T", true);
        check_predicate_path("p T", false);
    }
}
