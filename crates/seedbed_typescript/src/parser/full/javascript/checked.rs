use super::{FileKind, SourceFile, SourceType, module_syntax, parse_source_file};
use crate::check::class_private::scope;
use crate::check::directives::strict_parameter;
use crate::check::flow::{check_control_flow, check_switch, check_throw};
use crate::check::jump::duplicate_in_scope;
use crate::check::object_check::private_name;
use crate::check::operator::deletion;
use crate::check::private_check::check_private_check;
use crate::check::strict_names::{check_strict_names_in, strict_delete};
use crate::parser::full::check_stack::{
    Cursor, Edge, Handle, Issue, Limit, Progress, Stack, View, earlier, walk,
};
use crate::parser::full::check_view::{Header, header, next};
use crate::parser::full::checked::{self as shared, record};
use crate::parser::full::{StageError, source_file};

pub const PRIVATE_SCOPE: usize = 360;

pub enum Error {
    File(StageError),
    Capacity,
    Violation(Issue),
}

fn flow(
    src: &[u8],
    file: &source_file::SourceFile,
    node: Handle,
    info: &Header,
    path: &Stack,
) -> Option<Issue> {
    let control = check_control_flow(src, file, node, path);
    let jumps = control.jumps;
    let returns = control.returns;
    let duplicate = check_switch(src, file, node, info);
    let line = check_throw(file, node, info);
    let best = record(None, shared::UNBOUND_BREAK, jumps.unbound_break);
    let best = record(best, shared::UNBOUND_CONTINUE, jumps.unbound_continue);
    let best = record(best, shared::CROSS_FUNCTION, jumps.crossing);
    let best = record(best, shared::BREAK_TARGET, jumps.break_target);
    let best = record(best, shared::CONTINUE_TARGET, jumps.continue_target);
    let best = record(best, shared::DUPLICATE_DEFAULT, duplicate);
    let best = record(best, shared::THROW_LINE_BREAK, line);
    let best = record(best, shared::RETURN_OUTSIDE, returns.outside);
    record(best, shared::STATIC_RETURN, returns.in_static)
}

fn is_module(goal: SourceType) -> bool {
    matches!(goal, SourceType::Module)
}

fn strict_names(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    info: &Header,
    path: &Stack,
) -> Option<Issue> {
    let context = (path, is_module(file.source_type()));
    let hits = check_strict_names_in(src, &file.storage, node, info, context);
    let private = deletion(src, &file.storage, (node, info.tag), path, true);
    let best = record(None, shared::STRICT_RESTRICTED, hits.restricted);
    let best = record(best, shared::STRICT_WITH, hits.with_statement);
    let best = record(best, shared::OPERATOR_DELETE_PRIVATE, private);
    let name = strict_delete(src, &file.storage, node, info, context);
    record(best, shared::STRICT_DELETE, name)
}

fn private_names(
    src: &[u8],
    file: &source_file::SourceFile,
    node: Handle,
    info: &Header,
    path: &Stack,
) -> Option<Issue> {
    let hits = check_private_check(src, file, node, info, path);
    let key = private_name(file, info, path);
    let best = record(None, shared::PRIVATE_RESERVED, hits.reserved);
    let best = record(best, shared::PRIVATE_OUTSIDE, hits.outside);
    let best = record(best, shared::PRIVATE_MISPLACED, hits.misplaced);
    record(best, shared::OBJECT_PRIVATE, key)
}

struct Suite<'a> {
    src: &'a [u8],
    file: &'a SourceFile,
}

impl View for Suite<'_> {
    fn next(&self, parent: Handle, cursor: Cursor) -> Option<Edge> {
        next(&self.file.storage, parent, cursor)
    }

    fn visit(&self, node: Handle, path: &Stack, progress: Progress) -> Progress {
        let file = &self.file.storage;
        let Some(info) = header(file, node) else {
            return progress;
        };
        let control = flow(self.src, file, node, &info, path);
        let label = duplicate_in_scope(self.src, file, node, path, true);
        let control = record(control, shared::DUPLICATE_LABEL, label);
        let parameter = strict_parameter(self.src, file, node, &info, path);
        let syntax = record(control, shared::DIRECTIVE_PARAMETER, parameter);
        let names = strict_names(self.src, self.file, node, &info, path);
        let syntax = earlier(syntax, names);
        let private = private_names(self.src, file, node, &info, path);
        let syntax = earlier(syntax, private);
        let binding = scope::violation(self.src, file, &info, path);
        let syntax = record(syntax, PRIVATE_SCOPE, binding);
        let declaration = module_syntax::issue(file, node, &info);
        Progress {
            best: earlier(progress.best, earlier(syntax, declaration)),
            memo: progress.memo,
        }
    }
}

pub fn read(
    src: &[u8],
    kind: FileKind,
    default_type: SourceType,
    depth: usize,
    limit: usize,
) -> Result<SourceFile, Error> {
    let file = match parse_source_file(src, kind, default_type, depth) {
        Ok(file) => file,
        Err(error) => return Err(Error::File(error)),
    };
    let view = Suite { src, file: &file };
    match walk(&view, limit) {
        Ok(None) => Ok(file),
        Ok(Some(issue)) => Err(Error::Violation(issue)),
        Err(Limit::Capacity) => Err(Error::Capacity),
    }
}

#[cfg(test)]
mod tests {
    use super::FileKind::{Cjs, Js, Jsx, Mjs};
    use super::SourceType::{Module, Script};
    use super::{Error, FileKind, StageError, module_syntax, read};
    use crate::full::{self, Kind};
    use crate::{LexError, ParseError};

    fn violation(src: &str, kind: FileKind) -> (usize, usize, usize) {
        let Err(Error::Violation(hit)) = read(src.as_bytes(), kind, Module, 128, 128) else {
            panic!("expected a violation for {src}")
        };
        (hit.priority, hit.span.start, hit.span.stop)
    }

    #[test]
    fn module_strictness_does_not_require_imports_or_exports() {
        for (src, priority, start, stop) in [
            ("var eval;", 4, 4, 8),
            ("var {x:arguments}=o", 4, 7, 16),
            ("function f(arguments){}", 4, 11, 20),
            ("arguments+=1", 4, 0, 9),
            ("π;with(x){}", 5, 3, 7),
            ("delete x", 6, 7, 8),
        ] {
            for kind in [Js, Jsx, Mjs] {
                assert_eq!(violation(src, kind), (priority, start, stop), "{src}");
            }
            for kind in [Js, Jsx, Cjs] {
                assert!(read(src.as_bytes(), kind, Script, 128, 128).is_ok());
            }
            assert!(read(src.as_bytes(), Cjs, Module, 128, 128).is_ok());
            assert!(matches!(
                read(src.as_bytes(), Mjs, Script, 128, 128),
                Err(Error::Violation(_))
            ));
        }
        assert_eq!(violation("with(x){};break;", Mjs), (5, 0, 4));
        assert!(matches!(
            read(b"with(x){}}", Mjs, Script, 128, 128),
            Err(Error::File(StageError::Parse(ParseError::SyntaxError {
                offset: 9
            })))
        ));
    }

    #[test]
    fn strict_code_in_scripts_reports_the_identifier_or_keyword() {
        for (src, priority, start, stop) in [
            ("'use strict';var ev\\u0061l", 4, 17, 26),
            ("'use strict';eval++", 4, 13, 17),
            ("class C{m(){with(x){}}}", 5, 12, 16),
            ("function f(){'use strict';delete x}", 6, 33, 34),
            ("'use strict';delete π", 6, 20, 22),
        ] {
            assert_eq!(violation(src, Cjs), (priority, start, stop), "{src}");
        }
        for src in ["'use \\x73trict';with(x){}", "{'use strict';delete x}"] {
            assert!(read(src.as_bytes(), Js, Script, 128, 128).is_ok());
        }
    }

    #[test]
    fn strict_javascript_allows_properties_values_and_labelled_var() {
        for src in [
            "const {eval:x}=o;o.arguments=x",
            "delete 0;delete o.x;delete o[x]",
            "'use strict';L:var x;",
        ] {
            assert!(read(src.as_bytes(), Mjs, Script, 128, 128).is_ok());
        }
        assert!(read(b"<A eval={o.arguments}/>", Jsx, Module, 128, 128).is_ok());
    }

    #[test]
    fn deletion_looks_through_parentheses_in_strict_code() {
        assert_eq!(violation("delete (((x)))", Mjs), (6, 10, 11));
        assert_eq!(violation("'use strict';delete ((π))", Cjs), (6, 22, 24));
        assert_eq!(violation("<A>{delete (x)}</A>", Jsx), (6, 12, 13));
        assert!(read(b"delete (((x)))", Cjs, Module, 128, 128).is_ok());
        for src in ["delete ((x,y))", "delete (x?.a);delete (x).a"] {
            assert!(read(src.as_bytes(), Js, Module, 128, 128).is_ok());
        }
        for kind in [full::FileKind::Ts, full::FileKind::Tsx] {
            let Err(full::checked::Error::Violation(hit)) =
                full::checked::read(b"delete (((x)))", kind, 128, 128)
            else {
                panic!("expected the TypeScript operand restriction")
            };
            assert_eq!(hit.priority, 34);
            assert_eq!((hit.span.start, hit.span.stop), (10, 11));
        }
    }

    #[test]
    fn deletion_of_a_private_field_marks_only_the_final_access() {
        for (src, start, stop) in [
            ("class C{#x;m(){delete this.#x}}", 22, 29),
            ("class C{#x;m(){delete ((this.#x))}}", 24, 31),
            ("class C{#x;m(o){delete (o.#x)}}", 24, 28),
        ] {
            for kind in [Js, Jsx, Mjs, Cjs] {
                assert_eq!(violation(src, kind), (35, start, stop), "{src}");
            }
        }
        let src = b"class C{#x;m(){delete this.#x.a}}";
        assert!(read(src, Js, Script, 128, 128).is_ok());
    }

    #[test]
    fn optional_private_reads_and_calls_parse_before_deletion_checks() {
        for (src, kind) in [
            ("class C{#x;m(o){return o?.#x()}}", Mjs),
            ("class C{#x;m(o){return o?.a. /*x*/ #x}}", Cjs),
            ("class C{#x;m(o){return <A>{o?.#x}</A>}}", Jsx),
            ("class C{#x;m(){delete this?.#x.a}}", Js),
        ] {
            assert!(read(src.as_bytes(), kind, Script, 128, 128).is_ok());
        }
        let direct = "class C{#x;m(){delete this?.#x}}";
        let grouped = "class C{#x;m(){delete (this?.a.#x)}}";
        assert_eq!(violation(direct, Js), (35, 22, 30));
        assert_eq!(violation(grouped, Jsx), (35, 23, 33));
    }

    #[test]
    fn private_names_report_the_earliest_violation_then_the_lowest_priority() {
        for (src, priority, start, stop) in [
            ("class C{#constructor;}", 39, 8, 20),
            ("class C{#\\u0063onstructor;}", 39, 8, 25),
            ("o.#constructor", 39, 2, 14),
            ("({#constructor:1})", 39, 2, 14),
            ("o?.#x", 40, 3, 5),
            ("o.#x;class C{#constructor;}", 40, 2, 4),
            ("#x in o", 40, 0, 2),
            ("class C{#x;m(){return #x;}}", 41, 22, 24),
            ("class C{#x;m(){return o[#x]}}", 41, 24, 26),
            ("class C{#x;m(){return (#x) in o}}", 41, 23, 25),
            ("({#x:1})", 63, 2, 4),
            ("delete o?.#x", 35, 7, 12),
        ] {
            for kind in [Js, Jsx, Cjs, Mjs] {
                assert_eq!(violation(src, kind), (priority, start, stop), "{src}");
            }
        }
        assert_eq!(violation("<A>{o?.#π}</A>", Jsx), (40, 7, 10));
        assert!(matches!(
            read(b"o.#x;}", Js, Script, 128, 128),
            Err(Error::File(StageError::Parse(ParseError::SyntaxError {
                offset: 5
            })))
        ));
    }

    #[test]
    fn private_members_allow_direct_access_and_brand_checks() {
        for src in [
            "class C{#x;m(o){return #x in o}}",
            "class C{m(o){return o?.#x} #\\u0078}",
            "class C{#x;m(o){return ({[#x in o]:o?.#x,...o.#x})}}",
        ] {
            for kind in [Js, Jsx, Cjs, Mjs] {
                assert!(
                    read(src.as_bytes(), kind, Script, 128, 128).is_ok(),
                    "{src}"
                );
            }
        }
        let src = b"class C{#x;m(o){return <A p={#x in o}>{o?.#x}</A>}}";
        assert!(read(src, Jsx, Module, 128, 128).is_ok());
        for kind in [full::FileKind::Ts, full::FileKind::Tsx] {
            let Err(full::checked::Error::Violation(hit)) =
                full::checked::read(b"o.#x", kind, 128, 128)
            else {
                panic!("expected the TypeScript private name restriction")
            };
            assert_eq!(hit.priority, 40);
            assert_eq!((hit.span.start, hit.span.stop), (2, 4));
        }
    }

    #[test]
    fn private_access_requires_a_visible_declaration_and_a_valid_base() {
        for (src, start, stop) in [
            ("class C{m(){return this.#π}}", 24, 27),
            ("class C{m(o){return #x in o}}", 20, 22),
            ("class C{#x;m(){return this?.#y}}", 28, 30),
            ("class C extends o.#x {#x}", 18, 20),
            ("class C{m(){class D{#x}return this.#x}}", 35, 37),
            ("class C{#x;m(){return super.#x}}", 28, 30),
            ("class C{#x;m(o){for(#x in o);}}", 20, 22),
            ("class C{m(){return this.#x}}break;", 24, 26),
        ] {
            for kind in [Js, Jsx, Cjs, Mjs] {
                assert_eq!(violation(src, kind), (360, start, stop), "{src}");
            }
        }
        let src = b"class C{m(){return this.#x}}";
        for kind in [full::FileKind::Ts, full::FileKind::Tsx] {
            assert!(full::checked::read(src, kind, 128, 128).is_ok());
        }
    }

    #[test]
    fn private_names_in_scope_include_later_members_and_enclosing_classes() {
        for src in [
            "class C{static{this.#x}static #x}",
            "class C{[o.#x](){} #x}",
            "class C{m(){return this.#\\u0078} #x(){}}",
            "class C{get #x(){}m(){return super.x.#x}}",
            "class C{set #x(v){}m(o){return #x in o}}",
            "class C{#x;m(o){return function(){return o.#x}}}",
            "class C{#x;m(o){return class {m(){return #x in o}}}}",
            "class C{#x;m(o){return class extends o.#x {}}}",
        ] {
            for kind in [Js, Jsx, Cjs, Mjs] {
                assert!(
                    read(src.as_bytes(), kind, Script, 128, 128).is_ok(),
                    "{src}"
                );
            }
        }
    }

    #[test]
    fn a_use_strict_directive_requires_simple_parameters() {
        for (src, start, stop) in [
            ("function f(a = 0) { 'use strict'; }", 11, 16),
            ("function f(a, ...xs){ 'other'; \"use strict\"; }", 14, 19),
            ("function* g({x}){ 'use strict' }", 12, 15),
            ("async ([x])=>{ 'use strict' }", 7, 10),
            ("(x=0)=>{ 'use strict'; throw\nx }", 1, 4),
            ("({m({x}){ 'use strict' }})", 4, 7),
            ("class C{set x([v]){'use strict'}}", 14, 17),
            ("function π(a=1,b=2){'use \\x73trict';'use strict'}", 12, 15),
        ] {
            for kind in [Js, Jsx, Cjs, Mjs] {
                assert_eq!(violation(src, kind), (0, start, stop), "{src}");
            }
        }
    }

    #[test]
    fn only_a_raw_directive_in_the_function_prologue_counts() {
        for src in [
            "function f(a){'use strict'}",
            "function f(a=0){'use \\x73trict'}",
            "function f(...xs){'use \\\nstrict'}",
            "function f(...xs){;'use strict'}",
            "function f([x]){('use strict')}",
            "({m(x=1){'use strict' + x}})",
            "({x})=>'use strict'",
            "'use strict';function f(a=0){}",
            "class C{m(a=0){}}",
        ] {
            for kind in [Js, Jsx, Cjs, Mjs] {
                assert!(
                    read(src.as_bytes(), kind, Script, 128, 128).is_ok(),
                    "{src}"
                );
            }
        }
        for kind in [full::FileKind::Ts, full::FileKind::Tsx] {
            let src = b"function f(a=0){'use \\x73trict'}";
            let Err(full::checked::Error::Violation(hit)) =
                full::checked::read(src, kind, 128, 128)
            else {
                panic!("expected the TypeScript parameter restriction")
            };
            assert_eq!(hit.priority, 0);
            assert_eq!((hit.span.start, hit.span.stop), (11, 14));
        }
    }

    #[test]
    fn flow_errors_cover_the_offending_utf8_range() {
        for (src, priority, start, stop) in [
            ("break;", 8, 0, 6),
            ("continue;", 9, 0, 9),
            ("while(x){function f(){break;}}", 10, 22, 28),
            ("π:{π:;}", 11, 4, 6),
            ("x:{\\u0078:;}", 11, 3, 9),
            ("a:{class C{static{a:{a:;}}}}", 11, 21, 22),
            ("break done;", 12, 0, 11),
            ("a:{continue a;}", 13, 3, 14),
            ("switch(x){default:default /*x*/ : y;}", 14, 18, 33),
            ("π;throw/*\n*/x", 15, 8, 8),
            ("return x;", 16, 0, 6),
            ("class C{static{return;}}", 17, 15, 21),
            ("import type X from 'm';break;", 352, 0, 23),
            ("break;import type X from 'm'", 8, 0, 6),
        ] {
            for kind in [Js, Jsx, Cjs, Mjs] {
                assert_eq!(violation(src, kind), (priority, start, stop), "{src}");
            }
        }
    }

    #[test]
    fn labels_loops_and_function_bodies_allow_local_jumps() {
        for src in [
            "a:b:while(x){continue a;break b;}",
            "a:;a:;",
            "a:{function f(){a:;}}",
            "a:{class C{static{a:;}}}",
            "while(x){continue;break;}",
            "switch(x){default:break;case 0:}",
            "throw x",
            "class C{static{()=>{return;}}}",
            "class C{set x(v){return v;}}",
        ] {
            for kind in [Js, Jsx, Cjs, Mjs] {
                assert!(
                    read(src.as_bytes(), kind, Script, 128, 128).is_ok(),
                    "{src}"
                );
            }
        }
        assert!(read(b"throw <A/>", Jsx, Module, 128, 128).is_ok());
        for kind in [full::FileKind::Ts, full::FileKind::Tsx] {
            let src = b"class C{set x(v){return v;}}";
            let Err(full::checked::Error::Violation(hit)) =
                full::checked::read(src, kind, 128, 128)
            else {
                panic!("expected the TypeScript setter restriction")
            };
            assert_eq!(hit.priority, 18);
        }
    }

    #[test]
    fn static_blocks_retain_the_typescript_label_check() {
        let src = b"a:{class C{static{a:;}}}";
        for kind in [full::FileKind::Ts, full::FileKind::Tsx] {
            let Err(full::checked::Error::Violation(hit)) =
                full::checked::read(src, kind, 128, 128)
            else {
                panic!("expected the TypeScript label restriction")
            };
            assert_eq!(hit.priority, 11);
            assert_eq!((hit.span.start, hit.span.stop), (18, 19));
        }
    }

    #[test]
    fn parse_failures_precede_later_violations() {
        let error = read(b"import type X from 'm';}", Js, Module, 128, 0);
        assert!(matches!(
            error,
            Err(Error::File(StageError::Parse(ParseError::SyntaxError {
                offset: 23
            })))
        ));
        let error = read(b"import type X from 'm'\xff", Jsx, Module, 0, 0);
        assert!(matches!(
            error,
            Err(Error::File(StageError::Parse(ParseError::Lexical(
                LexError::InvalidUtf8 { offset: 22 }
            ))))
        ));
    }

    #[test]
    fn type_only_import_has_a_complete_range() {
        let src = b"import type X from 'm'";
        for kind in [Js, Jsx, Mjs] {
            let Err(Error::Violation(issue)) = read(src, kind, Module, 128, 3) else {
                panic!("expected the type-only import")
            };
            assert_eq!(issue.priority, module_syntax::IMPORT_TYPE);
            assert_eq!((issue.span.start, issue.span.stop), (0, src.len()));
            assert!(matches!(
                read(src, kind, Module, 128, 2),
                Err(Error::Capacity)
            ));
            assert!(matches!(
                read(src, kind, Module, 0, 3),
                Err(Error::File(StageError::Parse(ParseError::Exhausted)))
            ));
        }
        for kind in [full::FileKind::Ts, full::FileKind::Tsx] {
            assert!(full::checked::read(src, kind, 128, 128).is_ok());
        }
    }

    #[test]
    fn a_value_import_preserves_the_file_and_trace() {
        let src = b"import type from 'm'";
        let Ok(file) = read(src, Mjs, Script, 128, 3) else {
            panic!("expected the binding named type")
        };
        assert!(matches!(file.kind(), Mjs));
        assert!(matches!(file.source_type(), Module));
        let id = file.statements().values[0];
        assert!(matches!(
            file.node(id).unwrap().kind,
            Kind::ImportDeclaration(..)
        ));
        assert_eq!(file.trace().checkpoint(), 5);
        assert_eq!(file.eof().start, src.len());
    }
}
