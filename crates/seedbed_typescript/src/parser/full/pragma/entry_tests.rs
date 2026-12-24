use super::entry::{
    Amd, Pragma, Reference, Resolution, parse_amd_directive, parse_pragma,
    parse_reference_directive,
};

fn reference(text: &str) -> Option<Reference> {
    let p = parse_pragma(text.as_bytes());
    assert!(parse_amd_directive(p).is_none());
    parse_reference_directive(p)
}

#[test]
fn one_recognized_directive_across_the_leading_trivia_only() {
    let r = "/// <reference />";
    let m = "/// <amd-module name='M'/>";
    let p = "/// <amd-dependency path='a'/>";
    for src in ["", "/* /// <reference /> */", "x;\n/// <reference />"] {
        assert!(parse_pragma(src.as_bytes()).is_none());
    }
    for text in [[r, m], [r, r], [m, p], [p, r]] {
        assert!(parse_pragma(text.join("\n").as_bytes()).is_none());
    }
    let src = "/// <amd-dependency name='no path'/>\n/// <reference />\nx;\n/// <reference />";
    assert!(matches!(reference(src), Some(Reference::Invalid)));
    assert!(matches!(
        reference("/// <reference />\n/*"),
        Some(Reference::Invalid)
    ));
}

#[test]
fn reference_precedence_and_exact_attribute_values() {
    assert!(matches!(
        reference("/// <reference no-default-lib='true' types='T'/>"),
        Some(Reference::NoDefaultLib)
    ));
    let src =
        "/// <REFERENCE types='π' lib='b' path='p' preserve='true' resolution-mode='import'/>";
    let Some(Reference::Types(span, Resolution::Import, true)) = reference(src) else {
        panic!("types take priority");
    };
    assert_eq!(&src[span.start..span.stop], "π");
    assert!(matches!(
        reference("/// <reference types='' resolution-mode='IMPORT'/>"),
        Some(Reference::Types(_, Resolution::Invalid, false))
    ));
    assert!(matches!(
        reference("/// <reference path='p' LIB='x'/>"),
        Some(Reference::Lib(_, false))
    ));
    assert!(matches!(
        reference("/// <reference path='p' preserve='True'/>"),
        Some(Reference::Path(_, false))
    ));
}

#[test]
fn amd_requires_name_or_path_and_keeps_optional_dependency_name() {
    let src = "/// <amd-module />\n/// <AMD-dependency name='π' path='β'/>";
    let p = parse_pragma(src.as_bytes());
    assert!(parse_reference_directive(p).is_none());
    let Some(Pragma::Amd(range, _)) = p else {
        panic!("expected AMD directive");
    };
    assert_eq!(
        &src[range.start..range.stop],
        "/// <AMD-dependency name='π' path='β'/>"
    );
    let Some(Amd::Dependency(path, Some(name))) = parse_amd_directive(p) else {
        panic!("expected named dependency");
    };
    assert_eq!(&src[path.start..path.stop], "β");
    assert_eq!(&src[name.start..name.stop], "π");
    assert!(matches!(
        parse_amd_directive(parse_pragma(b"/// <amd-module name=''/>")),
        Some(Amd::Module(span)) if span.start == span.stop
    ));
    assert!(matches!(
        parse_amd_directive(parse_pragma(b"/// <amd-dependency path='a'/>")),
        Some(Amd::Dependency(_, None))
    ));
}
