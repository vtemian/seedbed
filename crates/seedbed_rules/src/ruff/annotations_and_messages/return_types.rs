use crate::diagnostic::Diagnostics;
use crate::ruff::annotations_and_messages::signatures::{self, ReturnGroup};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const CLASS_METHOD_RETURN: Rule = Rule {
    name: "missing-return-type-class-method",
    summary: "a class method without a return annotation",
    advice: "annotate the return type",
    origin: Origin::Ruff("ANN206"),
    exempt_roles: &[],
    check: Check::File(check_class_method),
};

pub(super) const PRIVATE_FUNCTION_RETURN: Rule = Rule {
    name: "missing-return-type-private-function",
    summary: "a private function without a return annotation",
    advice: "annotate the return type",
    origin: Origin::Ruff("ANN202"),
    exempt_roles: &[],
    check: Check::File(check_private_function),
};

pub(super) const SPECIAL_METHOD_RETURN: Rule = Rule {
    name: "missing-return-type-special-method",
    summary: "a special method without a return annotation",
    advice: "annotate the return type",
    origin: Origin::Ruff("ANN204"),
    exempt_roles: &[],
    check: Check::File(check_special_method),
};

pub(super) const STATIC_METHOD_RETURN: Rule = Rule {
    name: "missing-return-type-static-method",
    summary: "a static method without a return annotation",
    advice: "annotate the return type",
    origin: Origin::Ruff("ANN205"),
    exempt_roles: &[],
    check: Check::File(check_static_method),
};

pub(super) const PUBLIC_FUNCTION_RETURN: Rule = Rule {
    name: "missing-return-type-undocumented-public-function",
    summary: "a public function without a return annotation",
    advice: "annotate the return type",
    origin: Origin::Ruff("ANN201"),
    exempt_roles: &[],
    check: Check::File(check_public_function),
};

fn check_class_method(file: &FileContext<'_>, found: &mut Diagnostics) {
    check(file, ReturnGroup::ClassMethod, found);
}

fn check_private_function(file: &FileContext<'_>, found: &mut Diagnostics) {
    check(file, ReturnGroup::Private, found);
}

fn check_special_method(file: &FileContext<'_>, found: &mut Diagnostics) {
    check(file, ReturnGroup::Special, found);
}

fn check_static_method(file: &FileContext<'_>, found: &mut Diagnostics) {
    check(file, ReturnGroup::StaticMethod, found);
}

fn check_public_function(file: &FileContext<'_>, found: &mut Diagnostics) {
    check(file, ReturnGroup::Public, found);
}

fn check(file: &FileContext<'_>, wanted: ReturnGroup, found: &mut Diagnostics) {
    for name in signatures::without_return(file, wanted) {
        let message = format!(
            "{} has no return type annotation",
            file.ast.identifier(name)
        );
        found.push_range(&file.place, name, message);
    }
}
