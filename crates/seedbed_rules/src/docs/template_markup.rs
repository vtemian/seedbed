use seedbed_project::{read_file, templates};
use seedbed_python_ast::{LineIndex, Position};

use crate::diagnostic::ProjectDiagnostics;
use crate::docs::markup::{Attribute, Tag, tags};
use crate::rule::{Check, Origin, Rule};
use crate::run::ProjectContext;

const MAIL: &str = "email";
const JSON_LD: &str = "application/ld+json";
const INLINE_SCRIPT: &str = "inline script; move it to a bundle under assets/javascript";
const INLINE_STYLE: &str = "inline style attribute; use a class";
const INLINE_HANDLER: &str =
    "inline event handler attribute; attach it from a bundle under assets/javascript";
const WHOLE_FILE: Position = Position { line: 0, column: 0 };

pub(crate) const TEMPLATE_MARKUP: Rule = Rule {
    name: "template-markup",
    summary: "inline script, style or event handler in a template",
    advice: "templates carry no inline style, script or handler; mail under an email/ folder is not judged",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::Project(check),
};

fn check(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    let listed = match templates(project.root, project.config) {
        Ok(listed) => listed,
        Err(error) => {
            let message = format!("cannot list the templates: {error}");
            found.push_path("pyproject.toml", WHOLE_FILE, message);
            return;
        }
    };
    for path in listed.iter().filter(|path| !is_mail(path)) {
        match read_file(&project.root.join(path)) {
            Ok(source) => check_template(path, &source, found),
            Err(error) => {
                let message = format!("cannot read the template: {error}");
                found.push_path(path, WHOLE_FILE, message);
            }
        }
    }
}

fn is_mail(path: &str) -> bool {
    path.rsplit('/').skip(1).any(|folder| folder == MAIL)
}

fn check_template(path: &str, source: &[u8], found: &mut ProjectDiagnostics) {
    let lines = LineIndex::new(source);
    for tag in tags(source) {
        if is_inline_script(&tag) {
            found.push_path(path, lines.position(tag.at), INLINE_SCRIPT.to_owned());
        }
        for attribute in &tag.attributes {
            if let Some(message) = fault_of(attribute) {
                let position = lines.position(attribute.at);
                found.push_path_named(path, position, &attribute.name, message.to_owned());
            }
        }
    }
}

fn is_inline_script(tag: &Tag) -> bool {
    tag.name == "script"
        && tag
            .content
            .is_some_and(|content| !content.blank || !content.closed)
        && !tag.attributes.iter().any(is_json_ld)
}

fn is_json_ld(attribute: &Attribute) -> bool {
    attribute.name == "type"
        && attribute
            .value
            .as_deref()
            .is_some_and(|value| value.trim().eq_ignore_ascii_case(JSON_LD))
}

fn fault_of(attribute: &Attribute) -> Option<&'static str> {
    attribute.value.as_ref()?;
    if attribute.name == "style" {
        return Some(INLINE_STYLE);
    }
    let event = attribute.name.strip_prefix("on")?;
    let is_handler = !event.is_empty() && event.bytes().all(|byte| byte.is_ascii_alphabetic());
    is_handler.then_some(INLINE_HANDLER)
}
