use std::collections::BTreeSet;

const MASK: u8 = 0x1a;
const RAW_ELEMENTS: [&str; 4] = ["script", "style", "textarea", "title"];
const SCRIPT: &str = "script";
const HTML_COMMENT: (&[u8], &[u8]) = (b"<!--", b"-->");

pub(crate) struct Tag {
    pub(crate) at: usize,
    pub(crate) name: String,
    pub(crate) attributes: Vec<Attribute>,
    pub(crate) content: Option<Content>,
}

pub(crate) struct Attribute {
    pub(crate) at: usize,
    pub(crate) name: String,
    pub(crate) value: Option<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Content {
    pub(crate) blank: bool,
    pub(crate) closed: bool,
}

pub(crate) fn tags(source: &[u8]) -> Vec<Tag> {
    let template = Template::read(source);
    Reader {
        text: &template.markup,
        uncommented: &template.uncommented,
        at: 0,
        unclosed: BTreeSet::new(),
    }
    .tags()
}

struct Template {
    uncommented: Vec<u8>,
    markup: Vec<u8>,
}

#[derive(Clone, Copy)]
enum Piece {
    Note,
    Statement,
    Variable,
}

impl Piece {
    fn opened_by(text: &[u8]) -> Option<Self> {
        match text.get(..2)? {
            b"{#" => Some(Self::Note),
            b"{%" => Some(Self::Statement),
            b"{{" => Some(Self::Variable),
            _ => None,
        }
    }

    fn closer(self) -> &'static [u8] {
        match self {
            Self::Note => b"#}",
            Self::Statement => b"%}",
            Self::Variable => b"}}",
        }
    }
}

#[derive(Default)]
struct Lexer {
    unclosed_until: [usize; 3],
    endless_comment: bool,
}

impl Lexer {
    fn end_of(&mut self, source: &[u8], at: usize, piece: Piece) -> Option<usize> {
        let kind = match piece {
            Piece::Note => 0,
            Piece::Statement => 1,
            Piece::Variable => 2,
        };
        if at < self.unclosed_until[kind] {
            return None;
        }
        let mut here = at + 2;
        while let Some(&byte) = source.get(here) {
            if byte == b'\n' {
                break;
            }
            if source.get(here..)?.starts_with(piece.closer()) {
                return Some(here + 2);
            }
            here += 1;
        }
        self.unclosed_until[kind] = here;
        None
    }

    fn end_of_statement(&mut self, source: &[u8], at: usize) -> Option<usize> {
        let opens = matches!(Piece::opened_by(source.get(at..)?), Some(Piece::Statement));
        opens.then(|| self.end_of(source, at, Piece::Statement))?
    }

    fn end_of_comment(&mut self, source: &[u8], from: usize) -> Option<usize> {
        if self.endless_comment {
            return None;
        }
        let mut at = from;
        while at < source.len() {
            let Some(end) = self.end_of_statement(source, at) else {
                at += 1;
                continue;
            };
            if first_word(source.get(at + 2..end - 2)?) == b"endcomment" {
                return Some(end);
            }
            at = end;
        }
        self.endless_comment = true;
        None
    }
}

impl Template {
    fn read(source: &[u8]) -> Self {
        let mut template = Self {
            uncommented: source.to_vec(),
            markup: source.to_vec(),
        };
        let mut lexer = Lexer::default();
        let mut at = 0;
        while at < source.len() {
            let piece = source.get(at..).and_then(Piece::opened_by);
            let end = piece.and_then(|piece| Some((piece, lexer.end_of(source, at, piece)?)));
            let Some((piece, mut end)) = end else {
                at += 1;
                continue;
            };
            let mut hidden = matches!(piece, Piece::Note);
            let opens_comment = matches!(piece, Piece::Statement)
                && source
                    .get(at + 2..end - 2)
                    .is_some_and(|inside| first_word(inside) == b"comment");
            if opens_comment && let Some(closed) = lexer.end_of_comment(source, end) {
                end = closed;
                hidden = true;
            }
            blank(&mut template.markup, at..end, MASK);
            if hidden {
                blank(&mut template.uncommented, at..end, b' ');
            }
            at = end;
        }
        template
    }
}

fn blank(text: &mut [u8], range: std::ops::Range<usize>, with: u8) {
    let Some(part) = text.get_mut(range) else {
        return;
    };
    for byte in part {
        if !matches!(byte, b'\n' | b'\r') {
            *byte = with;
        }
    }
}

fn first_word(inside: &[u8]) -> &[u8] {
    inside
        .split(u8::is_ascii_whitespace)
        .find(|word| !word.is_empty())
        .unwrap_or_default()
}

fn separates(byte: u8) -> bool {
    byte.is_ascii_whitespace() || byte == MASK
}

fn ends_name(byte: u8) -> bool {
    separates(byte) || matches!(byte, b'/' | b'>')
}

fn lowered(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).to_ascii_lowercase()
}

fn find(text: &[u8], from: usize, wanted: &[u8]) -> Option<usize> {
    let rest = text.get(from..)?;
    let found = rest
        .windows(wanted.len())
        .position(|window| window == wanted)?;
    Some(from + found)
}

struct Reader<'text> {
    text: &'text [u8],
    uncommented: &'text [u8],
    at: usize,
    unclosed: BTreeSet<&'static str>,
}

impl Reader<'_> {
    fn tags(mut self) -> Vec<Tag> {
        let mut tags = Vec::new();
        while let Some(opening) = find(self.text, self.at, b"<") {
            self.at = opening + 1;
            let rest = self.text.get(opening..).unwrap_or_default();
            if rest.starts_with(HTML_COMMENT.0) {
                let end = find(self.text, opening + 2, HTML_COMMENT.1);
                self.at = end.map_or(self.text.len(), |end| end + HTML_COMMENT.1.len());
                continue;
            }
            match rest.get(1) {
                Some(b'!' | b'?') => self.skip_past(b'>'),
                Some(b'/') => self.end_tag(),
                Some(&byte) if byte.is_ascii_alphabetic() || byte == MASK => {
                    tags.push(self.start_tag(opening));
                }
                Some(_) | None => {}
            }
        }
        tags
    }

    fn skip_past(&mut self, wanted: u8) {
        let found = find(self.text, self.at, &[wanted]);
        self.at = found.map_or(self.text.len(), |found| found + 1);
    }

    fn end_tag(&mut self) {
        self.at += 1;
        if self.peek().is_some_and(|byte| byte.is_ascii_alphabetic()) {
            self.name();
            self.attributes();
        } else {
            self.skip_past(b'>');
        }
    }

    fn start_tag(&mut self, opening: usize) -> Tag {
        let name = self.name();
        let attributes = self.attributes();
        let content = self.raw_content(&name);
        Tag {
            at: opening,
            name,
            attributes,
            content,
        }
    }

    fn peek(&self) -> Option<u8> {
        self.text.get(self.at).copied()
    }

    fn skip_while(&mut self, skipped: fn(u8) -> bool) {
        while self.peek().is_some_and(skipped) {
            self.at += 1;
        }
    }

    fn name(&mut self) -> String {
        let from = self.at;
        self.skip_while(|byte| !ends_name(byte));
        lowered(self.text.get(from..self.at).unwrap_or_default())
    }

    fn attributes(&mut self) -> Vec<Attribute> {
        let mut attributes = Vec::new();
        loop {
            self.skip_while(|byte| separates(byte) || byte == b'/');
            match self.peek() {
                None => return attributes,
                Some(b'>') => {
                    self.at += 1;
                    return attributes;
                }
                Some(_) => attributes.push(self.attribute()),
            }
        }
    }

    fn attribute(&mut self) -> Attribute {
        let at = self.at;
        self.at += 1;
        self.skip_while(|byte| !ends_name(byte) && byte != b'=');
        let name = lowered(self.text.get(at..self.at).unwrap_or_default());
        self.skip_while(separates);
        let value = (self.peek() == Some(b'=')).then(|| self.value());
        Attribute { at, name, value }
    }

    fn value(&mut self) -> String {
        self.at += 1;
        self.skip_while(|byte| byte.is_ascii_whitespace());
        let quote = self.peek().filter(|byte| matches!(byte, b'"' | b'\''));
        let from = self.at + usize::from(quote.is_some());
        let end = match quote {
            Some(quote) => find(self.text, from, &[quote]),
            None => self.text.get(from..).and_then(|rest| {
                let length = rest
                    .iter()
                    .position(|byte| byte.is_ascii_whitespace() || *byte == b'>')?;
                Some(from + length)
            }),
        };
        let end = end.unwrap_or(self.text.len());
        self.at = (end + usize::from(quote.is_some())).min(self.text.len());
        String::from_utf8_lossy(self.text.get(from..end).unwrap_or_default()).into_owned()
    }

    fn raw_content(&mut self, name: &str) -> Option<Content> {
        let element = RAW_ELEMENTS.into_iter().find(|element| *element == name)?;
        let from = self.at;
        let closing = self.closing_tag(element);
        let end = closing.unwrap_or(self.text.len());
        if closing.is_some() || element == SCRIPT {
            self.at = end;
        }
        if element != SCRIPT {
            return None;
        }
        let body = self.uncommented.get(from..end).unwrap_or_default();
        Some(Content {
            blank: String::from_utf8_lossy(body).trim().is_empty(),
            closed: closing.is_some(),
        })
    }

    fn closing_tag(&mut self, element: &'static str) -> Option<usize> {
        if self.unclosed.contains(element) {
            return None;
        }
        let mut from = self.at;
        while let Some(found) = find(self.text, from, b"</") {
            let after = found + 2 + element.len();
            let named = self.text.get(found + 2..after);
            let closes = named.is_some_and(|named| named.eq_ignore_ascii_case(element.as_bytes()))
                && self.text.get(after).is_some_and(|byte| ends_name(*byte));
            if closes {
                return Some(found);
            }
            from = found + 2;
        }
        self.unclosed.insert(element);
        None
    }
}

#[cfg(test)]
mod tests {
    use std::time::{Duration, Instant};

    use super::{Content, Tag, tags};

    fn told(tag: &Tag) -> String {
        let attributes: String = tag
            .attributes
            .iter()
            .map(|attribute| match &attribute.value {
                Some(value) => format!(" {}@{}={value:?}", attribute.name, attribute.at),
                None => format!(" {}@{}", attribute.name, attribute.at),
            })
            .collect();
        format!("{}@{}{attributes}", tag.name, tag.at)
    }

    fn read(source: &str) -> Vec<String> {
        tags(source.as_bytes()).iter().map(told).collect()
    }

    fn names(source: &str) -> Vec<String> {
        tags(source.as_bytes())
            .into_iter()
            .map(|tag| tag.name)
            .collect()
    }

    fn content(source: &str) -> Option<Content> {
        tags(source.as_bytes()).first()?.content
    }

    #[test]
    fn reads_names_and_values_in_every_quoting() {
        assert_eq!(
            read(r#"<A HREF='x' b="y" c=z d e = "f"/>"#),
            [r#"a@0 href@3="x" b@12="y" c@18="z" d@22 e@24="f""#]
        );
    }

    #[test]
    fn keeps_a_closing_angle_inside_a_value() {
        assert_eq!(
            read(r#"<p title="a>b" x='<q>'>"#),
            [r#"p@0 title@3="a>b" x@15="<q>""#]
        );
    }

    #[test]
    fn skips_html_comments_and_declarations() {
        assert_eq!(
            names("<!doctype x><!-- <a> --><!--><b><?pi?></c d='<e>'>"),
            ["b"]
        );
        assert_eq!(names("<!-- <a>"), Vec::<String>::new());
        assert_eq!(names("1 < 2 <3 <"), Vec::<String>::new());
    }

    #[test]
    fn blanks_django_syntax_and_keeps_offsets() {
        assert_eq!(
            read("{# <a> #}{% comment 'x' %}\n<b>\n{% endcomment %}<c {% if d %}e{% endif %}>"),
            ["c@47 e@60"]
        );
        assert_eq!(
            read(r#"<a b="{% url "c" %}" d={{ e|f:" >" }} g>"#),
            [format!(
                "a@0 b@3={:?} d@21={:?} g@38",
                "\u{1a}".repeat(13),
                "\u{1a}".repeat(14)
            )]
        );
        assert_eq!(read("<{{ tag }} style=a>"), ["@0 style@11=\"a\""]);
    }

    #[test]
    fn leaves_django_syntax_that_does_not_close_on_its_line() {
        assert_eq!(names("{# <a>\n#} {% comment %} <b>"), ["a", "b"]);
    }

    #[test]
    fn reads_no_tags_in_raw_text() {
        assert_eq!(
            names("<script>a = '<b>';</SCRIPT ><style><c></style><textarea><d></textarea><e>"),
            ["script", "style", "textarea", "e"]
        );
        assert_eq!(names("<textarea><a></textareas>"), ["textarea", "a"]);
        assert_eq!(names("<script></scripts><a>"), ["script"]);
    }

    #[test]
    fn tells_whether_a_script_has_a_body_and_an_end() {
        let told = |blank, closed| Some(Content { blank, closed });
        assert_eq!(content("<script src=a></script>"), told(true, true));
        assert_eq!(content("<script>\r\n {# a #}\n</script>"), told(true, true));
        assert_eq!(content("<script>{% a %}</script>"), told(false, true));
        assert_eq!(content("<script>"), told(true, false));
        assert_eq!(content("<p></p>"), None);
    }

    #[test]
    fn reads_content_of_scripts_only() {
        assert_eq!(content("<title>a</title>"), None);
        assert_eq!(content("<style>a"), None);
        assert_eq!(content("<textarea></textarea>"), None);
    }

    #[test]
    fn reads_many_unclosed_raw_elements_in_linear_time() {
        let began = Instant::now();
        for element in ["<title>", "<style>", "<textarea>", "<script>"] {
            tags(element.repeat(50_000).as_bytes());
        }
        assert!(began.elapsed() < Duration::from_secs(5));
    }
}
