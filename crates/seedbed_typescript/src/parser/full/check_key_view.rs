use super::check_keys::{Key, Spelling, read};
use super::check_view::{Header, Tag};

pub enum Direct {
    Public(Option<Key>),
    Private(Option<Key>),
    Numeric,
    Computed,
}

#[must_use]
pub fn direct(src: &[u8], info: &Header) -> Direct {
    match info.tag {
        Tag::Identifier => Direct::Public(read(src, info.span, Spelling::Identifier)),
        Tag::StringLiteral => Direct::Public(read(src, info.span, Spelling::Quoted)),
        Tag::NoSubstitutionTemplateLiteral => {
            Direct::Public(read(src, info.span, Spelling::Template))
        }
        Tag::PrivateIdentifier => Direct::Private(read(src, info.span, Spelling::Private)),
        Tag::NumericLiteral => Direct::Numeric,
        Tag::ComputedPropertyName => Direct::Computed,
        _ => Direct::Public(None),
    }
}
