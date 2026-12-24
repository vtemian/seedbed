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
    if matches!(info.tag, Tag::Identifier) {
        Direct::Public(read(src, info.span, Spelling::Identifier))
    } else if matches!(info.tag, Tag::StringLiteral) {
        Direct::Public(read(src, info.span, Spelling::Quoted))
    } else if matches!(info.tag, Tag::NoSubstitutionTemplateLiteral) {
        Direct::Public(read(src, info.span, Spelling::Template))
    } else if matches!(info.tag, Tag::PrivateIdentifier) {
        Direct::Private(read(src, info.span, Spelling::Private))
    } else if matches!(info.tag, Tag::NumericLiteral) {
        Direct::Numeric
    } else if matches!(info.tag, Tag::ComputedPropertyName) {
        Direct::Computed
    } else {
        Direct::Public(None)
    }
}
