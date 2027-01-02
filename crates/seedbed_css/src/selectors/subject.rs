use crate::CssPseudo as P;
use CssSubject as S;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CssSubject {
    Real,
    Generated,
    Letter,
    Search,
    Backed,
    Leaf,
}

fn form(role: P, double: bool, functional: bool, real_only: bool) -> bool {
    match role {
        P::Action | P::Ordinary | P::Current => !functional && !double,
        P::Direction
        | P::Language
        | P::NthChild
        | P::NthType
        | P::Relational
        | P::Negation
        | P::Forgiving => functional && !double,
        P::Generated | P::FirstLine | P::FirstLetter => !functional && !real_only,
        P::Highlight => double && functional && !real_only,
        P::Element | P::Marker | P::Punctuation | P::SearchText | P::Backed => {
            double && !functional && !real_only
        }
    }
}

fn on_element(subject: S, role: P) -> Option<S> {
    match role {
        P::Ordinary
        | P::Action
        | P::Forgiving
        | P::Negation
        | P::Relational
        | P::Direction
        | P::Language
        | P::NthChild
        | P::NthType => Some(subject),
        P::Current | P::Punctuation => None,
        P::Generated => Some(S::Generated),
        P::FirstLetter => Some(S::Letter),
        P::SearchText => Some(S::Search),
        P::Backed => Some(S::Backed),
        P::FirstLine | P::Element | P::Marker | P::Highlight => Some(S::Leaf),
    }
}

fn follow(subject: S, role: P) -> Option<S> {
    if matches!(role, P::Action | P::Forgiving | P::Negation) {
        return Some(subject);
    }
    match subject {
        S::Real | S::Backed => on_element(subject, role),
        S::Generated if matches!(role, P::Marker) => Some(S::Leaf),
        S::Letter if matches!(role, P::Punctuation) => Some(S::Leaf),
        S::Search if matches!(role, P::Current) => Some(S::Search),
        S::Generated | S::Letter | S::Search | S::Leaf => None,
    }
}

#[must_use]
pub fn pseudo_step(
    subject: CssSubject,
    role: P,
    double: bool,
    functional: bool,
    real_only: bool,
) -> Option<CssSubject> {
    if form(role, double, functional, real_only) {
        follow(subject, role)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::{P, S, pseudo_step};

    #[test]
    fn legacy_elements_and_real_selector_lists() {
        for (role, next) in [
            (P::Generated, S::Generated),
            (P::FirstLetter, S::Letter),
            (P::FirstLine, S::Leaf),
        ] {
            for double in [false, true] {
                assert!(pseudo_step(S::Real, role, double, false, false) == Some(next));
                assert!(pseudo_step(S::Real, role, double, false, true).is_none());
                assert!(pseudo_step(S::Real, role, double, true, false).is_none());
            }
        }
        assert!(pseudo_step(S::Real, P::Highlight, true, true, false) == Some(S::Leaf));
        assert!(pseudo_step(S::Real, P::Highlight, true, false, false).is_none());
        assert!(pseudo_step(S::Real, P::Highlight, false, true, false).is_none());
        assert!(pseudo_step(S::Real, P::Relational, false, true, true) == Some(S::Real));
        assert!(pseudo_step(S::Real, P::Relational, false, false, false).is_none());
        assert!(pseudo_step(S::Real, P::Ordinary, true, false, false).is_none());
    }

    #[test]
    fn sub_elements_and_pseudo_classes() {
        assert!(pseudo_step(S::Generated, P::Marker, true, false, false) == Some(S::Leaf));
        assert!(pseudo_step(S::Generated, P::Marker, true, false, true).is_none());
        assert!(pseudo_step(S::Leaf, P::Marker, true, false, false).is_none());
        assert!(pseudo_step(S::Generated, P::Generated, true, false, false).is_none());
        assert!(pseudo_step(S::Letter, P::Punctuation, true, false, false) == Some(S::Leaf));
        assert!(pseudo_step(S::Real, P::Punctuation, true, false, false).is_none());
        assert!(pseudo_step(S::Search, P::Current, false, false, false) == Some(S::Search));
        assert!(pseudo_step(S::Real, P::Current, false, false, false).is_none());
        assert!(pseudo_step(S::Leaf, P::Action, false, false, false) == Some(S::Leaf));
        assert!(pseudo_step(S::Leaf, P::Negation, false, true, false) == Some(S::Leaf));
        assert!(pseudo_step(S::Leaf, P::Forgiving, false, true, false) == Some(S::Leaf));
        assert!(pseudo_step(S::Leaf, P::Relational, false, true, false).is_none());
        assert!(pseudo_step(S::Leaf, P::Ordinary, false, false, false).is_none());
        assert!(pseudo_step(S::Backed, P::Ordinary, false, false, false) == Some(S::Backed));
        assert!(pseudo_step(S::Backed, P::Generated, false, false, false) == Some(S::Generated));
    }
}
