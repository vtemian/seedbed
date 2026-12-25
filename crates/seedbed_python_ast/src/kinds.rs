use crate::node_type::NodeType;

pub(crate) struct Kinds {
    ends: Vec<usize>,
    places: Vec<usize>,
}

impl Kinds {
    pub(crate) fn new(types: &[NodeType]) -> Self {
        let mut ends = vec![0; NodeType::ALL.len()];
        for kind in types {
            ends[kind.slot()] += 1;
        }
        let mut total = 0;
        for end in &mut ends {
            total += *end;
            *end = total;
        }
        let mut next = ends.clone();
        let mut places = vec![0; total];
        for (place, kind) in types.iter().enumerate().rev() {
            let slot = &mut next[kind.slot()];
            *slot -= 1;
            places[*slot] = place;
        }
        Self { ends, places }
    }

    pub(crate) fn of(&self, kind: NodeType) -> &[usize] {
        let slot = kind.slot();
        let start = slot.checked_sub(1).map_or(0, |before| self.ends[before]);
        &self.places[start..self.ends[slot]]
    }

    pub(crate) fn of_any(&self, kinds: &[NodeType]) -> impl Iterator<Item = usize> + use<'_> {
        let mut rest: Vec<&[usize]> = kinds.iter().map(|kind| self.of(*kind)).collect();
        std::iter::from_fn(move || {
            let next = *rest.iter().filter_map(|places| places.first()).min()?;
            for places in &mut rest {
                *places = places.strip_prefix(&[next]).unwrap_or(places);
            }
            Some(next)
        })
    }
}
