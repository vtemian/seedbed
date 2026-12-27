use std::collections::BTreeMap;
use std::iter::repeat_n;
use std::ops::Bound;

use seedbed_rules::{Diagnostic, Report};

use crate::project::Analysis;

use super::shape::Shape;
use super::{Baseline, Counts, Found, Shapes, add, unseen};

pub(crate) struct Comparison {
    recorded: Baseline,
    pub(crate) lowered: Baseline,
    fresh: BTreeMap<&'static str, Shapes>,
}

#[derive(Default)]
struct Compared {
    recorded: Counts,
    lowered: Counts,
    fresh: Shapes,
}

fn claimed(held: &mut Counts, shape: &Shape) -> Vec<(u64, u64)> {
    let start = shape.start();
    let from = (Bound::Included(start.as_str()), Bound::Unbounded);
    let claims: Vec<(String, u64, u64)> = held
        .range::<str, _>(from)
        .take_while(|(key, _)| key.starts_with(&start))
        .filter_map(|(key, count)| Some((key.clone(), shape.read(key)?, *count)))
        .collect();
    let mut claimed = Vec::new();
    for (key, excess, count) in claims {
        held.remove(&key);
        claimed.push((excess, count));
    }
    claimed.sort_unstable();
    claimed
}

fn outgrown(found: &[u64], claims: &[(u64, u64)]) -> Vec<u64> {
    let mut held = claims.iter().flat_map(|(excess, count)| {
        let useful = usize::try_from(*count).map_or(found.len(), |count| count.min(found.len()));
        repeat_n(*excess, useful)
    });
    let is_outgrown = |excess: &u64| !held.any(|recorded| recorded >= *excess);
    found.iter().copied().filter(is_outgrown).collect()
}

fn compared<F: Fn(&str) -> bool>(mut held: Counts, found: Option<&Shapes>, unseen: F) -> Compared {
    let mut compared = Compared::default();
    for (shape, found) in found.into_iter().flatten() {
        let claims = claimed(&mut held, shape);
        let fresh = outgrown(found, &claims);
        for (excess, count) in claims {
            let key = shape.key(excess);
            if !fresh.is_empty() || unseen(&key) {
                add(&mut compared.lowered, key.clone(), count);
            }
            add(&mut compared.recorded, key, count);
        }
        for key in found.iter().map(|excess| shape.key(*excess)) {
            if fresh.is_empty() && !unseen(&key) {
                add(&mut compared.lowered, key, 1);
            }
        }
        if !fresh.is_empty() {
            compared.fresh.insert(shape.clone(), fresh);
        }
    }
    for (key, count) in held {
        if unseen(&key) {
            add(&mut compared.lowered, key.clone(), count);
        }
        add(&mut compared.recorded, key, count);
    }
    compared
}

impl Comparison {
    pub(crate) fn of(baseline: &Baseline, found: &Found, analysis: &Analysis) -> Self {
        let mut comparison = Self {
            recorded: Baseline::default(),
            lowered: Baseline::default(),
            fresh: BTreeMap::new(),
        };
        for (rule, held) in &baseline.rules {
            let shapes = found.rules.get(rule.as_str());
            let compared = compared(held.clone(), shapes, unseen(analysis, rule));
            let recorded = &mut comparison.recorded.rules;
            recorded.insert(rule.clone(), compared.recorded);
            let lowered = &mut comparison.lowered.rules;
            lowered.insert(rule.clone(), compared.lowered);
            if let Some((rule, _)) = found.rules.get_key_value(rule.as_str()) {
                comparison.fresh.insert(rule, compared.fresh);
            }
        }
        for (rule, shapes) in &found.rules {
            if !baseline.has(rule) {
                comparison.fresh.insert(rule, shapes.clone());
            }
        }
        comparison
    }

    pub(crate) fn is_fresh(&self, report: &Report, found: &Diagnostic) -> bool {
        let (shape, excess) = Shape::of(report, found);
        let fresh = self.fresh.get(found.rule);
        let fresh = fresh.and_then(|shapes| shapes.get(&shape));
        fresh.is_some_and(|fresh| fresh.binary_search(&excess).is_ok())
    }

    pub(crate) fn fresh(&self) -> impl Iterator<Item = (&'static str, usize)> + '_ {
        let count = |shapes: &Shapes| shapes.values().map(Vec::len).sum();
        self.fresh
            .iter()
            .map(move |(rule, shapes)| (*rule, count(shapes)))
    }

    pub(crate) fn gone(&self) -> String {
        self.recorded.gone(&self.lowered)
    }
}
