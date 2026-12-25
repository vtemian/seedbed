use std::time::{Duration, Instant};

#[derive(Clone, Copy, Debug, Default)]
pub struct Timings {
    pub workers: usize,
    pub read: Duration,
    pub parse: Duration,
    pub analyse: Duration,
    pub index: Duration,
    pub rules: Duration,
}

impl Timings {
    pub(crate) fn add(&mut self, file: &Self) {
        self.read += file.read;
        self.parse += file.parse;
        self.analyse += file.analyse;
        self.index += file.index;
        self.rules += file.rules;
    }
}

pub(crate) struct Stopwatch(Instant);

impl Stopwatch {
    pub(crate) fn start() -> Self {
        Self(Instant::now())
    }

    pub(crate) fn lap(&mut self) -> Duration {
        let now = Instant::now();
        let spent = now.duration_since(self.0);
        self.0 = now;
        spent
    }
}
