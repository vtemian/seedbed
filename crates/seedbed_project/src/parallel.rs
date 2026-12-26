use std::num::NonZero;
use std::panic::resume_unwind;
use std::sync::{Mutex, PoisonError};
use std::thread::{self, ScopedJoinHandle, available_parallelism};
use std::time::{Duration, Instant};

#[must_use]
pub fn worker_count(most: usize) -> usize {
    available_parallelism().map_or(1, NonZero::get).min(most)
}

pub fn in_parallel<Item, Answer, Run>(items: &[Item], workers: usize, run: Run) -> Vec<Answer>
where
    Item: Sync,
    Answer: Send,
    Run: Fn(usize, &Item) -> Answer + Sync,
{
    if workers < 2 {
        let items = items.iter().enumerate();
        return items.map(|(at, item)| run(at, item)).collect();
    }
    let queue = Mutex::new(items.iter().enumerate());
    let next = || queue.lock().unwrap_or_else(PoisonError::into_inner).next();
    let work = || {
        let mut done = Vec::new();
        while let Some((at, item)) = next() {
            done.push((at, run(at, item)));
        }
        done
    };
    let mut done = thread::scope(|threads| {
        let mut running = Vec::with_capacity(workers);
        for _ in 0..workers {
            running.push(threads.spawn(work));
        }
        running.into_iter().flat_map(finished).collect::<Vec<_>>()
    });
    done.sort_unstable_by_key(|(at, _)| *at);
    done.into_iter().map(|(_, answer)| answer).collect()
}

pub(crate) fn both<Left, Right, First, Second>(
    first: First,
    second: Second,
) -> (Left, Right, Duration)
where
    Left: Send,
    First: FnOnce() -> Left + Send,
    Second: FnOnce() -> Right,
{
    let started = Instant::now();
    let ((left, first), (right, second)) = thread::scope(|threads| {
        let running = threads.spawn(|| timed(first));
        let right = timed(second);
        (finished(running), right)
    });
    let saved = (first + second).saturating_sub(started.elapsed());
    (left, right, saved)
}

fn timed<Answer, Run: FnOnce() -> Answer>(run: Run) -> (Answer, Duration) {
    let started = Instant::now();
    let answer = run();
    (answer, started.elapsed())
}

pub fn drop_in_parallel<Item: Send>(mut items: Vec<Item>, workers: usize) {
    let share = items.len().div_ceil(workers.max(1)).max(1);
    thread::scope(|threads| {
        while !items.is_empty() {
            let part = items.split_off(items.len().saturating_sub(share));
            threads.spawn(move || drop(part));
        }
    });
}

fn finished<Answer>(worker: ScopedJoinHandle<'_, Answer>) -> Answer {
    worker.join().unwrap_or_else(|panic| resume_unwind(panic))
}
