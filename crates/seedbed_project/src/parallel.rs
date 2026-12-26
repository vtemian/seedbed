use std::num::NonZero;
use std::panic::resume_unwind;
use std::sync::{Mutex, PoisonError};
use std::thread::{self, ScopedJoinHandle, available_parallelism};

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

fn finished<Answer>(worker: ScopedJoinHandle<'_, Answer>) -> Answer {
    worker.join().unwrap_or_else(|panic| resume_unwind(panic))
}
