#[derive(Clone, Copy)]
pub enum LexError {
    UnterminatedComment { offset: usize },
}
