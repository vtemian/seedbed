use crate::id::{BranchId, GroupId, position};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Arm {
    If,
    TryBody,
    Handler,
    StarHandler,
    TryElse,
    Finally,
    Case,
}

impl Arm {
    fn excludes(self, other: Arm) -> bool {
        matches!(
            (self, other),
            (Arm::If, Arm::If)
                | (Arm::Handler | Arm::TryElse, Arm::Handler)
                | (Arm::Handler, Arm::TryElse)
        )
    }

    fn is_interrupted_before(self, other: Arm) -> bool {
        matches!(
            (self, other),
            (Arm::TryBody, Arm::Handler | Arm::StarHandler | Arm::Finally)
                | (Arm::Handler | Arm::StarHandler | Arm::TryElse, Arm::Finally)
        )
    }

    fn can_be_left(self) -> bool {
        matches!(self, Arm::TryBody | Arm::StarHandler)
    }

    pub(crate) fn covers(self) -> bool {
        match self {
            Arm::If | Arm::TryBody | Arm::Handler | Arm::Case => true,
            Arm::StarHandler | Arm::TryElse | Arm::Finally => false,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Split {
    Conditional,
    Loop,
    Body,
    Arm(GroupId, Arm),
}

struct Branch {
    parent: Option<BranchId>,
    depth: u32,
    settled: BranchId,
    region: Option<BranchId>,
    split: Split,
    left_early: bool,
}

#[derive(Default)]
pub(crate) struct Flow {
    branches: Vec<Branch>,
    groups: Vec<Option<u32>>,
}

pub(crate) struct Fork {
    pub(crate) common: BranchId,
    left: Option<BranchId>,
    right: Option<BranchId>,
}

impl Flow {
    pub(crate) fn root(&mut self) -> BranchId {
        let id = BranchId::new(self.branches.len());
        self.branches.push(Branch {
            parent: None,
            depth: 0,
            settled: id,
            region: None,
            split: Split::Conditional,
            left_early: false,
        });
        id
    }

    pub(crate) fn split(&mut self, parent: BranchId, split: Split) -> BranchId {
        let id = BranchId::new(self.branches.len());
        let above = &self.branches[parent.at()];
        let always = matches!(split, Split::Loop | Split::Arm(_, Arm::Finally));
        let branch = Branch {
            parent: Some(parent),
            depth: above.depth + 1,
            settled: if always { above.settled } else { id },
            region: if split == Split::Loop {
                Some(id)
            } else {
                above.region
            },
            split,
            left_early: matches!(split, Split::Arm(_, arm) if arm.can_be_left()),
        };
        self.branches.push(branch);
        id
    }

    pub(crate) fn leave_early(&mut self, branch: BranchId) {
        self.branches[branch.at()].left_early = true;
    }

    pub(crate) fn jump(&mut self, from: BranchId) {
        let mut next = Some(from);
        while let Some(branch) = next {
            if self.branches[branch.at()].split == Split::Body {
                self.leave_early(branch);
                return;
            }
            next = self.parent(branch);
        }
    }

    pub(crate) fn group(&mut self, cover: Option<usize>) -> GroupId {
        let cover = cover.and_then(|count| u32::try_from(count).ok());
        self.groups.push(cover);
        GroupId::new(self.groups.len() - 1)
    }

    pub(crate) fn cover(&self, group: GroupId) -> Option<usize> {
        self.groups[group.at()].map(position)
    }

    pub(crate) fn settled(&self, branch: BranchId) -> BranchId {
        self.branches[branch.at()].settled
    }

    pub(crate) fn region(&self, branch: BranchId) -> Option<BranchId> {
        self.branches[branch.at()].region
    }

    pub(crate) fn parent(&self, branch: BranchId) -> Option<BranchId> {
        self.branches[branch.at()].parent
    }

    pub(crate) fn arm(&self, branch: BranchId) -> Option<(GroupId, Arm)> {
        match self.branches[branch.at()].split {
            Split::Arm(group, arm) => Some((group, arm)),
            Split::Conditional | Split::Loop | Split::Body => None,
        }
    }

    pub(crate) fn encloses(&self, outer: BranchId, inner: BranchId) -> bool {
        self.fork(outer, inner)
            .is_some_and(|fork| fork.left.is_none())
    }

    pub(crate) fn has_run(&self, branch: BranchId, fork: &Fork) -> bool {
        match fork.left {
            None => true,
            Some(left) => left == branch && self.completes(fork),
        }
    }

    pub(crate) fn hides(&self, branch: BranchId, fork: &Fork) -> bool {
        let shared = self.branches[fork.common.at()].depth;
        let completes = self.completes(fork);
        let mut next = Some(branch);
        while let Some(at) = next {
            let found = &self.branches[at.at()];
            let repeats = found.region.is_some();
            if found.depth <= shared && !repeats {
                return true;
            }
            let finished = completes && fork.left == Some(at) && (!repeats || at == branch);
            if found.left_early && !finished {
                return false;
            }
            next = found.parent;
        }
        true
    }

    fn completes(&self, fork: &Fork) -> bool {
        matches!(self.arms(fork), Some((Arm::TryBody, Arm::TryElse)))
    }

    pub(crate) fn fork(&self, left: BranchId, right: BranchId) -> Option<Fork> {
        let mut fork = Fork {
            common: left,
            left: None,
            right: None,
        };
        let mut right = right;
        while fork.common != right {
            let depth = self.branches[fork.common.at()].depth;
            if depth >= self.branches[right.at()].depth {
                fork.left = Some(fork.common);
                fork.common = self.parent(fork.common)?;
            } else {
                fork.right = Some(right);
                right = self.parent(right)?;
            }
        }
        Some(fork)
    }

    pub(crate) fn excludes(&self, fork: &Fork) -> bool {
        self.arms(fork)
            .is_some_and(|(left, right)| left.excludes(right))
    }

    pub(crate) fn interrupts(&self, fork: &Fork) -> bool {
        self.arms(fork)
            .is_some_and(|(left, right)| left.is_interrupted_before(right))
    }

    fn arms(&self, fork: &Fork) -> Option<(Arm, Arm)> {
        let (left_group, left) = self.arm(fork.left?)?;
        let (right_group, right) = self.arm(fork.right?)?;
        (left_group == right_group).then_some((left, right))
    }
}
