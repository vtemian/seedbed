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
        self == Arm::TryBody && matches!(other, Arm::Handler | Arm::StarHandler | Arm::Finally)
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
    Arm(GroupId, Arm),
}

struct Branch {
    parent: Option<BranchId>,
    depth: u32,
    settled: BranchId,
    region: Option<BranchId>,
    split: Split,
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
        };
        self.branches.push(branch);
        id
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
            Split::Conditional | Split::Loop => None,
        }
    }

    pub(crate) fn encloses(&self, outer: BranchId, inner: BranchId) -> bool {
        self.fork(outer, inner)
            .is_some_and(|fork| fork.left.is_none())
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
