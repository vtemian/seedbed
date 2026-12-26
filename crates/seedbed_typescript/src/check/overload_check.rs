use super::class_member_check::level;
use super::modifiers::{Seen, collect};
use super::operand::token_at;
use super::property_key::{MemberKey, member_key, member_print, same_member};
use super::signatures::{has, parent};
use super::site::role;
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Frame, Handle, Issue, Sibling, Siblings, Stack};
use crate::parser::full::check_view::{Header, Tag, child, header, items};
use crate::parser::full::roles::{locate, read};
use crate::text::Span;
use alloc::vec::Vec;

pub(super) mod marks;

#[derive(Clone, Copy)]
enum Sort {
    Function,
    Method,
    Signature,
    Constructor,
}

fn sort(tag: Tag) -> Option<Sort> {
    if matches!(tag, Tag::FunctionDeclaration) {
        return Some(Sort::Function);
    }
    if matches!(tag, Tag::MethodDeclaration) {
        return Some(Sort::Method);
    }
    if matches!(tag, Tag::MethodSignature) {
        return Some(Sort::Signature);
    }
    if matches!(tag, Tag::Constructor) {
        return Some(Sort::Constructor);
    }
    None
}

fn same_sort(a: Sort, b: Option<Sort>) -> bool {
    match a {
        Sort::Function => matches!(b, Some(Sort::Function)),
        Sort::Method => matches!(b, Some(Sort::Method)),
        Sort::Signature => matches!(b, Some(Sort::Signature)),
        Sort::Constructor => matches!(b, Some(Sort::Constructor)),
    }
}

fn constructor(sort: Sort) -> bool {
    matches!(sort, Sort::Constructor)
}

fn signature(sort: Sort) -> bool {
    matches!(sort, Sort::Signature)
}

struct Subject {
    node: Handle,
    info: Header,
    sort: Sort,
    key: Option<MemberKey>,
    seen: Seen,
}

fn subject(src: &[u8], file: &SourceFile, node: Handle) -> Option<Subject> {
    if let Some(info) = header(file, node)
        && let Some(sort) = sort(info.tag)
    {
        return Some(Subject {
            node,
            info,
            sort,
            key: member_key(src, file, node),
            seen: collect(file, node),
        });
    }
    None
}

fn alike(src: &[u8], file: &SourceFile, a: &Subject, other: Handle, tag: Tag) -> bool {
    if !same_sort(a.sort, sort(tag)) {
        return false;
    }
    if constructor(a.sort) {
        return true;
    }
    if let Some(left) = &a.key
        && let Some(right) = member_key(src, file, other)
    {
        return same_member(src, left, &right);
    }
    false
}

#[derive(Clone, Copy)]
struct Group {
    first: Option<Handle>,
    body: Option<Handle>,
    several: bool,
    next: Option<Handle>,
    later: bool,
}

fn empty() -> Group {
    Group {
        first: None,
        body: None,
        several: false,
        next: None,
        later: false,
    }
}

fn joined(group: Group, member: Handle, body: bool) -> Group {
    let mut group = group;
    if group.first.is_none() {
        group.first = Some(member);
    }
    if body {
        if group.body.is_some() {
            group.several = true;
        } else {
            group.body = Some(member);
        }
    }
    if group.next.is_some() {
        group.later = true;
    }
    group
}

fn step(src: &[u8], file: &SourceFile, a: &Subject, group: Group, member: Handle) -> Group {
    let mut group = group;
    if let Some(info) = header(file, member) {
        if group.next.is_none() && a.info.span.start < info.span.start {
            group.next = Some(member);
        }
        if alike(src, file, a, member, info.tag)
            && a.seen.in_static.is_some() == collect(file, member).in_static.is_some()
        {
            return joined(group, member, has(file, member, 21));
        }
    }
    group
}

fn gather(src: &[u8], file: &SourceFile, a: &Subject, owner: Handle, slot: usize) -> Group {
    let mut group = empty();
    let mut i = 0;
    while let Some(member) = child(file, owner, slot, i) {
        group = step(src, file, a, group, member);
        i += 1;
    }
    group
}

fn print(src: &[u8], file: &SourceFile, member: Handle, tag: Tag) -> u64 {
    if let Some(sort) = sort(tag)
        && !constructor(sort)
        && let Some(key) = member_key(src, file, member)
    {
        return member_print(src, &key);
    }
    0
}

fn sibling(src: &[u8], file: &SourceFile, member: Handle) -> Sibling {
    if let Some(info) = header(file, member) {
        return Sibling {
            start: info.span.start,
            print: print(src, file, member, info.tag),
        };
    }
    Sibling { start: 0, print: 0 }
}

fn siblings(src: &[u8], file: &SourceFile, owner: Handle, slot: usize) -> Siblings {
    let mut list = Vec::new();
    let mut i = 0;
    while let Some(member) = child(file, owner, slot, i) {
        list.push(sibling(src, file, member));
        i += 1;
    }
    Siblings {
        owner: Some(owner),
        slot,
        list,
    }
}

fn covers(entry: &Siblings, owner: Handle, slot: usize) -> bool {
    if let Some(known) = entry.owner {
        return known.same(owner) && entry.slot == slot;
    }
    false
}

fn padded(memo: Vec<Siblings>, level: usize) -> Vec<Siblings> {
    let mut memo = memo;
    while memo.len() <= level {
        memo.push(Siblings {
            owner: None,
            slot: 0,
            list: Vec::new(),
        });
    }
    memo
}

pub(crate) fn recall(
    src: &[u8],
    file: &SourceFile,
    info: &Header,
    path: &Stack,
    memo: Vec<Siblings>,
) -> Vec<Siblings> {
    if sort(info.tag).is_some()
        && let Some(frame) = path.ancestor(0)
        && let Some(key) = listed(frame)
        && let Some(slot) = locate(file, frame.parent, key)
    {
        let level = path.depth() - 1;
        let mut memo = padded(memo, level);
        if !covers(&memo[level], frame.parent, slot) {
            memo[level] = siblings(src, file, frame.parent, slot);
        }
        return memo;
    }
    memo
}

fn relevant(entry: Sibling, mine: u64, start: usize, group: Group) -> bool {
    entry.print == mine || (group.next.is_none() && start < entry.start)
}

fn select(src: &[u8], file: &SourceFile, a: &Subject, owner: Handle, entry: &Siblings) -> Group {
    let mine = print(src, file, a.node, a.info.tag);
    let mut group = empty();
    let mut i = 0;
    while i < entry.list.len() {
        if relevant(entry.list[i], mine, a.info.span.start, group)
            && let Some(member) = child(file, owner, entry.slot, i)
        {
            group = step(src, file, a, group, member);
        }
        i += 1;
    }
    group
}

fn collected(
    src: &[u8],
    file: &SourceFile,
    a: &Subject,
    place: (Handle, usize),
    entry: Option<&Siblings>,
) -> Group {
    let (owner, slot) = place;
    if let Some(entry) = entry
        && covers(entry, owner, slot)
    {
        return select(src, file, a, owner, entry);
    }
    gather(src, file, a, owner, slot)
}

fn anonymous(src: &[u8], file: &SourceFile, node: Handle, info: &Header) -> Option<Span> {
    let start = if let Some(slot) = locate(file, node, 2)
        && let Some(modifiers) = items(file, node, slot)
    {
        modifiers.span.stop
    } else {
        info.span.start
    };
    if let Some(token) = token_at(src, file, start) {
        return Some(Span {
            start: info.span.start,
            stop: token.stop,
        });
    }
    None
}

fn located(src: &[u8], file: &SourceFile, node: Handle) -> Option<Span> {
    if let Some(name) = read(file, node, 4) {
        return Some(name.span);
    }
    if let Some(info) = header(file, node) {
        return anonymous(src, file, node, &info);
    }
    None
}

enum Fault {
    Visibility,
    Optional,
    Abstract,
    Static,
    Name,
    Constructor,
    Missing,
    Consecutive,
    Constructors,
    Functions,
    Export,
    Ambient,
}

fn report(fault: &Fault, span: Span) -> Issue {
    match fault {
        Fault::Visibility => marks::emit_visibility(span),
        Fault::Optional => marks::emit_optional(span),
        Fault::Abstract => marks::emit_abstract(span),
        Fault::Static => marks::emit_static(span),
        Fault::Name => marks::emit_name(span),
        Fault::Constructor => marks::emit_constructor(span),
        Fault::Missing => marks::emit_missing(span),
        Fault::Consecutive => marks::emit_consecutive(span),
        Fault::Constructors => marks::emit_multiple_constructors(span),
        Fault::Functions => marks::emit_multiple_functions(span),
        Fault::Export => marks::emit_export(span),
        Fault::Ambient => marks::emit_ambient(span),
    }
}

fn mark(src: &[u8], file: &SourceFile, node: Handle, fault: &Fault) -> Option<Issue> {
    if let Some(span) = located(src, file, node) {
        return Some(report(fault, span));
    }
    None
}

fn exported(seen: &Seen, ambient: bool, implicit: bool) -> bool {
    seen.export || (implicit && ambient && !seen.declare)
}

fn disagreement(
    file: &SourceFile,
    a: &Subject,
    canonical: Handle,
    implicit: bool,
) -> Option<Fault> {
    let seen = collect(file, canonical);
    let ambient = match header(file, canonical) {
        Some(info) => info.flags.ambient,
        None => false,
    };
    if exported(&a.seen, a.info.flags.ambient, implicit) != exported(&seen, ambient, implicit) {
        return Some(Fault::Export);
    }
    if a.info.flags.ambient != ambient {
        return Some(Fault::Ambient);
    }
    if level(&a.seen) != level(&seen) {
        return Some(Fault::Visibility);
    }
    if a.seen.is_abstract != seen.is_abstract {
        return Some(Fault::Abstract);
    }
    if has(file, a.node, 5) != has(file, canonical, 5) {
        return Some(Fault::Optional);
    }
    None
}

enum Neighbour {
    Settled,
    Fault(Fault),
    Unrelated,
}

fn adjacent(src: &[u8], file: &SourceFile, a: &Subject, next: Handle) -> Neighbour {
    if let Some(info) = header(file, next)
        && same_sort(a.sort, sort(info.tag))
    {
        if alike(src, file, a, next, info.tag) {
            if a.seen.in_static.is_some() == collect(file, next).in_static.is_some() {
                return Neighbour::Settled;
            }
            return Neighbour::Fault(Fault::Static);
        }
        if has(file, next, 21) {
            if member_key(src, file, next).is_some() {
                return Neighbour::Fault(Fault::Name);
            }
            return Neighbour::Settled;
        }
    }
    Neighbour::Unrelated
}

fn unfinished(sort: Sort, is_abstract: bool) -> Fault {
    if constructor(sort) {
        return Fault::Constructor;
    }
    if is_abstract {
        return Fault::Consecutive;
    }
    Fault::Missing
}

fn expected(file: &SourceFile, a: &Subject, later: bool) -> bool {
    !a.info.flags.ambient
        && !has(file, a.node, 21)
        && (later || (!a.seen.is_abstract && !has(file, a.node, 5)))
}

fn implementation(src: &[u8], file: &SourceFile, a: &Subject, group: Group) -> Option<Issue> {
    if !expected(file, a, group.later) {
        return None;
    }
    if let Some(next) = group.next {
        match adjacent(src, file, a, next) {
            Neighbour::Settled => return None,
            Neighbour::Fault(fault) => return mark(src, file, next, &fault),
            Neighbour::Unrelated => {}
        }
    }
    mark(src, file, a.node, &unfinished(a.sort, a.seen.is_abstract))
}

fn repeated(sort: Sort) -> Fault {
    if constructor(sort) {
        return Fault::Constructors;
    }
    Fault::Functions
}

fn canonical(group: Group) -> Option<Handle> {
    if group.body.is_some() {
        return group.body;
    }
    group.first
}

fn compared(
    src: &[u8],
    file: &SourceFile,
    a: &Subject,
    group: Group,
    implicit: bool,
) -> Option<Issue> {
    if group.several {
        return mark(src, file, a.node, &repeated(a.sort));
    }
    if let Some(reference) = canonical(group) {
        if let Some(fault) = disagreement(file, a, reference, implicit) {
            return mark(src, file, a.node, &fault);
        }
        if !signature(a.sort) {
            return implementation(src, file, a, group);
        }
    }
    None
}

fn listed(frame: Frame) -> Option<usize> {
    if role(frame.role, 0) {
        return Some(0);
    }
    if role(frame.role, 8) {
        return Some(8);
    }
    None
}

fn source_file(tag: Tag) -> bool {
    matches!(tag, Tag::SourceFile)
}

fn module_block(tag: Tag) -> bool {
    matches!(tag, Tag::ModuleBlock)
}

fn exporting(tag: Tag) -> bool {
    matches!(tag, Tag::ExportDeclaration | Tag::ExportAssignment)
}

fn reexports(file: &SourceFile, owner: Handle, slot: usize) -> bool {
    let mut i = 0;
    while let Some(member) = child(file, owner, slot, i) {
        if let Some(info) = header(file, member)
            && exporting(info.tag)
        {
            return true;
        }
        i += 1;
    }
    false
}

fn global(file: &SourceFile, path: &Stack) -> bool {
    if let Some(node) = parent(path, 1)
        && let Some(info) = header(file, node)
    {
        return info.flags.global;
    }
    false
}

fn holds(file: &SourceFile, frame: Frame, path: &Stack) -> bool {
    if role(frame.role, 0)
        && let Some(info) = header(file, frame.parent)
    {
        return source_file(info.tag) || (module_block(info.tag) && !global(file, path));
    }
    false
}

fn opened(file: &SourceFile, frame: Frame, path: &Stack, slot: usize) -> bool {
    holds(file, frame, path) && !reexports(file, frame.parent, slot)
}

pub(crate) fn check_overload_check(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
    entry: Option<&Siblings>,
) -> Option<Issue> {
    if let Some(a) = subject(src, file, node)
        && let Some(frame) = path.ancestor(0)
        && let Some(key) = listed(frame)
        && let Some(slot) = locate(file, frame.parent, key)
    {
        let group = collected(src, file, &a, (frame.parent, slot), entry);
        let implicit = a.info.flags.ambient && opened(file, frame, path, slot);
        return compared(src, file, &a, group, implicit);
    }
    None
}

#[cfg(test)]
#[path = "../../tests/unit/check/overload_tests.rs"]
mod tests;
