def branch_entry(it):
    branch_middle(it)
    it.step()


def branch_middle(it):
    if it.ready:
        branch_leaf(it)


def branch_leaf(it):
    it.step()
    it.close()


def loop_entry(it):
    loop_middle(it)
    it.step()


def loop_middle(it):
    for part in it:
        loop_leaf(part)


def loop_leaf(it):
    it.step()
    it.close()


def list_entry(it):
    list_middle(it)
    it.step()


def list_middle(it):
    parts = [list_leaf(part) for part in it]
    return parts


def list_leaf(it):
    it.step()
    return it.name


def argument_entry(it):
    argument_middle(it)
    it.step()


def argument_middle(it):
    it.open()
    return str(argument_leaf(it))


def argument_leaf(it):
    it.step()
    return it.name


def unpacked_entry(it):
    unpacked_middle(it)
    it.step()


def unpacked_middle(it):
    left, right = unpacked_leaf(it)
    return left + right


def unpacked_leaf(it):
    it.step()
    return it.pair


def stored_entry(it):
    stored_middle(it)
    it.step()


def stored_middle(it):
    it.name = stored_leaf(it)
    it.close()


def stored_leaf(it):
    it.step()
    return it.name


def chained_entry(it):
    chained_middle(it)
    it.step()


def chained_middle(it):
    left = right = chained_leaf(it)
    return left + right


def chained_leaf(it):
    it.step()
    return it.name


async def pending_entry(it):
    await pending_middle(it)
    await it.step()


async def pending_middle(it):
    task = pending_leaf(it)
    it.keep(task)


async def pending_leaf(it):
    await it.step()
    return it.name


async def awaitable_entry(it):
    await awaitable_middle(it)
    await it.step()


async def awaitable_middle(it):
    it.open()
    await awaitable_leaf(it)


def awaitable_leaf(it):
    it.step()
    it.close()


def leave_entry(it):
    leave_middle(it)
    it.step()


def leave_middle(it):
    leave_leaf(it)
    it.close()


def leave_leaf(it):
    if it.empty:
        return
    it.step()


def early_entry(it):
    early_middle(it)
    it.step()


def early_middle(it):
    name = early_leaf(it)
    it.keep(name)


def early_leaf(it):
    if it.empty:
        return None
    return it.name


def bare_entry(it):
    bare_middle(it)
    it.step()


def bare_middle(it):
    name = bare_leaf(it)
    it.keep(name)


def bare_leaf(it):
    it.step()
    return


def none_entry(it):
    none_middle(it)
    it.step()


def none_middle(it):
    name = none_leaf(it)
    it.keep(name)


def none_leaf(it):
    it.step()
    it.close()


def handled_entry(it):
    handled_middle(it)
    it.step()


def handled_middle(it):
    name = handled_leaf(it)
    it.keep(name)


def handled_leaf(it):
    try:
        return it.name
    except ValueError:
        it.step()


def yielded_entry(it):
    yielded_middle(it)
    it.step()


def yielded_middle(it):
    it.open()
    return yielded_leaf(it)


def yielded_leaf(it):
    yield it.left
    yield from it.right


def yielding_entry(it):
    yielding_middle(it)
    it.step()


def yielding_middle(it):
    yielding_leaf(it)
    yield it.name


def yielding_leaf(it):
    it.step()
    it.close()


def again_entry(it):
    again_middle(it)
    again_entry(it.next)


def again_middle(it):
    it.open()
    again_leaf(it)


def again_leaf(it):
    it.step()
    it.close()


def back_entry(it):
    back_middle(it)
    it.step()


def back_middle(it):
    it.open()
    back_leaf(it)


def back_leaf(it):
    it.step()
    back_entry(it.next)


back_entry(1)


def ring_first(it):
    it.open()
    ring_second(it)


def ring_second(it):
    it.step()
    ring_third(it)


def ring_third(it):
    it.close()
    ring_first(it)


def self_entry(it):
    self_middle(it)
    it.step()


def self_middle(it):
    it.open()
    return self_leaf(it)


def self_leaf(it):
    it.step()
    return self_leaf(it.next)


def middling_entry(it):
    middling_middle(it)
    it.step()


def middling_middle(it):
    name = middling_leaf(it)
    it.keep(name)


def middling_leaf(it):
    if it.empty:
        return it.name
    it.step()
