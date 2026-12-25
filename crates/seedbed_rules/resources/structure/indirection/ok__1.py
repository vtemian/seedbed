def statement_entry(it):
    statement_middle(it)
    it.done()


def statement_middle(it):
    it.first(0)
    it.first(1)
    it.first(2)
    it.first(3)
    it.first(4)
    it.first(5)
    it.first(6)
    statement_leaf(it)


def statement_leaf(it):
    for part in it:
        it.start(part)
    it.second(0)
    it.second(1)
    it.second(2)
    it.second(3)
    it.second(4)
    it.second(5)
    it.second(6)
    it.second(7)


def branch_entry(it):
    branch_middle(it)
    it.done()


def branch_middle(it):
    if it.left:
        it.go()
    else:
        it.stay()
    branch_leaf(it)


def branch_leaf(it):
    if it.right:
        it.go()
    else:
        it.stay()
    for part in it:
        it.add(part)


def give_entry(it):
    give_middle(it)
    it.done()


def give_middle(it):
    if it.left:
        return 1
    return give_leaf(it)


def give_leaf(it):
    if it.right:
        return 2
    if it.top:
        return 3
    if it.bottom:
        return 4
    return 5


def path_entry(it):
    path_middle(it)
    it.done()


def path_middle(it):
    if it.left:
        it.go()
    if it.right:
        it.go()
    path_leaf(it)


def path_leaf(it):
    if it.top:
        it.go()
    def later():
        it.go()
    it.keep(later)
    if it.bottom:
        it.go()


def thought_entry(it):
    thought_middle(it)
    it.done()


def thought_middle(it):
    it.a(it.b and it.c or it.d)
    it.a(it.b and it.c or it.d)
    it.a(it.b and it.c or it.d)
    it.a(it.b and it.c or it.d)
    thought_leaf(it)


def thought_leaf(it):
    it.a(it.b and it.c or it.d)
    it.a(it.b and it.c or it.d)
    it.a(it.b and it.c or it.d)
    it.a(it.b and it.c or it.d)


def line_entry(it):
    line_middle(it)
    it.done()


def line_middle(it):
    it.call(
        0,
        1,
        2,
        3,
        4,
        5,
        6,
        7,
        8,
        9,
        10,
        11,
        12,
        13,
        14,
        15,
        16,
    )

    line_leaf(it)


def line_leaf(it):
    it.call(
        0,
        1,
        2,
        3,
        4,
        5,
        6,
        7,
        8,
        9,
        10,
        11,
        12,
        13,
        14,
        15,
        16,
        17,
        18,
        19,
    )


def held_entry(it):
    held_middle(it)
    it.done()


def held_middle(it):
    one, two, three, four = it.four()
    it.keep(one, two, three, four)
    held_leaf(it)


def held_leaf(it):
    five, six, seven = it.three()
    eight = nine = it.one()
    it.keep(five, six, seven, eight)


def deep_entry(it):
    deep_middle(it)
    it.done()


def deep_middle(it):
    deep_leaf(it)
    it.done()


def deep_leaf(it):
    for part in it:
        if part.ready:
            it.take(part)


def deeper_entry(it):
    deeper_middle(it)
    it.done()


def deeper_middle(it):
    while it.more():
        with it.lock():
            it.step()
    deeper_leaf(it)


def deeper_leaf(it):
    it.close()
    it.sweep()
