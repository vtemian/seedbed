def wide_entry(it):
    wide_middle(it)
    it.done()


def wide_middle(it):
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
    wide_leaf(
        it,
    )


def wide_leaf(it):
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
    )


def named_entry(it):
    named_middle(it)
    it.done()


def named_middle(it):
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
    name = named_leaf(
        it,
    )
    it.keep(name)


def named_leaf(it):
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
    return it.name
