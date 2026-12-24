LIMIT = 8


def free_entry(it):
    free_middle(it)
    it.done()


def free_middle(it):
    one = two = three = four = it.one()
    free_leaf(it, 1, third="three", fourth=None)


def free_leaf(first, /, second, third, *, fourth):
    five = six = seven = eight = first.one(second, third, fourth)


def again_entry(it):
    again_middle(it)
    it.done()


def again_middle(it):
    one = two = three = four = it.one()
    again_leaf(it)


def again_leaf(part):
    part = five = six = seven = part.next


def outside_entry(it):
    outside_middle(it)
    it.done()


def outside_middle(it):
    global LIMIT
    LIMIT = it.low
    outside_leaf(it)


def outside_leaf(it):
    it.keep(LIMIT, len(it))
    it.close()
