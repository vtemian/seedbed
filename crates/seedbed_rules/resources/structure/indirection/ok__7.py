def a(v):
    _b(v)


def _b(v):
    p = q = r = v
    n = _c(v + 1, v + 2)
    g(p, q, r, n)


def _c(left, right):
    h = i = j = k = left + right
    return h + i + j + k


def attribute_entry(it):
    attribute_middle(it)
    it.done()


def attribute_middle(it):
    one = two = three = four = it.one()
    attribute_leaf(it.part)


def attribute_leaf(part):
    five = six = seven = eight = part.one()


def default_entry(it):
    default_middle(it)
    it.done()


def default_middle(it):
    one = two = three = four = it.one()
    default_leaf(it)


def default_leaf(it, part=None):
    five = six = seven = eight = it.one(part)


def star_entry(it):
    star_middle(it)
    it.done()


def star_middle(it):
    one = two = three = four = it.one()
    star_leaf(it)


def star_leaf(*parts):
    five = six = seven = eight = parts


def spread_entry(it):
    spread_middle(it)
    it.done()


def spread_middle(it):
    one = two = three = four = it.one()
    spread_leaf(*it)


def spread_leaf(part):
    five = six = seven = eight = part.one()


def rebound_entry(it):
    rebound_middle(it)
    it.done()


def rebound_middle(it):
    it.first(0)
    it.first(1)
    it.first(2)
    it.first(3)
    it.first(4)
    it.first(5)
    it.first(6)
    rebound_leaf(it)


def rebound_leaf(part):
    part = part.next
    part.second(1)
    part.second(2)
    part.second(3)
    part.second(4)
    part.second(5)
    part.second(6)
    part.second(7)
