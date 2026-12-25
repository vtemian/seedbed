from functools import cache

__all__ = ["listed_leaf", "table"]


def twice_entry(it):
    twice_middle(it)
    twice_leaf(it)


def twice_middle(it):
    it.open()
    twice_leaf(it)


def twice_leaf(it):
    it.step()
    it.close()


def shared_entry(it):
    shared_middle(it)
    shared_middle(it)


def shared_middle(it):
    it.open()
    shared_leaf(it)


def shared_leaf(it):
    it.step()
    it.close()


def value_entry(it):
    value_middle(it)
    it.keep(value_leaf)


def value_middle(it):
    it.open()
    value_leaf(it)


def value_leaf(it):
    it.step()
    it.close()


def cached_entry(it):
    cached_middle(it)
    it.step()


def cached_middle(it):
    it.open()
    return cached_leaf(it)


@cache
def cached_leaf(it):
    it.step()
    return it.name


def stub_entry(it):
    stub_middle(it)
    it.step()


def stub_middle(it):
    it.open()
    stub_leaf(it)


def stub_leaf(it): ...


def listed_entry(it):
    listed_middle(it)
    it.step()


def listed_middle(it):
    it.open()
    listed_leaf(it)


def listed_leaf(it):
    it.step()
    it.close()


def dunder_entry(it):
    dunder_middle(it)
    it.step()


def dunder_middle(it):
    it.open()
    __leaf__(it)


def __leaf__(it):
    it.step()
    it.close()


def case_entry(it):
    case_middle(it)
    it.step()


def case_middle(it):
    match it:
        case 1:
            case_leaf(it)


def case_leaf(it):
    it.step()
    it.close()


def match_entry(it):
    match it:
        case 1:
            match_middle(it)


def match_middle(it):
    it.open()
    match_leaf(it)


def match_leaf(it):
    it.step()
    it.close()


def later_entry(it):
    it.keep(lambda: later_middle(it))
    it.step()


def later_middle(it):
    it.open()
    later_leaf(it)


def later_leaf(it):
    it.step()
    it.close()


def nested_entry(it):
    def run():
        nested_middle(it)

    it.keep(run)


def nested_middle(it):
    it.open()
    nested_leaf(it)


def nested_leaf(it):
    it.step()
    it.close()


def bound_entry(it):
    bound_middle(it)
    it.step()


def bound_middle(bound_leaf):
    bound_leaf.open()
    bound_leaf(1)


def bound_leaf(it):
    it.step()
    it.close()


def rebound_entry(it):
    rebound_middle(it)
    it.step()


def rebound_middle(it):
    it.open()
    rebound_leaf(it)


def rebound_leaf(it):
    it.step()
    it.close()


try:
    from fast import rebound_leaf
except ImportError:
    it = None


def single_middle(it):
    it.open()
    single_leaf(it)


def single_leaf(it):
    it.step()
    it.close()


single_middle(1)


class Box:
    def entry(self):
        self.middle()

    def middle(self):
        self.leaf()

    def leaf(self):
        return self.name


if __all__:

    def guarded_leaf(it):
        it.step()
        it.close()


def guarded_entry(it):
    guarded_middle(it)
    it.step()


def guarded_middle(it):
    it.open()
    guarded_leaf(it)


def swap(it):
    global swapped_leaf
    swapped_leaf = it


def swapped_entry(it):
    swapped_middle(it)
    it.step()


def swapped_middle(it):
    it.open()
    swapped_leaf(it)


def swapped_leaf(it):
    it.step()
    it.close()
