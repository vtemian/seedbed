LIMIT = 8


def local_entry(it):
    local_middle(it)
    it.done()


def local_middle(it):
    LIMIT = it.low
    it.keep(LIMIT)
    local_leaf(it)


def local_leaf(it):
    it.keep(LIMIT)
    it.close()


def builtin_entry(it):
    builtin_middle(it)
    it.done()


def builtin_middle(print):
    print.open()
    builtin_leaf(print)


def builtin_leaf(it):
    it.keep(lambda: print(it))
    it.close()
