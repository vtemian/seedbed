def entry(it):
    middle(it)
    it.step()


def middle(it):
    it.open()
    leaf(it)


def leaf(it):
    it.step()
    it.close()
