def entry(it):
    middle(it)
    it.step()


def middle(it):
    it.open()
    leaf(it)


def leaf(it):
    it.step()
    it.close()


def called_entry(it):
    called_middle(it)
    it.step()


def called_middle(it):
    it.open()
    called_leaf(it)


def called_leaf(it):
    it.step()
    it.close()


def dotted_entry(it):
    dotted_middle(it)
    it.step()


def dotted_middle(it):
    it.open()
    dotted_leaf(it)


def dotted_leaf(it):
    it.step()
    it.close()
