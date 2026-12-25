def default_entry(it):
    default_middle(it)
    it.done()


def default_middle(it):
    def held(part=(yield)):
        return part

    it.keep(held)
    default_leaf(it)


def default_leaf(it):
    it.step()
    it.close()


def decorator_entry(it):
    decorator_middle(it)
    it.done()


def decorator_middle(it):
    it.open()
    decorator_leaf(it)


def decorator_leaf(it):
    @(yield)
    def held():
        it.step()

    it.keep(held)


def annotation_entry(it):
    annotation_middle(it)
    it.done()


def annotation_middle(it):
    it.open()
    annotation_leaf(it)


def annotation_leaf(it):
    def held(part: (yield)):
        it.step(part)

    it.keep(held)


def lambda_entry(it):
    lambda_middle(it)
    it.done()


def lambda_middle(it):
    it.keep(lambda part=(yield): part)
    lambda_leaf(it)


def lambda_leaf(it):
    it.step()
    it.close()


def base_entry(it):
    base_middle(it)
    it.done()


def base_middle(it):
    class Held((yield)):
        pass

    it.keep(Held)
    base_leaf(it)


def base_leaf(it):
    it.step()
    it.close()
