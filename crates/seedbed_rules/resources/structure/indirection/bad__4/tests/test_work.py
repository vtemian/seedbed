from work import entry


def test_entry():
    entry(1)
    leaf(2)


def leaf(it):
    it.step()
    it.close()
