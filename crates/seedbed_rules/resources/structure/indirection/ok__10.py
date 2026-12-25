def scored_entry(it):
    if it.ready:
        audit(it)
    scored_middle(it)


def scored_middle(it):
    if it.left:
        it.go()
    scored_leaf(it)


def scored_leaf(it):
    if it.right:
        it.stop()


def audit(it):
    if it.flag0:
        it.mark(0)
    if it.flag1:
        it.mark(1)
    if it.flag2:
        it.mark(2)
    if it.flag3:
        it.mark(3)
    if it.flag4:
        it.mark(4)
    if it.flag5:
        it.mark(5)
    tally(it)
    it.close()


def tally(it):
    if it.flag0:
        it.mark(0)
    if it.flag1:
        it.mark(1)
    if it.flag2:
        it.mark(2)
    if it.flag3:
        it.mark(3)
    if it.flag4:
        it.mark(4)
    if it.flag5:
        it.mark(5)
    if it.flag6:
        it.mark(6)
    it.close()
