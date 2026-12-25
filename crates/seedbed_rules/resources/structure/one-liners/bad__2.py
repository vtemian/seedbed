def shadowed():
    return 1


def helper(value):
    return value


def use(box):
    shadowed = box.helper
    return shadowed


class Panel:
    def refresh(self):
        return self.draw()

    def draw(self):
        return "panel"
