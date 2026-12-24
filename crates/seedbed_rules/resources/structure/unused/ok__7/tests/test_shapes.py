from shapes import Shape, area


class TestShape:
    def setup_method(self):
        return Shape().grow(1)

    def test_grow(self):
        return area(1)


def test_area():
    return 1


def setup_module():
    return 2
