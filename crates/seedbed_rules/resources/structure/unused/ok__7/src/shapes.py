class Shape:
    def grow(self, factor):
        return factor


def area(width, *rest):
    return width, rest
