from pytest import raises


def later(error):
    with raises(error, match="a.b"):
        pass
    raises = 1
    with raises(error, match="a.b"):
        pass
