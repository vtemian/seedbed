def test_frame():
    def generate():
        nonlocal frame
        try:
            yield
        finally:
            frame = current()

    held = generate()
    held
    frame
    del frame


def unpacking():
    (a) = 1
    [b] = [1]
    c, d = 1, 2
    e = f = 1
    g, h = pair()
    with context() as (i, j):
        pass
    try:
        pass
    except Exception as error:
        pass


def reading():
    unused = 1
    return locals()
