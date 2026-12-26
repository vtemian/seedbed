def printed_before():
    e = 2
    print(e)
    assert (e := 1)


def printed_after():
    assert (e := 1)
    e = 2
    print(e)


def only_in_asserts():
    e = 2
    assert e
    assert (e := 1)
    assert e


def deleted_between():
    e = 2
    print(e)
    del e
    assert (e := 1)


def twice(x):
    assert (e := x)
    print(e)
    assert (e := 1)


def read_after_a_handler_restores(x):
    try:
        e = 2
    except E as e:
        assert (e := e), e
    print(e)


def value_reads_the_name():
    e = 2
    print(e)
    assert (e := e)


def read_while_only_annotated(x):
    e: int
    print(e)
    assert (e := 1)


def only_the_assert_reads(x):
    e: int
    assert (e := e)


class C:
    e: int
    while x:
        e = f(e)
        assert (e := e), e
