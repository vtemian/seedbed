def outer():
    b = 1

    def inner():
        global b
        nonlocal b, b
        global b

    class Holder:
        nonlocal c
        global c

    def other():
        global d

        def inner():
            nonlocal d
