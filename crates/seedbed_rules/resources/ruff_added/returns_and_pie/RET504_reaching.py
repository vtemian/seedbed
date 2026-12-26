def comprehension_reads_before(z):
    x = [x for z in z]
    return x


def nested_reads_outer_first():
    x = 1
    return x

    def g():
        print(x)
        x = 1


def nested_reads_outer():
    x = 1
    return x

    def g():
        print(x)


def nested_has_own():
    x = 1
    return x

    def g():
        x = 2
        print(x)


def rebound_after_comprehension(z):
    x = load()
    x = [x for _ in z]
    return x


def lambda_reads():
    x = load()
    k = lambda: x
    x = g()
    return x


def read_before_deletion(z):
    x = load()
    y = [x for _ in z]
    del x
    x = g()
    return x


def captured_then_rebound():
    x = load()

    def inner():
        print(x)

    x = g()
    return x


def augmented_after_capture(z):
    x = load()
    y = [x for _ in z]
    x += 1
    x = g()
    return x
